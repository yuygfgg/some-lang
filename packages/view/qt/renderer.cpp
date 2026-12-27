#include "renderer.hpp"
#include "renderer_filter.hpp"

#include <QCache>
#include <QFile>
#include <QFileInfo>
#include <QFontDatabase>
#include <QGuiApplication>
#include <QImageReader>
#include <QLinearGradient>
#include <QPainterPath>
#include <QStringDecoder>
#include <QStringView>
#include <QSet>
#include <QSvgRenderer>
#include <QTextBoundaryFinder>
#include <QTextLayout>
#include <QTransform>
#include <QXmlStreamReader>
#include <QXmlStreamWriter>
#include <algorithm>
#include <cmath>
#include <limits>
#include <stdexcept>

namespace view_qt {
namespace {

enum Op {
    Fill = 1, Stroke = 2, Text = 3, PushClip = 4, PopClip = 5, Backdrop = 6, Line = 7,
    BeginOpacity = 8, EndOpacity = 9, Video = 10, Image = 11, BeginFilter = 12, EndFilter = 13,
    TextMark = 14,
    FillPath = 15, StrokePath = 16, ClipPath = 17, PushTransform = 18, PopTransform = 19,
    PathMove = 20, PathLine = 21, PathQuad = 22, PathCubic = 23, PathClose = 24,
    LinearGradient = 25, GradientStop = 26, Svg = 27,
};
enum Flag : uint32_t {
    Bold = 1, Center = 2, Right = 4, VerticalCenter = 8, Wrap = 16, Cover = 32, Stretch = 64,
    Monospace = 128, Upstream = 256,
};

QByteArrayView byteRange(const QByteArray &bytes, size_t offset, size_t length) {
    const size_t n = size_t(bytes.size());
    if (offset > n || length > n - offset || length > std::numeric_limits<int>::max())
        throw std::invalid_argument("Invalid scene byte range");
    return QByteArrayView(bytes.constData() + offset, qsizetype(length));
}

QString decode(const QByteArray &bytes, size_t offset, size_t length) {
    using Flag = QStringConverter::Flag;
    QStringDecoder decode(QStringDecoder::Utf8, Flag::Stateless | Flag::ConvertInitialBom);
    QString text = decode(byteRange(bytes, offset, length));
    if (decode.hasError())
        throw std::invalid_argument("Invalid UTF-8");
    return text;
}

// Color and vertical placement do not affect shaping. A left-aligned,
// unwrapped line also keeps the same layout at different allocation widths.
struct TextKey {
    QString text;
    qreal width;
    int pixels;
    uint32_t flags;

    bool operator==(const TextKey &other) const {
        return pixels == other.pixels && flags == other.flags
            && width == other.width && text == other.text;
    }

    friend size_t qHash(const TextKey &key, size_t seed) noexcept {
        return qHashMulti(seed, key.text, key.width, key.pixels, key.flags);
    }
};

struct ImageKey {
    enum Format { Raster, SvgData, SvgFile };
    QString source;
    uint64_t resource;
    Format format = Raster;
    QRgb ink = 0;

    bool operator==(const ImageKey &other) const {
        return resource == other.resource && format == other.format
            && ink == other.ink && source == other.source;
    }

    friend size_t qHash(const ImageKey &key, size_t seed) noexcept {
        return qHashMulti(seed, key.source, key.resource, int(key.format), key.ink);
    }
};

// Set the inherited color once. The SVG can still override it on any
// element. Keep literal colors, gradients and local references intact.
QByteArray staticSvg(const QByteArray &source, QRgb ink) {
    QXmlStreamReader input(source);
    QByteArray bytes;
    QXmlStreamWriter output(&bytes);
    bool root = true;
    while (!input.atEnd()) {
        input.readNext();
        if (input.isDTD() || input.isEntityReference() || input.isProcessingInstruction() || input.hasError())
            return {};
        if (input.isStartElement()) {
            const auto name = input.name();
            if ((root && name != u"svg") || name == u"image" || name == u"feImage"
                || name == u"script" || name == u"foreignObject" || name == u"set"
                || name.startsWith(u"animate"))
                return {};
            for (const auto &attr : input.attributes()) {
                if (attr.name() == u"href" && !attr.value().startsWith(u'#'))
                    return {};
            }
        }
        output.writeCurrentToken(input);
        if (root && input.isStartElement()) {
            root = false;
            if (!input.attributes().hasAttribute(u"color")) {
                output.writeAttribute(QStringLiteral("color"), QColor::fromRgb(ink).name());
                // Qt Svg reads the alpha of currentColor separately. Group
                // opacity would dim literal fills in a multicolor symbol.
                if (qAlpha(ink) < 255 && !input.attributes().hasAttribute(u"color-opacity"))
                    output.writeAttribute(QStringLiteral("color-opacity"), QString::number(qAlpha(ink) / 255.0));
            }
        }
    }
    return root || input.hasError() ? QByteArray{} : bytes;
}

// Qt can include a break space beyond the line edge. Keep the visible
// spaces and the full advance of a glyph wider than the available width.
qreal lineWidth(const QTextLine &line, QStringView text, bool wrap) {
    const qreal natural = line.naturalTextWidth();
    if (!wrap || natural <= line.width())
        return natural;
    auto content = text.sliced(line.textStart(), line.textLength());
    if (content.endsWith(QChar::LineSeparator))
        content.chop(1);
    if (content.isEmpty() || !content.back().isSpace())
        return natural;
    return std::max(line.width(), line.horizontalAdvance());
}

class TextRun {
    QTextLayout layout;
    QTextBoundaryFinder words;
    std::vector<int> bytes;
    qreal width = 0;
    qreal height = 0;

    int boundary(size_t offset) const {
        if (offset > size_t(bytes.back()))
            throw std::invalid_argument("Text mark outside the run");
        const auto at = std::lower_bound(bytes.begin(), bytes.end(), int(offset));
        if (*at != int(offset))
            throw std::invalid_argument("Text mark splits a character");
        return int(at - bytes.begin());
    }

    // An offset inside a multi-byte character or cluster selects its start.
    int cursor(size_t offset) const {
        const int wanted = int(std::min(offset, size_t(bytes.back())));
        const auto at = std::lower_bound(bytes.begin(), bytes.end(), wanted);
        int index = int(at - bytes.begin()) - (*at != wanted);
        while (index > 0 && !layout.isValidCursorPosition(index))
            --index;
        return index;
    }

    QTextLine hitLine(qreal y) const {
        int lo = 0;
        int hi = layout.lineCount();
        while (lo + 1 < hi) {
            const int mid = (lo + hi) / 2;
            if (layout.lineAt(mid).y() <= y)
                lo = mid;
            else
                hi = mid;
        }
        return layout.lineAt(lo);
    }

    // A hard line ends before the separator. A soft line shares its
    // final position with the start of the next visual line.
    int endOfLine(const QTextLine &line) const {
        const int end = line.textStart() + line.textLength();
        if (line.textLength() && layout.text().at(end - 1) == QChar::LineSeparator)
            return end - 1;
        return end;
    }

    int hitCursor(const QTextLine &line, int end, qreal x) const {
        int hit = std::min(end, line.xToCursor(x));
        const auto distance = [&](int index) { return std::abs(line.cursorToX(index) - x); };
        if (line.textLength() == 0 || distance(hit) == 0)
            return hit;
        // At a direction or font boundary Qt can choose the far end of
        // the adjacent run. Also consider the caret stops beside this glyph.
        const int glyph = line.xToCursor(x, QTextLine::CursorOnCharacter);
        for (int i : {glyph, layout.leftCursorPosition(glyph), layout.rightCursorPosition(glyph)}) {
            if (i >= line.textStart() && i <= end
                && layout.isValidCursorPosition(i) && distance(i) < distance(hit))
                hit = i;
        }
        return hit;
    }

    void wordAt(const QTextLine &line, int end, qreal x, Metrics &result) {
        if (line.textStart() == end) {
            result.hit_start = result.hit_end = bytes.at(end);
            return;
        }
        // Picking the glyph under the pointer keeps the right half of
        // a word's final glyph in that word. Cursor hits use the nearer edge.
        int i = line.xToCursor(x, QTextLine::CursorOnCharacter);
        if (i >= end) i = layout.previousCursorPosition(end);
        if (!words.isValid()) words = QTextBoundaryFinder(QTextBoundaryFinder::Word, layout.text());
        words.setPosition(i);
        if (!words.isAtBoundary()) words.toPreviousBoundary();
        result.hit_start = bytes.at(words.position());
        result.hit_end = bytes.at(words.toNextBoundary());
    }

public:
    explicit TextRun(const TextKey &key) {
        layout.setFont(textFont(key.pixels, key.flags));
        layout.setCacheEnabled(true);

        // Map each UTF-16 position to an original UTF-8 byte offset. A
        // CRLF pair occupies one cursor step and one explicit line break.
        QString text;
        text.reserve(key.text.size());
        bytes.reserve(key.text.size() + 1);
        int count = 0;
        for (qsizetype i = 0; i < key.text.size(); ++i) {
            bytes.push_back(count);
            const QChar c = key.text.at(i);
            if (c.isHighSurrogate()) {
                bytes.push_back(count);
                text += c;
                text += key.text.at(++i);
                count += 4;
                continue;
            }
            count += c.unicode() < 128 ? 1 : c.unicode() < 2048 ? 2 : 3;
            if (c == QChar('\r') && i + 1 < key.text.size() && key.text.at(i + 1) == QChar('\n')) {
                ++i;
                ++count;
            }
            const bool lineBreak = c == QChar('\n') || c == QChar('\r') ||
                                   c == QChar(0x85) || c == QChar::ParagraphSeparator;
            text += lineBreak ? QChar(QChar::LineSeparator) : c;
        }
        bytes.push_back(count);
        layout.setText(text);
        layout.setCursorMoveStyle(Qt::VisualMoveStyle);

        const bool wrap = key.flags & Wrap;
        QTextOption options;
        options.setFlags(QTextOption::IncludeTrailingSpaces);
        options.setWrapMode(wrap ? QTextOption::WrapAtWordBoundaryOrAnywhere : QTextOption::ManualWrap);
        auto alignment = key.flags & Center ? Qt::AlignHCenter
                       : key.flags & Right ? Qt::AlignRight : Qt::AlignLeft;
        options.setAlignment(Qt::AlignAbsolute | alignment);
        layout.setTextOption(options);
        layout.beginLayout();
        for (;;) {
            QTextLine line = layout.createLine();
            if (!line.isValid())
                break;
            if (key.width > 0)
                line.setLineWidth(key.width);
            else
                line.setNumColumns(std::numeric_limits<int>::max());
            line.setPosition(QPointF(0, height));
            height += line.height();
            width = std::max(width, lineWidth(line, text, wrap));
        }
        layout.endLayout();
        if (!layout.lineCount())
            throw std::runtime_error("Cannot lay out text");
    }

    Metrics measure(const TextRequest &request) {
        const int index = cursor(request.cursor);
        auto caret = layout.lineForTextPosition(index);
        if ((request.flags & Upstream) && caret.textStart() == index && caret.lineNumber() > 0) {
            const auto previous = layout.lineAt(caret.lineNumber() - 1);
            if (endOfLine(previous) == index) caret = previous;
        }
        Metrics result{};
        result.w = width;
        result.h = height;
        result.baseline = layout.lineAt(0).ascent();
        result.caret_x = caret.cursorToX(index);
        result.caret_y = caret.y();
        result.caret_h = caret.height();
        result.line_start = bytes.at(caret.textStart());
        result.line_end = bytes.at(endOfLine(caret));
        const auto hit = hitLine(request.y);
        const int end = endOfLine(hit);
        result.hit = bytes.at(hitCursor(hit, end, request.x));
        result.hit_line_start = bytes.at(hit.textStart());
        result.hit_line_end = bytes.at(end);
        wordAt(hit, end, request.x, result);
        result.prev = bytes.at(layout.previousCursorPosition(index));
        result.next = bytes.at(layout.nextCursorPosition(index));
        result.left = bytes.at(layout.leftCursorPosition(index));
        result.right = bytes.at(layout.rightCursorPosition(index));
        result.word_prev = bytes.at(layout.previousCursorPosition(index, QTextLayout::SkipWords));
        result.word_next = bytes.at(layout.nextCursorPosition(index, QTextLayout::SkipWords));
        return result;
    }

    QRectF character(const TextRequest &request, size_t *hit) const {
        size_t offset = request.cursor;
        if (hit) {
            const auto line = hitLine(request.y);
            offset = bytes.at(line.xToCursor(request.x, QTextLine::CursorOnCharacter));
        }
        const int index = cursor(offset);
        if (hit)
            *hit = bytes.at(index);
        const auto line = layout.lineForTextPosition(index);
        const int count = layout.nextCursorPosition(index) - index;
        QRectF bounds;
        if (count > 0) {
            for (const auto &run : line.glyphRuns(index, count))
                bounds |= run.boundingRect();
        }
        return {bounds.isEmpty() ? line.cursorToX(index) : bounds.left(), line.y(),
                std::max(1.0, bounds.width()), line.height()};
    }

    void draw(QPainter &p, const QRectF &r, const Draw &cmd, const Draw *mark) const {
        QList<QTextLayout::FormatRange> selections;
        if (mark) {
            QTextLayout::FormatRange range;
            range.start = boundary(mark->offset);
            range.length = boundary(mark->offset + mark->length) - range.start;
            const auto color = QColor::fromRgba(mark->color);
            if (mark->flags & 1) {
                range.format.setUnderlineStyle(QTextCharFormat::SingleUnderline);
                range.format.setUnderlineColor(color);
            } else {
                range.format.setBackground(color);
            }
            selections.append(range);
        }
        QPointF origin = r.topLeft();
        if (cmd.flags & VerticalCenter)
            origin.ry() += (r.height() - height) / 2;
        p.save();
        p.setClipRect(r, Qt::IntersectClip);
        p.setPen(QColor::fromRgba(cmd.color));
        layout.draw(&p, origin, selections);
        p.restore();
    }
};

QTransform affine(const Draw &cmd) {
    const auto &r = cmd.rect;
    return {r.x, r.y, r.w, r.h, cmd.radius, cmd.size};
}

bool finiteCoordinates(const Draw &cmd) {
    const auto &r = cmd.rect;
    return std::isfinite(r.x) && std::isfinite(r.y) && std::isfinite(r.w)
        && std::isfinite(r.h) && std::isfinite(cmd.radius) && std::isfinite(cmd.size);
}

// The length counts contiguous segment records. No other scope can
// start or end inside a path. A closed contour needs a new move.
bool validPath(const Frame &frame, size_t start, size_t length) {
    if (!length || length > frame.commands.size() - start)
        return false;
    bool open = false;
    for (size_t i = start; i < start + length; ++i) {
        const auto &cmd = frame.commands[i];
        if (cmd.op < PathMove || cmd.op > PathClose || !finiteCoordinates(cmd)
            || (!open && cmd.op != PathMove))
            return false;
        open = cmd.op != PathClose;
    }
    return true;
}

QPainterPath readPath(const Frame &frame, size_t &next, size_t length) {
    QPainterPath path;
    const size_t end = next + length;
    while (next < end) {
        const auto &cmd = frame.commands[next++];
        const auto &r = cmd.rect;
        switch (cmd.op) {
        case PathMove: path.moveTo(r.x, r.y); break;
        case PathLine: path.lineTo(r.x, r.y); break;
        case PathQuad: path.quadTo(r.x, r.y, r.w, r.h); break;
        case PathCubic: path.cubicTo(r.x, r.y, r.w, r.h, cmd.radius, cmd.size); break;
        case PathClose: path.closeSubpath(); break;
        }
    }
    return path;
}

QLinearGradient readGradient(const Frame &frame, size_t &next, const Draw &cmd, const QRectF &area) {
    QLinearGradient gradient(area.topLeft(), cmd.flags ? area.bottomLeft() : area.topRight());
    QGradientStops stops;
    stops.reserve(qsizetype(cmd.length));
    for (size_t i = 0; i < cmd.length; ++i) {
        const qreal position = qreal(i) / qreal(cmd.length - 1);
        stops.append({position, QColor::fromRgba(frame.commands[next++].color)});
    }
    gradient.setStops(stops);
    return gradient;
}

QPainterPath rounded(const QRectF &rect, qreal radius) {
    QPainterPath path;
    if (rect.isEmpty())
        return path;
    const qreal r = std::min({radius, rect.width() / 2, rect.height() / 2});
    if (r > 0)
        path.addRoundedRect(rect, r, r);
    else
        path.addRect(rect);
    return path;
}

RasterFilter filter(const Frame &frame, const Draw &cmd, QSize pixels, qreal scale,
                    const QTransform &world) {
    const auto &r = cmd.rect;
    const QRectF local(r.x, r.y, r.w, r.h);
    std::optional<QPainterPath> clip;
    if (cmd.op == Backdrop)
        clip = world.map(rounded(local, cmd.radius));
    return {frame, cmd.offset, pixels, scale, local, world, std::move(clip)};
}

QRectF snap(const QRectF &r, qreal scale) {
    auto edge = [scale](qreal v) { return std::round(v * scale) / scale; };
    return {QPointF(edge(r.left()), edge(r.top())), QPointF(edge(r.right()), edge(r.bottom()))};
}

Qt::AspectRatioMode aspect(uint32_t flags) {
    if (flags & Stretch)
        return Qt::IgnoreAspectRatio;
    return flags & Cover ? Qt::KeepAspectRatioByExpanding : Qt::KeepAspectRatio;
}

// Only a full opaque fill can replace the transparent clear. A fractional
// scale can leave the last device pixel outside the snapped rectangle.
bool clearsTarget(const Draw &cmd, QSize pixels, qreal scale) {
    const auto &r = cmd.rect;
    return cmd.op == Fill && cmd.radius == 0 && qAlpha(cmd.color) == 255
        && r.x == 0 && r.y == 0 && r.w * scale == pixels.width() && r.h * scale == pixels.height();
}

QImage surface(QSize pixels, qreal scale, QRgb initial = 0) {
    QImage result(pixels, QImage::Format_ARGB32_Premultiplied);
    if (result.isNull())
        throw std::bad_alloc();
    result.setDevicePixelRatio(scale);
    result.fill(initial);
    return result;
}

} // namespace

static QFont baseFont(bool fixed) {
#ifdef Q_OS_MACOS
    // The offscreen plugin supplies generic names that do not resolve on
    // macOS. Use the installed faces without a scan for family aliases.
    if (QGuiApplication::platformName() == QStringLiteral("offscreen")) {
        if (fixed) return QFont(QStringLiteral("Menlo"));
        if (QGuiApplication::font().family() == QStringLiteral("Sans Serif"))
            return QFont(QStringLiteral(".AppleSystemUIFont"));
    }
#endif
    return fixed ? QFontDatabase::systemFont(QFontDatabase::FixedFont) : QGuiApplication::font();
}

QFont textFont(double size, uint32_t flags) {
    QFont font = baseFont(flags & Monospace);
    if (flags & Monospace)
        font.setStyleHint(QFont::Monospace);
    font.setPixelSize(std::max(1, qRound(size)));
    if (flags & Bold)
        font.setWeight(QFont::Bold);
    return font;
}

struct Renderer::Resources {
    QCache<TextKey, TextRun> text{8192};
    QCache<ImageKey, QImage> images{65536};
    QCache<ImageKey, QSvgRenderer> vectors{4096};
    QHash<uint64_t, VideoPaint> video;

    template<class Use>
    auto withText(const QString &s, double width, double size, uint32_t flags, Use use) {
        if (!std::isfinite(size) || size <= 0 || size > 4096 || !std::isfinite(width))
            throw std::invalid_argument("Invalid text metrics");
        flags &= Bold | Center | Right | Wrap | Monospace;
        if (width <= 0)
            flags &= Bold | Monospace;
        const TextKey key{s, flags & (Center | Right | Wrap) ? width : 0,
                           std::max(1, qRound(size)), flags};
        if (auto cached = text.object(key))
            return use(*cached);
        // Budget one KiB per run and another KiB per 16 UTF-16 units.
        // An oversized run lives only until this request completes.
        const auto cost = 1 + s.size() / 16;
        auto run = std::make_unique<TextRun>(key);
        auto &result = *run;
        if (cost <= text.maxCost()) {
            text.insert(key, run.get(), cost);
            run.release();
        }
        return use(result);
    }

    std::vector<ResourceError> errors;
    QSet<ImageKey> missing;
    QSet<ImageKey> previous;

    void unavailable(ImageKey key, const QString &reason) {
        // A hovered button can change ink while the same asset is missing.
        key.ink = 0;
        if (!missing.contains(key) && !previous.contains(key)) {
            const auto name = key.format == ImageKey::SvgData ? QStringLiteral("Inline SVG") : key.source;
            errors.push_back({key.resource, (name + ": " + reason).toUtf8()});
        }
        missing.insert(key);
    }

    QImage image(const Frame &frame, const Draw &cmd) {
        const ImageKey key{decode(frame.bytes, cmd.offset, cmd.length), cmd.resource};
        if (const auto cached = images.object(key))
            return *cached;
        QImageReader reader(key.source);
        reader.setAutoTransform(true);
        auto loaded = reader.read();
        if (loaded.isNull()) {
            unavailable(key, reader.errorString());
            return {};
        }
        const auto cost = (loaded.sizeInBytes() + 1023) / 1024;
        if (cost <= images.maxCost())
            images.insert(key, new QImage(loaded), cost);
        return loaded;
    }

    void svg(QPainter &p, const Frame &frame, const Draw &cmd, const QRectF &rect) {
        const ImageKey key{decode(frame.bytes, cmd.offset, cmd.length), cmd.resource,
                           cmd.flags ? ImageKey::SvgFile : ImageKey::SvgData, cmd.color};
        if (rect.isEmpty())
            return;
        auto *document = vectors.object(key);
        std::unique_ptr<QSvgRenderer> loaded;
        if (!document) {
            QByteArray source;
            if (key.format == ImageKey::SvgFile) {
                QFile file(key.source);
                if (!QFileInfo(file).isFile() || !file.open(QIODevice::ReadOnly)) {
                    unavailable(key, QStringLiteral("Cannot open SVG file"));
                    return;
                }
                source = file.readAll();
            } else {
                source = key.source.toUtf8();
            }
            const auto bytes = staticSvg(source, key.ink);
            loaded = std::make_unique<QSvgRenderer>();
            if (bytes.isEmpty() || !loaded->load(bytes) || loaded->animated()
                || loaded->viewBoxF().isEmpty()) {
                unavailable(key, QStringLiteral("Expected a self-contained static SVG"));
                return;
            }
            document = loaded.get();
            // Estimate cost by source size. Oversized drawings live for one draw.
            const auto cost = 16 + bytes.size() / 1024;
            if (cost <= vectors.maxCost())
                vectors.insert(key, loaded.release(), cost);
        }
        QRectF dst(QPointF(), document->viewBoxF().size().scaled(rect.size(), Qt::KeepAspectRatio));
        dst.moveCenter(rect.center());
        document->render(&p, dst);
    }

    void picture(QPainter &p, const Frame &frame, const Draw &cmd, const QRectF &rect) {
        p.save();
        p.setClipPath(rounded(rect, cmd.radius), Qt::IntersectClip);
        const auto fit = aspect(cmd.flags);
        if (cmd.op == Video) {
            const auto paint = video.constFind(cmd.resource);
            if (paint != video.cend())
                paint.value()(p, rect, fit);
        } else if (cmd.op == Svg) {
            svg(p, frame, cmd, rect);
        } else {
            const auto src = image(frame, cmd);
            if (!src.isNull()) {
                QRectF dst(QPointF(), QSizeF(src.size()).scaled(rect.size(), fit));
                dst.moveCenter(rect.center());
                p.drawImage(dst, src);
            }
        }
        p.restore();
    }

    // The caller clips each isolated result when it returns to the parent.
    // A plain clip stays in this painter and never starts a sampling target.
    void paint(const Frame &frame, size_t &next, QImage &target, const QTransform &world = {}) {
        QPainter p(&target);
        if (!p.isActive())
            throw std::runtime_error("Cannot start raster painter");
        p.setRenderHints(QPainter::Antialiasing | QPainter::TextAntialiasing |
                         QPainter::SmoothPixmapTransform);
        p.setWorldTransform(world);
        const auto scale = target.devicePixelRatio();
        const Draw *mark = nullptr;
        while (next < frame.commands.size()) {
            const auto &cmd = frame.commands[next++];
            const auto &b = cmd.rect;
            const QRectF rect(b.x, b.y, b.w, b.h);
            const auto color = QColor::fromRgba(cmd.color);
            switch (cmd.op) {
            case Fill:
                if (cmd.radius == 0)
                    p.fillRect(p.worldTransform().isIdentity() ? snap(rect, scale) : rect, color);
                else
                    p.fillPath(rounded(rect, cmd.radius), color);
                break;
            case LinearGradient: {
                const auto area = p.worldTransform().isIdentity() ? snap(rect, scale) : rect;
                p.fillRect(area, readGradient(frame, next, cmd, area));
                break;
            }
            case Stroke: {
                const qreal inset = cmd.size / 2;
                const QRectF inner = rect.adjusted(inset, inset, -inset, -inset);
                if (inner.isEmpty())
                    p.fillPath(rounded(rect, cmd.radius), color);
                else
                    p.strokePath(rounded(inner, cmd.radius - inset),
                                 QPen(color, cmd.size, Qt::SolidLine, Qt::SquareCap, Qt::MiterJoin));
                break;
            }
            case Line:
                p.setPen(QPen(color, cmd.size, Qt::SolidLine, Qt::RoundCap));
                p.drawLine(rect.topLeft(), rect.bottomRight());
                break;
            case FillPath:
                p.fillPath(readPath(frame, next, cmd.length), color);
                break;
            case StrokePath:
                p.strokePath(readPath(frame, next, cmd.length),
                             QPen(color, cmd.size, Qt::SolidLine, Qt::RoundCap, Qt::RoundJoin));
                break;
            case ClipPath:
                p.save();
                p.setClipPath(readPath(frame, next, cmd.length), Qt::IntersectClip);
                break;
            case PushTransform:
                p.save();
                p.setWorldTransform(affine(cmd), true);
                break;
            case TextMark:
                mark = &cmd;
                break;
            case Text: {
                const auto s = decode(frame.bytes, cmd.offset, cmd.length);
                withText(s, b.w, cmd.size, cmd.flags, [&](const TextRun &run) {
                    run.draw(p, rect, cmd, mark);
                });
                mark = nullptr;
                break;
            }
            case Image:
            case Svg:
            case Video:
                picture(p, frame, cmd, rect);
                break;
            case PushClip:
                p.save();
                if (cmd.radius == 0)
                    p.setClipRect(p.worldTransform().isIdentity() ? snap(rect, scale) : rect,
                                  Qt::IntersectClip);
                else
                    p.setClipPath(rounded(rect, cmd.radius), Qt::IntersectClip);
                break;
            case PopClip:
            case PopTransform:
                p.restore();
                break;
            case Backdrop:
                filter(frame, cmd, target.size(), scale, p.worldTransform()).backdrop(p, target);
                break;
            case BeginOpacity:
            case BeginFilter: {
                auto layer = surface(target.size(), scale);
                // Isolated images already have window coordinates. Apply the
                // transform to their contents only, including nested effects.
                paint(frame, next, layer, p.worldTransform());
                if (cmd.op == BeginFilter)
                    filter(frame, cmd, layer.size(), scale, p.worldTransform()).apply(layer);
                p.save();
                p.resetTransform();
                if (cmd.op == BeginOpacity)
                    p.setOpacity(cmd.size);
                p.drawImage(QPointF(), layer);
                p.restore();
                break;
            }
            case EndOpacity:
            case EndFilter:
                return;
            }
        }
    }
};

Renderer::Renderer() : resources(std::make_unique<Resources>()) {}
Renderer::~Renderer() = default;

void Renderer::clearCache() {
    resources->text.clear();
    resources->images.clear();
    resources->vectors.clear();
    resources->missing.clear();
    resources->previous.clear();
}

void Renderer::setVideoFrame(uint64_t id, VideoPaint paint) {
    if (paint)
        resources->video.insert(id, std::move(paint));
    else
        resources->video.remove(id);
}

bool Renderer::measure(const TextRequest *requests, size_t count, const QByteArray &bytes, Metrics *out) {
    if (count && (!requests || !out))
        return false;
    try {
        for (size_t i = 0; i < count; ++i) {
            const auto &r = requests[i];
            if (!std::isfinite(r.x) || !std::isfinite(r.y))
                return false;
            const auto text = decode(bytes, r.offset, r.length);
            out[i] = resources->withText(text, r.width, r.size, r.flags,
                                         [&](TextRun &run) { return run.measure(r); });
        }
        return true;
    } catch (const std::exception &) {
        return false;
    }
}

bool Renderer::character(const TextRequest &r, const QByteArray &bytes, QRectF &out, size_t *hit) {
    if (!std::isfinite(r.x) || !std::isfinite(r.y))
        return false;
    try {
        const auto text = decode(bytes, r.offset, r.length);
        out = resources->withText(text, r.width, r.size, r.flags,
                                  [&](const TextRun &run) { return run.character(r, hit); });
        return true;
    } catch (const std::exception &) {
        return false;
    }
}

// Reject an unsupported stream before painting any of it. Bound raster
// dimensions, simultaneous surfaces and call depth independently.
static bool valid(const Frame &frame, QSize pixels, qreal scale, RasterUsage &usage) {
    constexpr qint64 budget = 512LL * 1024 * 1024;
    usage.targetBytes = qint64(pixels.width()) * pixels.height() * sizeof(QRgb);
    if (usage.targetBytes > budget)
        return false;
    std::vector<int> stack;
    std::vector<QTransform> transforms;
    QTransform world;
    int layers = 0;
    // Only open ancestors coexist with a filtered layer. Child layers
    // have already returned when the parent applies its content filter.
    auto account = [&](qint64 sample, qint64 scratch) {
        const qint64 images = layers * usage.targetBytes + sample;
        usage.temporaryImageBytes = std::max(usage.temporaryImageBytes, images);
        usage.temporaryBytes = std::max(usage.temporaryBytes, images + scratch);
    };
    for (size_t i = 0; i < frame.commands.size(); ++i) {
        const auto &cmd = frame.commands[i];
        const auto &r = cmd.rect;
        if (!finiteCoordinates(cmd))
            return false;
        if (cmd.op == PushTransform) {
            transforms.push_back(world);
            world = affine(cmd) * world;
            if (!std::isfinite(world.determinant()) || !world.isInvertible()
                || !std::isfinite(world.dx()) || !std::isfinite(world.dy()))
                return false;
            stack.push_back(PopTransform);
            continue;
        }
        if (cmd.radius < 0 || cmd.size < 0 || (cmd.op != Line && (r.w < 0 || r.h < 0)))
            return false;
        if (cmd.op == LinearGradient) {
            if (cmd.flags > 1 || cmd.length < 2 || cmd.length > frame.commands.size() - i - 1)
                return false;
            for (size_t n = 0; n < cmd.length; ++n) {
                if (frame.commands[++i].op != GradientStop)
                    return false;
            }
            continue;
        }
        // Check byte-backed commands before painting opens a clip or layer.
        if ((cmd.op == Image || cmd.op == Svg || cmd.op == Text)
            && !byteRange(frame.bytes, cmd.offset, cmd.length).isValidUtf8())
            return false;
        if (cmd.op == Svg) {
            if (cmd.flags > 1)
                return false;
            continue;
        }
        if (cmd.op < Fill || cmd.op > PopTransform)
            return false;
        if (cmd.op == FillPath || cmd.op == StrokePath || cmd.op == ClipPath) {
            if (!validPath(frame, i + 1, cmd.length) || (cmd.op == StrokePath && !cmd.size))
                return false;
            if (cmd.op == ClipPath)
                stack.push_back(PopClip);
            i += cmd.length;
            continue;
        }
        if (cmd.op == TextMark) {
            if (i + 1 == frame.commands.size() || cmd.flags > 1 || cmd.length == 0)
                return false;
            const auto &text = frame.commands[i + 1];
            if (text.op != Text || cmd.offset > text.length || cmd.length > text.length - cmd.offset)
                return false;
        }
        if (cmd.op == BeginOpacity && cmd.size > 1)
            return false;
        if (cmd.op == BeginOpacity || cmd.op == BeginFilter) {
            if (++layers >= 128)
                return false;
            stack.push_back(cmd.op + 1);
        }
        if (cmd.op == Backdrop || cmd.op == BeginFilter) {
            const auto effect = filter(frame, cmd, pixels, scale, world);
            account(effect.sampleBytes(), effect.workspaceBytes());
        } else if (cmd.op == BeginOpacity) {
            account(0, 0);
        } else if (cmd.op == PushClip) {
            stack.push_back(PopClip);
        } else if (cmd.op == PopClip || cmd.op == PopTransform || cmd.op == EndOpacity || cmd.op == EndFilter) {
            if (stack.empty() || stack.back() != cmd.op)
                return false;
            stack.pop_back();
            if (cmd.op == PopTransform) {
                world = transforms.back();
                transforms.pop_back();
            } else if (cmd.op != PopClip) {
                --layers;
            }
        }
        if (usage.targetBytes + usage.temporaryBytes > budget)
            return false;
    }
    return stack.empty();
}

QImage Renderer::render(const Frame &frame, QSize logical, qreal scale, RasterUsage *usage) {
    if (usage)
        *usage = {};
    resources->errors.clear();
    if (logical.isEmpty() || !std::isfinite(scale) || scale <= 0
        || logical.width() * scale > 32767 || logical.height() * scale > 32767)
        return {};
    try {
        const QSize pixels(qCeil(logical.width() * scale), qCeil(logical.height() * scale));
        RasterUsage plan;
        if (!valid(frame, pixels, scale, plan))
            return {};
        const auto &commands = frame.commands;
        const bool filled = !commands.empty() && clearsTarget(commands.front(), pixels, scale);
        auto target = surface(pixels, scale, filled ? commands.front().color : 0);
        size_t next = filled ? 1 : 0;
        resources->previous = std::move(resources->missing);
        resources->missing.clear();
        resources->paint(frame, next, target);
        if (usage) {
            plan.textCacheKiB = resources->text.totalCost();
            plan.imageCacheKiB = resources->images.totalCost();
            *usage = plan;
        }
        return target;
    } catch (const std::exception &) {
        return {};
    }
}

std::vector<ResourceError> Renderer::takeErrors() {
    return std::move(resources->errors);
}

} // namespace view_qt
