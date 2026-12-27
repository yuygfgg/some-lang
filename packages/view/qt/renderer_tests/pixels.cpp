#include "../renderer.hpp"
#include <QFile>
#include <QGuiApplication>
#include <QTemporaryDir>
#include <QVector4D>
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <limits>
#include <stdexcept>
#include <utility>

void benchmarkRenderer(int samples, const view_qt::Frame &filters, size_t toolbar);

namespace {
using namespace view_qt;
constexpr QRgb red = 0xffff0000;
constexpr QRgb blue = 0xff0000ff;
constexpr QRgb white = 0xffffffff;

struct Filters {
    PixelEffects ids;
    Frame frame;
};

void check(bool condition, const char *reason) {
    if (!condition)
        throw std::runtime_error(reason);
}

Draw command(int op, Rect rect = {}, QRgb color = 0, qreal radius = 0, qreal size = 0) {
    Draw c{};
    c.op = op;
    c.rect = rect;
    c.radius = radius;
    c.color = color;
    c.size = size;
    return c;
}

Draw filter(int op, Rect rect, size_t index, qreal radius = 0) {
    auto c = command(op, rect, 0, radius);
    c.offset = index;
    return c;
}

QRgb sample(const QImage &image, qreal x, qreal y) {
    const auto dpr = image.devicePixelRatio();
    return image.pixel(qFloor(x * dpr), qFloor(y * dpr));
}

void testToolbar(Renderer &renderer, Draw base, qreal scale, const Filters &fx) {
    const Rect screen = base.rect;
    const Rect toolbar{20, 24, 440, 64};
    auto paint = [&](int shift) {
        Frame f = fx.frame;
        f.commands = {
            base,
            command(1, {0, -double(shift), 480, 72}, blue),
            command(1, {0, 0, 20, 224}, red),
            command(4, toolbar, 0, 18),
            filter(6, toolbar, fx.ids.toolbar, 18),
            command(1, toolbar, 0x44ffffff, 18),
            command(1, {342, 38, 104, 36}, white, 8),
            command(5),
            command(1, {0, 94, 480, 130}, red),
        };
        auto image = renderer.render(f, QSize(int(screen.w), int(screen.h)), scale);
        check(!image.isNull(), "toolbar failed");
        check(image.size() == QSize(qCeil(480 * scale), qCeil(224 * scale)), "wrong surface size");
        check(image.devicePixelRatio() == scale, "lost pixel ratio");
        check(sample(image, 4, 4) == red, "untouched background changed");
        check(sample(image, 21, 25) == blue, "rounded clip leaked");
        check(sample(image, 380, 54) == white, "action was blurred");
        check(sample(image, 380, 140) == red, "later sibling missing");
        return image;
    };
    auto a = paint(0);
    auto b = paint(36);
    check(qRed(sample(a, 21, 47)) > qRed(sample(a, 60, 47)) + 40,
          "filter clipped its input to its output shape");
    check(qRed(sample(b, 200, 52)) > qRed(sample(a, 200, 52)) + 90,
          "moving background did not update glass");
    check(qBlue(sample(a, 200, 84)) > 232, "later sibling was sampled");
    check(sample(a, 200, 92) == base.color, "blur modified pixels outside its output");
    check(a == paint(0), "presented content affected a later frame");
}

void testKernel(Renderer &renderer, qreal scale, const Filters &fx) {
    // Compare one output sample with the normalized kernel across a step.
    Frame f = fx.frame;
    f.commands = {
        command(1, {0, 0, 67, 48}, 0x80000000),
        command(1, {0, 0, 32, 48}, 0xffffffff),
        command(1, {65, 0, 2, 48}, 0xffffffff),
        filter(6, {32, 0, 35, 48}, fx.ids.edge),
    };
    const auto image = renderer.render(f, QSize(67, 48), scale);
    const double sigma = 3 * scale;
    double sum = 0;
    for (int i = 1; i <= qCeil(3 * sigma); ++i) {
        const double distance = std::min(i / sigma, 3.0);
        sum += std::exp(-0.5 * distance * distance);
    }
    const double fraction = sum / (1 + 2 * sum);
    const auto result = sample(image, 32, 24);
    check(std::abs(qRed(result) - 255 * fraction) <= 1, "incorrect Gaussian weights");
    const auto tail = image.pixel(qRound(65 * scale) - 1, qRound(24 * scale));
    check(tail == result, "last partial filter block changed the edge weights");
    check(std::abs(qAlpha(result) - (128 + 127 * fraction)) <= 1,
          "backdrop composited over the input instead of replacing it");
    check(sample(image, 30, 24) == white, "kernel wrote outside the sampling shape");
}

void testProfiles(Renderer &renderer, qreal scale, const Filters &fx) {
    // The white half ends exactly on a device pixel boundary at every scale.
    const Rect area{16, 8, 32, 32};
    const auto base = command(1, {0, 0, 64, 48}, 0xff000000);
    const auto step = command(1, {0, 0, 32, 48}, white);
    Frame f = fx.frame;
    f.commands = {base, step, filter(6, area, fx.ids.ramp)};
    const auto plain = renderer.render(f, {64, 48}, scale);
    f.commands.back().offset = fx.ids.masked;
    const auto backdrop = renderer.render(f, {64, 48}, scale);
    f.commands = {filter(12, area, fx.ids.masked), base, step, command(13)};
    const auto group = renderer.render(f, {64, 48}, scale);
    check(!plain.isNull() && !backdrop.isNull() && !group.isNull(), "profile failed");

    // The two supplied endpoints give the outer tap four times the center weight.
    const double radius = 2.5 * scale;
    const int last = qCeil(radius);
    auto weight = [radius](int d) { return 1 + 3 * std::min(std::abs(d) / radius, 1.0); };
    double total = 0;
    for (int d = -last; d <= last; ++d)
        total += weight(d);
    for (int i = -1; i <= last; ++i) {
        const int x = qRound(32 * scale) + i;
        double left = 0;
        for (int d = -last; d + i < 0; ++d)
            left += weight(d);
        const double filtered = 255 * left / total;
        check(std::abs(qRed(plain.pixel(x, qRound(24 * scale))) - filtered) <= 1,
              "incorrect interpolated profile");
        for (int y : {qRound(10 * scale), qRound(24 * scale), qRound(38 * scale)}) {
            const double u = ((x + 0.5) / scale - area.x) / area.w;
            const double v = ((y + 0.5) / scale - area.y) / area.h;
            const double original = i < 0 ? 255 : 0;
            const double expected = original + (filtered - original) * u * (1 - v);
            for (QRgb c : {backdrop.pixel(x, y), group.pixel(x, y)})
                check(qAlpha(c) == 255 && std::abs(qRed(c) - expected) <= 1,
                      "mask did not interpolate between source and filtered pixels");
        }
    }
    check(sample(group, 32, 4) == 0xff000000 && sample(backdrop, 32, 4) == 0xff000000,
          "convolution changed pixels outside its mask");
}

void testOpacityMask(Renderer &renderer, qreal scale, const Filters &fx) {
    // Rotate the mask and both overlapping children by a quarter turn.
    Frame f = fx.frame;
    f.commands = {command(18, {0, 1, -1, 0}, 0, 56, 8),
                  filter(12, {4, 8, 32, 24}, fx.ids.opacity),
                  command(1, {0, 0, 40, 40}, red), command(1, {20, 0, 20, 40}, blue),
                  command(13), command(19)};
    const auto image = renderer.render(f, {64, 56}, scale);
    check(!image.isNull(), "opacity mask failed");
    for (QPoint p : {QPoint(27, 14), QPoint(33, 20), QPoint(37, 35), QPoint(46, 42)}) {
        const int x = qFloor(p.x() * scale), y = qFloor(p.y() * scale);
        const double u = ((y + 0.5) / scale - 12) / 32;
        const double v = (48 - (x + 0.5) / scale) / 24;
        const QRgb c = image.pixel(x, y);
        check(std::abs(qAlpha(c) - 255 * u * (1 - v)) <= 1, "incorrect bilinear mask value");
        check((p.y() < 28 ? qRed(c) : qBlue(c)) == qAlpha(c) && qRed(c) + qBlue(c) == qAlpha(c),
              "opacity mask applied before composing the group");
    }
    check(sample(image, 51, 25) == 0 && sample(image, 30, 46) == 0, "opacity mask escaped its bounds");
}

void testLayers(Renderer &renderer, qreal scale, const Filters &fx) {
    Frame f = fx.frame;
    f.commands = {
        command(1, {0, 0, 96, 64}, white),
        command(4, {0, 0, 90, 64}),
        command(8, {}, 0, 0, 0.5),
        command(1, {4, 4, 60, 36}, red),
        command(1, {24, 4, 72, 36}, blue),
        command(9),
        command(5),
        filter(12, {0, 0, 96, 64}, fx.ids.content),
        command(1, {24, 48, 40, 8}, red),
        command(13),
    };
    const auto image = renderer.render(f, QSize(96, 64), scale);
    check(!image.isNull(), "group failed");
    check(sample(image, 40, 24) == sample(image, 80, 24), "group opacity applied per child");
    check(std::abs(qRed(sample(image, 40, 24)) - 128) <= 1, "incorrect layer opacity");
    check(sample(image, 92, 24) == white, "group escaped parent clip");
    check(qBlue(sample(image, 23, 50)) < 245, "content blur did not extend past its child");

    f.commands = {
        command(1, {0, 0, 32, 64}, red),
        command(8, {}, 0, 0, 1),
        filter(6, {0, 0, 64, 64}, fx.ids.isolated),
        command(9),
    };
    const auto isolated = renderer.render(f, QSize(64, 64), scale);
    check(sample(isolated, 33, 32) == 0, "backdrop read outside the nearest isolated group");
}

void testFrameStart(Renderer &renderer, qreal scale, const Filters &fx) {
    for (QSize size : {QSize(160, 96), QSize(97, 65)}) {
        const Rect full{0, 0, double(size.width()), double(size.height())};
        for (const auto &first : {command(1, full, red), command(1, full, 0x80774632),
                                  command(1, full, red, 7), command(1, {1, 1, 64, 48}, red)}) {
            Frame frame = fx.frame;
            frame.commands = {first, command(1, {8, 10, 40, 24}, blue),
                              filter(6, {4, 8, 32, 24}, fx.ids.small, 2)};
            const auto image = renderer.render(frame, size, scale);
            // An empty first draw forces initialization with transparency.
            frame.commands.insert(frame.commands.begin(), command(1));
            const auto reference = renderer.render(frame, size, scale);
            check(!image.isNull() && image == reference, "initial fill changed frame pixels");
        }
    }
}

void testGeometry(Renderer &renderer, qreal scale) {
    Frame f;
    f.commands = {
        command(1, {0, 0, 10.5, 12}, red),
        command(1, {10.5, 0, 20.5, 12}, blue),
        command(2, {0, 20, 24, 24}, red, 6, 2),
        command(7, {72, 44, -28, -24}, blue, 0, 3),
    };
    const auto image = renderer.render(f, QSize(97, 65), scale);
    for (int x = 0; x < qFloor(31 * scale); ++x)
        check(qAlpha(image.pixel(x, 2)) == 255, "gap between adjacent logical rectangles");
    check(qRed(sample(image, 1, 32)) > 220, "inset stroke missing");
    check(sample(image, 10, 28) == 0, "stroke filled its interior");
    check(qBlue(sample(image, 58, 32)) > 220, "line did not follow negative delta");
}

void testText(Renderer &renderer, const TextRequest &request, Metrics &output) {
    const QByteArray word("Swatches");
    check(renderer.measure(&request, 1, word, &output), "cannot measure toolbar");
    check(output.prev == 3 && output.next == 5 && output.baseline > 0, "bad ASCII offsets");
    check(output.caret_x > 0 && output.caret_x < output.w, "bad ASCII caret");

    const QByteArray clusters("e\xcc\x81\xf0\x9f\x99\x82\xe6\xb1\x89");
    TextRequest sample = request;
    sample.cursor = 4;
    sample.length = clusters.size();
    Metrics m{};
    check(renderer.measure(&sample, 1, clusters, &m), "cannot measure Unicode");
    check(m.prev == 0 && m.next == 7, "split a grapheme at an interior byte");
    sample.x = m.caret_x;
    sample.cursor = 7;
    check(renderer.measure(&sample, 1, clusters, &m), "cannot hit Unicode");
    check(m.hit == 3 && m.prev == 3 && m.next == 10, "text hit used UTF-16 positions");

    const QByteArray zwj = QByteArray::fromHex("f09f91a9e2808df09f92bb");
    sample.length = zwj.size();
    sample.cursor = 0;
    check(renderer.measure(&sample, 1, zwj, &m) && m.next == size_t(zwj.size()),
          "split an emoji sequence");
    const QByteArray crlf("A\r\nB");
    sample.length = crlf.size();
    sample.cursor = 3;
    check(renderer.measure(&sample, 1, crlf, &m) && m.prev == 1 && m.caret_y > 0,
          "CRLF did not occupy a single line break");
    check(m.line_start == 3 && m.line_end == 4 && m.caret_h > 0 && m.hit_line_end == 1,
          "hard separator entered a visual line range");
    const QByteArray rtl = QByteArray::fromHex("d790d791d792");
    sample.length = rtl.size();
    sample.cursor = 0;
    check(renderer.measure(&sample, 1, rtl, &m) && m.caret_x > 0,
          "RTL line started on the left");
    sample.x = m.caret_x;
    sample.cursor = rtl.size();
    check(renderer.measure(&sample, 1, rtl, &m) && m.hit == 0 && m.caret_x == 0,
          "RTL hit mapping lost direction");

    const QByteArray many("One two three four five six seven eight");
    sample.width = 80;
    sample.flags = 16;
    sample.length = many.size();
    sample.cursor = many.size();
    check(renderer.measure(&sample, 1, many, &m), "cannot wrap");
    check(m.h > output.h * 2 && m.caret_y > output.h && m.w <= sample.width,
          "multiline geometry did not wrap");
    const auto lastStart = m.line_start;
    const auto lastY = m.caret_y;
    sample.cursor = lastStart;
    sample.y = lastY;
    sample.x = 0;
    sample.flags |= 256;
    check(renderer.measure(&sample, 1, many, &m) && m.caret_y < lastY &&
          m.line_end == lastStart && m.hit_line_start == lastStart &&
          m.hit_line_end == size_t(many.size()), "lost affinity at a soft line break");
    const QByteArray words("red  blue!\n");
    sample = {250, request.size, 0, 0, size_t(words.size()), 5, 0, 0};
    check(renderer.measure(&sample, 1, words, &m) && m.word_prev == 0 && m.word_next == 9,
          "incorrect word movement over spaces");
    sample.x = m.caret_x + 1;
    check(renderer.measure(&sample, 1, words, &m) && m.hit_start == 5 && m.hit_end == 9,
          "incorrect word hit");
    sample.y = m.h;
    sample.cursor = words.size();
    sample.flags = 256;
    check(renderer.measure(&sample, 1, words, &m) && m.line_start == 11 && m.line_end == 11 &&
          m.hit_start == 11 && m.hit_end == 11, "trailing empty line is not selectable");

    TextRequest requests[]{request, request, request};
    requests[0].length = 0;
    requests[0].cursor = 0;
    requests[1].flags |= 2;
    requests[2].flags |= 4;
    Metrics results[3]{};
    check(renderer.measure(requests, 3, word, results), "batch measurement failed");
    check(results[0].w == 0 && results[0].h > 0 && results[0].next == 0, "empty caret missing");
    check(results[2].caret_x > results[1].caret_x && results[1].caret_x > output.caret_x,
          "text alignment did not move the caret");
    Frame f;
    f.bytes = word;
    auto text = command(3, {8, 10, 100, output.h}, white, 0, request.size);
    text.flags = request.flags;
    text.length = request.length;
    f.commands = {text};
    const auto image = renderer.render(f, QSize(120, 60), 2);
    check(!image.isNull(), "text render failed");
    int ink = 0;
    for (int y = 0; y < image.height(); ++y) {
        for (int x = 0; x < image.width(); ++x) {
            if (!qAlpha(image.pixel(x, y)))
                continue;
            ++ink;
            check(x >= 16 && x <= 16 + (output.w + 1) * 2 && y >= 20 && y <= 20 + output.h * 2,
                  "painted text differs from measured text");
        }
    }
    check(ink > 120, "no shaped glyphs on the image");
    renderer.clearCache();
    check(image == renderer.render(f, QSize(120, 60), 2), "cache invalidation changed paint");
}

void testWrapping(Renderer &renderer) {
    auto at = [&](const QByteArray &text, qreal width, size_t cursor) {
        TextRequest q{};
        q.size = 16;
        q.flags = 16;
        q.width = width;
        q.length = text.size();
        q.cursor = cursor;
        Metrics m{};
        check(renderer.measure(&q, 1, text, &m), "cannot measure wrapped line");
        return m;
    };

    // Place the edge inside a space in the current font.
    const auto digit = at("0", 0, 1);
    const auto spaced = at("0 ", 0, 2);
    const auto edge = std::floor((digit.caret_x + spaced.caret_x) / 2);
    const auto before = at("0 0", edge, 1);
    const auto after = at("0 0", edge, 2);
    check(before.caret_x == digit.caret_x && before.caret_y == 0 &&
          before.w >= before.caret_x && before.w <= edge &&
          after.caret_x == 0 && after.caret_y == digit.h,
          "soft break changed the line width or caret");
    const auto hard = at("0 \r\n0", spaced.w * 2, 2);
    check(hard.caret_x == spaced.caret_x && hard.w == spaced.w && hard.caret_y == 0,
          "lost a space before an explicit break");
    const auto word = at("000", edge, 3);
    check(word.w <= edge && word.caret_y == digit.h * 2, "unbroken word did not wrap");
    const auto emoji = QByteArray::fromHex("f09f91a9e2808df09f92bb");
    for (const auto &glyph : {QByteArray("W"), QByteArray("f"), emoji}) {
        const auto full = at(glyph, 0, 0);
        const auto narrow = at(glyph, 1, 0);
        check(narrow.w == full.w && narrow.next == size_t(glyph.size()) && narrow.h == full.h,
              "narrow line clipped or split a single grapheme");
    }
}

void testFixedPitch(Renderer &renderer) {
    auto advance = [&](const QByteArray &text, uint32_t flags) {
        TextRequest request{};
        request.length = request.cursor = text.size();
        request.flags = flags;
        request.size = 16;
        Metrics m{};
        check(renderer.measure(&request, 1, text, &m), "cannot measure the requested family");
        return m.caret_x;
    };
    // The two faces must have distinct cache keys, including at natural width.
    const auto proportional = advance("iiii", 0);
    const auto narrow = advance("iiii", 128);
    const auto wide = advance("WWWW", 128);
    check(narrow > 0 && std::abs(wide - narrow) < 0.1, "fixed-pitch metrics lost their family");
    check(advance("iiii", 0) == proportional, "fixed pitch changed a previous text layout");
}

void testBidi(Renderer &renderer) {
    // The selected suffix of "abc " and the first Hebrew letter are
    // separated on screen by two unselected letters in the opposite run.
    Frame f;
    f.bytes = "prefix:";
    const auto value = QByteArray::fromHex("61626320d790d791d79220646566");
    TextRequest q{};
    q.offset = f.bytes.size();
    q.length = value.size();
    q.size = 34;
    f.bytes += value;
    auto at = [&](size_t pos, qreal x = 0) {
        q.cursor = pos;
        q.x = x;
        Metrics m{};
        check(renderer.measure(&q, 1, f.bytes, &m), "bidi measurement failed");
        return m;
    };
    auto middle = at(6);
    check(middle.prev == 4 && middle.next == 8 && middle.left == 8 && middle.right == 4,
          "visual arrows used logical deletion order");
    size_t offset = 0;
    for (int i = 0; i < 11; ++i) {
        const auto point = at(offset);
        const auto next = at(point.right);
        check(next.left == offset && next.caret_x > point.caret_x, "visual cursor jumped back");
        check(at(offset, point.caret_x).hit == offset, "hit and caret disagree at a run boundary");
        offset = point.right;
    }
    check(offset == q.length, "visual movement skipped a character");

    auto character = [&](size_t pos) {
        q.cursor = pos;
        QRectF box;
        check(renderer.character(q, f.bytes, box), "missing character box");
        q.x = box.center().x();
        q.y = box.center().y();
        size_t hit = 0;
        QRectF other;
        check(renderer.character(q, f.bytes, other, &hit) && hit == pos && other == box,
              "bidi character hit uses a caret edge");
        return box;
    };
    const auto latin = character(2);
    const auto first = character(4);
    const auto second = character(6);
    const auto third = character(8);
    check(third.left() < second.left() && second.left() < first.left(), "incorrect Hebrew order");

    auto text = command(3, {0, 0, 360, 64}, 0xff000000, 0, q.size);
    text.offset = q.offset;
    text.length = q.length;
    auto mark = command(14, {}, red);
    mark.offset = 2;
    mark.length = 4;
    for (qreal scale : {1., 1.25, 1.5, 2.}) {
        for (int mode : {0, 1, 2}) {
            f.commands = {command(1, text.rect, white)};
            if (mode < 2) {
                mark.flags = mode;
                f.commands.push_back(mark);
            }
            f.commands.push_back(text);
            const auto image = renderer.render(f, QSize(360, 64), scale);
            check(!image.isNull(), "cannot draw bidi text");
            auto rows = [&](const QRectF &box) {
                int marked = 0;
                for (int y = 0; y < image.height(); ++y)
                    for (int x = qCeil(box.left() * scale) + 1; x < qFloor(box.right() * scale) - 1; ++x) {
                        const QRgb pixel = image.pixel(x, y);
                        if (qRed(pixel) > qGreen(pixel) + 40) {
                            ++marked;
                            break;
                        }
                    }
                return marked;
            };
            const auto expected = [&](int n) {
                if (mode == 2) return n == 0;
                return mode == 0 ? n > 15 * scale : n > 0 && n < 8 * scale;
            };
            check(expected(rows(latin)) && expected(rows(first)), "missing selection or preedit");
            check(!rows(second) && !rows(third), "selection crossed an unselected bidi run");
        }
    }
}

void testSvg(Renderer &renderer) {
    Frame f;
    const QByteArray source = R"(<svg xmlns="http://www.w3.org/2000/svg" viewBox="3 4 20 10">
        <path d="M3 4h10v10H3z" fill="currentColor"/>
        <rect x="13" y="4" width="10" height="10" fill="#0000ff"/>
    </svg>)";
    f.bytes = "prefix" + source + "suffix";
    auto art = command(27, {0, 0, 48, 48}, red);
    art.offset = 6;
    art.length = source.size();
    art.resource = 47;
    f.commands = {art};
    const QSize size(48, 48);
    for (double scale : {1.0, 1.5, 2.0}) {
        const auto result = renderer.render(f, size, scale);
        check(!result.isNull() && renderer.takeErrors().empty(), "valid SVG rejected");
        check(sample(result, 12, 6) == 0 && sample(result, 12, 42) == 0, "SVG lost its aspect ratio");
        check(sample(result, 12, 24) == red && sample(result, 36, 24) == blue, "SVG colors");
    }
    f.commands[0].color = 0x80ff0000;
    const auto translucent = renderer.render(f, size, 1);
    check(translucent.pixel(12, 24) == 0x80800000 && translucent.pixel(36, 24) == blue,
          "currentColor alpha affected a literal fill");
    f.commands[0].color = white;
    check(renderer.render(f, size, 1).pixel(12, 24) == white, "SVG reused an earlier theme");
    f.bytes = "prefix" + QByteArray(source).replace("#0000ff", "#ff0000");
    check(renderer.render(f, size, 1).pixel(36, 24) == red, "SVG reused an earlier source");

    QTemporaryDir dir;
    QFile file(dir.filePath("picture.svg"));
    check(file.open(QIODevice::WriteOnly) && file.write(source) == source.size(), "SVG fixture");
    file.close();
    f.bytes = file.fileName().toUtf8();
    f.commands[0].offset = 0;
    f.commands[0].length = f.bytes.size();
    f.commands[0].flags = 1;
    check(renderer.render(f, size, 1).pixel(36, 24) == blue, "SVG file failed");
    check(file.remove(), "SVG fixture cleanup");
    check(renderer.render(f, size, 1).pixel(36, 24) == blue, "SVG cache lost the loaded file");
    renderer.clearCache();
    check(renderer.render(f, size, 1).pixel(36, 24) == 0, "missing SVG file reused old data");
    check(renderer.takeErrors().size() == 1, "missing SVG error");
    f.commands[0].flags = 0;
    for (const char *bad : {"<svg>", "<html/>", "<svg><image href='external.png'/></svg>",
                            "<svg><use href='other.svg#symbol'/></svg>", "<svg><animate/></svg>"}) {
        f.bytes = bad;
        f.commands[0].length = f.bytes.size();
        auto result = renderer.render(f, size, 1);
        auto errors = renderer.takeErrors();
        check(!result.isNull() && errors.size() == 1 && errors[0].resource == 47, "invalid SVG error");
        f.commands[0].color ^= 0x00ffffff;
        renderer.render(f, size, 1);
        check(renderer.takeErrors().empty(), "repeated SVG error");
    }
    f.commands[0].flags = 2;
    check(renderer.render(f, size, 1).isNull(), "invalid SVG source flags accepted");
    f.commands[0].flags = 0;
    f.commands[0].length = size_t(-1);
    check(renderer.render(f, size, 1).isNull(), "invalid SVG byte range accepted");
    f.bytes = QByteArray(1, char(0xff));
    for (int op : {3, 11, 27}) {
        auto bad = command(op, {0, 0, 24, 24}, red, 0, 12);
        bad.length = 1;
        f.commands = {command(4, {0, 0, 24, 24}), bad, command(5)};
        check(renderer.render(f, size, 1).isNull(), "invalid scene UTF-8 accepted");
    }
    renderer.clearCache();
}

void testResources(Renderer &renderer) {
    QTemporaryDir dir;
    check(dir.isValid(), "cannot create image directory");
    const auto path = dir.filePath("sample.png");
    Frame f;
    auto picture = command(11, {0, 0, 48, 48});
    f.bytes = path.toUtf8();
    picture.length = f.bytes.size();
    picture.resource = 42;
    f.commands = {picture};
    const QSize size(48, 48);
    check(!renderer.render(f, size, 1).isNull(), "missing file discarded the scene");
    auto errors = renderer.takeErrors();
    check(errors.size() == 1 && errors[0].resource == 42, "missing image error was lost");
    renderer.render(f, size, 1);
    check(renderer.takeErrors().empty(), "same failure reported again");
    f.commands[0].resource = 43;
    renderer.render(f, size, 1);
    errors = renderer.takeErrors();
    check(errors.size() == 1 && errors[0].resource == 43, "resource error lost its ID");
    QImage source(QSize(32, 16), QImage::Format_ARGB32_Premultiplied);
    source.fill(red);
    check(source.save(path), "cannot save source PNG");
    auto image = renderer.render(f, size, 1);
    check(image.pixel(24, 1) == 0 && image.pixel(24, 24) == red, "image was stretched");
    f.commands[0].flags = 32;
    check(renderer.render(f, size, 1).pixel(24, 1) == red, "cover left empty bars");

    source.fill(blue);
    check(source.save(path), "cannot update source PNG");
    f.commands[0].resource = 44;
    check(renderer.render(f, size, 1).pixel(24, 1) == blue, "changed resource ID reused old pixels");

    RasterUsage usage;
    renderer.render(f, size, 1, &usage);
    check(usage.imageCacheKiB > 0 && usage.imageCacheKiB <= 65536, "image cache cost out of range");
    renderer.clearCache();
    renderer.render({}, size, 1, &usage);
    check(usage.imageCacheKiB == 0 && usage.textCacheKiB == 0, "cache retained data after clear");

    // A new resource ID forces a fresh decode. Remove the file after
    // filling the cache to distinguish a retained image from an evicted one.
    source = QImage(1024, 1024, QImage::Format_ARGB32);
    source.fill(red);
    check(source.save(path), "cannot write cache fixture");
    for (int id = 1; id <= 17; ++id) {
        f.commands[0].resource = id;
        const auto loaded = renderer.render(f, size, 1, &usage);
        check(loaded.pixel(24, 24) == red && usage.imageCacheKiB <= 65536, "image cache overflow");
    }
    check(QFile::remove(path), "cannot remove cache fixture");
    check(renderer.render(f, size, 1).pixel(24, 24) == red, "newest image was evicted");
    f.commands[0].resource = 1;
    check(renderer.render(f, size, 1).pixel(24, 24) == 0, "oldest image was not evicted");
    renderer.clearCache();

    auto storage = std::make_shared<int>(1);
    std::weak_ptr<int> old = storage;
    renderer.setVideoFrame(8, [storage](QPainter &, const QRectF &, Qt::AspectRatioMode) {});
    storage.reset();
    check(!old.expired(), "current video storage released early");
    storage = std::make_shared<int>(2);
    std::weak_ptr<int> current = storage;
    renderer.setVideoFrame(8, [storage](QPainter &p, const QRectF &r, Qt::AspectRatioMode) {
        p.fillRect(r, QColor::fromRgba(blue));
    });
    storage.reset();
    check(old.expired(), "replaced video storage is still in use");
    auto video = command(10, {0, 0, 48, 48}, 0, 8);
    video.resource = 8;
    f.commands = {video, command(1, {12, 12, 24, 24}, white)};
    image = renderer.render(f, size, 1);
    check(image.pixel(24, 24) == white && image.pixel(24, 4) == blue && image.pixel(0, 0) == 0,
          "incorrect video clipping or draw order");
    renderer.setVideoFrame(8, {});
    check(current.expired(), "retired video storage is still in use");
    check(renderer.render(f, size, 1).pixel(24, 4) == 0, "retired stream still draws");
}

void testStorage(Renderer &renderer, const Filters &fx) {
    const QSize size(80, 64);
    Frame f = fx.frame;
    f.commands = {
        command(8, {}, 0, 0, 0.75),
        command(1, {0, 0, 80, 64}, blue),
        filter(6, {16, 12, 24, 12}, fx.ids.content, 4),
        command(9),
        command(8, {}, 0, 0, 0.5),
        command(9),
    };
    RasterUsage usage;
    const auto image = renderer.render(f, size, 2, &usage);
    check(!image.isNull() && usage.targetBytes == image.sizeInBytes(), "incorrect target cost");
    // The output is 48 by 24 pixels. Sigma 4 adds 12 samples on each side.
    const qint64 snapshot = 72 * 48 * sizeof(QRgb);
    const qint64 scratch = (25 * 48 + 96 + 48) * sizeof(QVector4D) + 13 * sizeof(float);
    check(usage.temporaryImageBytes == usage.targetBytes + snapshot, "incorrect live layer count");
    check(usage.temporaryBytes == usage.temporaryImageBytes + scratch, "incorrect filter storage");

    renderer.clearCache();
    const QByteArray oversized(8192 * 16, 'x');
    TextRequest text{};
    text.length = oversized.size();
    text.size = 12;
    Metrics metrics{};
    check(renderer.measure(&text, 1, oversized, &metrics), "cannot measure uncached text");
    renderer.render({}, size, 1, &usage);
    check(usage.textCacheKiB == 0, "oversized text displaced the cache");

    // Two 8192-square images fill the 512 MiB budget before the kernel
    // allocates its first row. Reject both requests before rasterization.
    f.commands = {filter(6, {0, 0, 8192, 8192}, fx.ids.small)};
    check(renderer.render(f, {8192, 8192}, 1).isNull(), "backdrop exceeded frame budget");
    f.commands = {filter(12, {0, 0, 8192, 8192}, fx.ids.small), command(13)};
    check(renderer.render(f, {8192, 8192}, 1).isNull(), "content blur exceeded frame budget");
}

void testVectors(Renderer &renderer, const Frame &frame, qreal scale, const Filters &fx) {
    const auto image = renderer.render(frame, {96, 80}, scale);
    check(!image.isNull(), "vector scene failed");
    const QRgb tint = sample(image, 29, 19);
    check(qRed(tint) == 255 && std::abs(qGreen(tint) - 128) <= 1 && qBlue(tint) == qGreen(tint),
          "transformed group was not composited once");
    check(sample(image, 40, 30) == white && sample(image, 20, 28) == white,
          "the path clip lost its hole or outer edge");
    check(sample(image, 64, 30) == blue && sample(image, 60, 60) == blue,
          "a rotated curve lost its midpoint");
    check(sample(image, 82, 10) == blue, "the transform escaped its scope");

    const auto left = sample(image, 10, 70);
    const auto middle = sample(image, 28, 70);
    const auto right = sample(image, 46, 70);
    check(std::abs(qRed(left) - 191) <= 6 && qBlue(left) == 0 && qGreen(middle) >= 249 &&
              std::abs(qBlue(right) - 191) <= 6 && qRed(right) == 0,
          "horizontal gradient lost a color stop");
    const auto fade = sample(image, 84, 48);
    check(qBlue(fade) == 255 && std::abs(qRed(fade) - 127) <= 4 && qRed(fade) == qGreen(fade) &&
              qRed(sample(image, 84, 28)) > qRed(sample(image, 84, 68)),
          "vertical gradient changed premultiplied alpha or direction");

    // A mapped backdrop must read the same window pixels and use the
    // same temporary budget as a mask supplied in window coordinates.
    Frame base = fx.frame;
    base.commands = {command(1, {0, 0, 80, 60}, white), command(1, {0, 0, 40, 60}, red)};
    Frame moved = base;
    base.commands.push_back(filter(6, {32, 12, 24, 32}, fx.ids.edge));
    moved.commands.push_back(command(18, {0, 1, -1, 0}, 0, 56, 12));
    moved.commands.push_back(filter(6, {0, 0, 32, 24}, fx.ids.edge));
    moved.commands.push_back(command(19));
    RasterUsage a, b;
    const auto flat = renderer.render(base, {80, 60}, scale, &a);
    const auto transformed = renderer.render(moved, {80, 60}, scale, &b);
    check(!flat.isNull() && transformed == flat && a.temporaryBytes == b.temporaryBytes,
          "transformed backdrop used local pixels");
}

void testInvalidFilters(Renderer &renderer) {
    const Rect area{0, 0, 16, 16};
    Frame f;
    f.commands = {filter(6, area, size_t(-1))};
    check(renderer.render(f, {16, 16}, 1).isNull(), "invalid effect index accepted");

    auto reject = [&](const char *reason, Effect effect, std::vector<double> values, int op = 6) {
        f.effects = {effect};
        f.samples = std::move(values);
        f.commands = {filter(op, area, 0)};
        if (op == 12)
            f.commands.push_back(command(13));
        check(renderer.render(f, {16, 16}, 2).isNull(), reason);
    };
    reject("sample range overflow", {1, size_t(-1), 2, 0, 0}, {1, 1});
    reject("truncated profile", {1, 1, 2, 0, 0}, {1, 1});
    reject("single tap profile", {1, 0, 1, 0, 0}, {1});
    reject("oversized profile", {1, 0, 514, 0, 0}, std::vector<double>(514, 1));
    reject("empty kernel", {1, 0, 2, 0, 0}, {0, 0});
    reject("no positive device taps", {0.5, 0, 3, 0, 0}, {0, 1, 0});
    reject("zero kernel radius", {0, 0, 2, 0, 0}, {1, 1});
    reject("physical radius above 512", {256.1, 0, 2, 0, 0}, {1, 1});
    reject("empty group effect", {0, 0, 0, 0, 0}, {}, 12);
    reject("backdrop without a kernel", {0, 0, 0, 1, 1}, {0.5});
    reject("radius without a kernel", {1, 0, 0, 1, 1}, {0.5}, 12);
    reject("one zero mask dimension", {1, 0, 2, 0, 1}, {1, 1});
    reject("oversized mask", {0, 0, 0, 258, 1}, std::vector<double>(258, 1), 12);
    reject("truncated mask after profile", {1, 0, 2, 2, 1}, {1, 1, 0.5});
    for (double value : {-0.1, 1.1, std::numeric_limits<double>::quiet_NaN()}) {
        reject("invalid profile sample", {1, 0, 2, 0, 0}, {1, value});
        reject("invalid mask sample", {0, 0, 0, 1, 1}, {value}, 12);
    }
}

void testInvalid(Renderer &renderer) {
    const QSize size(16, 16);
    Frame f;
    for (int op : {0, 4, 5, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 1000}) {
        f.commands = {command(op)};
        check(renderer.render(f, size, 1).isNull(), "unsupported or unbalanced stream accepted");
    }
    f.commands = {command(4), command(8), command(5), command(9)};
    check(renderer.render(f, size, 1).isNull(), "interleaved stack accepted");
    f.commands = {command(18, {1, 0, 0, 0}), command(19)};
    check(renderer.render(f, size, 1).isNull(), "singular transform accepted");
    f.commands = {command(18, {1, 0, 0, 1}), command(4), command(19), command(5)};
    check(renderer.render(f, size, 1).isNull(), "transform escaped a clip");
    auto path = command(15);
    path.length = 2;
    f.commands = {path, command(20)};
    check(renderer.render(f, size, 1).isNull(), "truncated path accepted");
    f.commands = {path, command(21), command(24)};
    check(renderer.render(f, size, 1).isNull(), "path without a move accepted");
    f.commands = {path, command(20), command(5)};
    check(renderer.render(f, size, 1).isNull(), "clip ended inside a path");
    f.commands = {path, command(20), command(23, {}, 0, 0, std::numeric_limits<double>::infinity())};
    check(renderer.render(f, size, 1).isNull(), "nonfinite curve endpoint accepted");
    f.commands[0].length = size_t(-1);
    check(renderer.render(f, size, 1).isNull(), "overflowing segment count accepted");
    auto gradient = command(25, {0, 0, 16, 16});
    gradient.length = 1;
    f.commands = {gradient, command(26, {}, red)};
    check(renderer.render(f, size, 1).isNull(), "single color stop accepted");
    f.commands[0].length = 2;
    check(renderer.render(f, size, 1).isNull(), "truncated gradient accepted");
    f.commands.push_back(command(1));
    check(renderer.render(f, size, 1).isNull(), "drawing command inside a gradient accepted");
    f.commands.back() = command(26, {}, blue);
    f.commands[0].flags = 2;
    check(renderer.render(f, size, 1).isNull(), "invalid gradient direction accepted");
    f.commands = {command(3, {0, 0, 10, 10}, white, 0, 10)};
    f.commands[0].offset = size_t(-1);
    check(renderer.render(f, size, 1).isNull(), "invalid byte range accepted");
    f.bytes = QByteArray::fromHex("d790");
    f.commands = {command(14, {}, red), command(3, {0, 0, 16, 16}, white, 0, 12)};
    f.commands[1].length = 2;
    f.commands[0].length = 1;
    check(renderer.render(f, size, 1).isNull(), "mark split a UTF-8 character");
    f.commands[0].length = 2;
    f.commands[0].offset = size_t(-1);
    check(renderer.render(f, size, 1).isNull(), "mark overflowed the text range");
    TextRequest request{};
    request.size = 12;
    request.length = 1;
    Metrics result{};
    check(!renderer.measure(&request, 1, QByteArray("\xf0"), &result), "invalid UTF-8 accepted");
}

} // namespace

bool verify_pixels(const Draw *fill, const TextRequest *text, Metrics *output,
                   const Draw *vectors, size_t count, const PixelEffects *ids,
                   const Effect *effects, size_t effectCount, const double *samples, size_t sampleCount) {
    qputenv("QT_QPA_PLATFORM", "offscreen");
    int argc = 1;
    char name[] = "pixels";
    char *argv[] = {name, nullptr};
    try {
        QGuiApplication app(argc, argv);
        Renderer renderer;
        Filters fx{*ids, {}};
        fx.frame.effects.assign(effects, effects + effectCount);
        fx.frame.samples.assign(samples, samples + sampleCount);
        Frame paths;
        paths.commands.assign(vectors, vectors + count);
        for (qreal scale : {1., 1.25, 1.5, 2.}) {
            testToolbar(renderer, *fill, scale, fx);
            testKernel(renderer, scale, fx);
            testProfiles(renderer, scale, fx);
            testOpacityMask(renderer, scale, fx);
            testLayers(renderer, scale, fx);
            testGeometry(renderer, scale);
            testFrameStart(renderer, scale, fx);
            testVectors(renderer, paths, scale, fx);
        }
        testText(renderer, *text, *output);
        testWrapping(renderer);
        testFixedPitch(renderer);
        testBidi(renderer);
        testSvg(renderer);
        testResources(renderer);
        testStorage(renderer, fx);
        testInvalidFilters(renderer);
        testInvalid(renderer);
        if (qEnvironmentVariableIsSet("VIEW_QT_BENCH_FRAMES"))
            benchmarkRenderer(qEnvironmentVariableIntValue("VIEW_QT_BENCH_FRAMES"), fx.frame, ids->toolbar);
        return true;
    } catch (const std::exception &error) {
        std::fprintf(stderr, "%s\n", error.what());
        return false;
    }
}
