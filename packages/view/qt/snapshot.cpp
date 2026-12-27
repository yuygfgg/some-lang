#include "window.hpp"
#include <QStringDecoder>
#include <algorithm>
#include <cmath>
#include <limits>

namespace view_qt {
namespace {

bool validRect(const Rect &r) {
    return std::isfinite(r.x) && std::isfinite(r.y) && std::isfinite(r.w) &&
           std::isfinite(r.h) && r.w >= 0 && r.h >= 0;
}

bool validRange(int32_t role, const ValueRange &r) {
    if (r.step == 0) return r.minimum == 0 && r.maximum == 0 && r.current == 0;
    return (role == Slider || role == ProgressBar) && r.step > 0 &&
           std::isfinite(r.step) && std::isfinite(r.minimum) &&
           std::isfinite(r.maximum) && r.minimum <= r.current && r.current <= r.maximum;
}

QString decode(const QByteArray &pool, size_t start, size_t count) {
    // Preserve a leading U+FEFF so offsets agree with the renderer.
    QStringDecoder decoder(QStringDecoder::Utf8, QStringConverter::Flag::ConvertInitialBom |
                                                QStringConverter::Flag::Stateless);
    return decoder(QByteArrayView(pool).sliced(qsizetype(start), qsizetype(count)));
}

bool validText(const QByteArray &pool, size_t offset, size_t length) {
    return offset <= size_t(pool.size()) && length <= size_t(pool.size()) - offset &&
           QByteArrayView(pool).sliced(qsizetype(offset), qsizetype(length)).isValidUtf8();
}

bool boundary(const QByteArray &bytes, size_t offset) {
    return offset == size_t(bytes.size()) ||
           (offset < size_t(bytes.size()) && (bytes.constData()[offset] & 0xc0) != 0x80);
}

bool validSelection(const Semantic &node, const QByteArray &pool) {
    const auto valid = [&](size_t i) {
        return i == node.value_length ||
               (i < node.value_length && boundary(pool, node.value_offset + i));
    };
    return valid(node.anchor) && valid(node.cursor);
}

} // namespace

// Both accessibility queries and replacement ranges use UTF-16 positions.
// A position inside a surrogate pair refers to the start of that character.
static qsizetype utf16Boundary(const QString &text, qsizetype position) {
    position = std::clamp(position, qsizetype(0), text.size());
    if (position > 0 && position < text.size() && text[position].isLowSurrogate()) --position;
    return position;
}

Utf16Range utf16Range(const QString &text, qsizetype start, qsizetype end) {
    if (end < start) std::swap(start, end);
    // A nonempty query for either half of a pair includes the complete scalar.
    if (end > start && end > 0 && end < text.size() && text[end].isLowSurrogate()) ++end;
    return {utf16Boundary(text, start), utf16Boundary(text, end)};
}

size_t utf8Offset(const QString &text, qsizetype position) {
    return size_t(QStringView(text).left(utf16Boundary(text, position)).toUtf8().size());
}

int Snapshot::indexOf(uint64_t id) const {
    auto it = positions.find(id);
    return it == positions.end() ? -1 : it->second;
}

const Semantic *Snapshot::find(uint64_t id) const {
    const int position = indexOf(id);
    return position < 0 ? nullptr : &nodes[position];
}

// Validate every range owned by this submission before it leaves the worker.
// A replacement's selection belongs to the result, not to the inserted bytes.
bool Snapshot::prepare() {
    constexpr size_t limit = std::numeric_limits<int>::max();
    if (nodes.size() > limit) return false;
    positions.reserve(nodes.size());
    for (int i = 0; i < int(nodes.size()); ++i) {
        const auto &node = nodes[i];
        if (!positions.emplace(node.id, i).second || !validRect(node.rect) || !validRect(node.caret) ||
            !validRange(node.role, node.range) ||
            !validText(scene.bytes, node.offset, node.length) ||
            !validText(scene.bytes, node.value_offset, node.value_length)) return false;
        if (node.flags & Focused) {
            if (focus >= 0) return false;
            focus = i;
        }
        if ((node.flags & Multiline) && node.role != TextField) return false;
        if ((node.flags & TextReplacement) && !(node.flags & Multiline)) return false;
        if (node.flags & Password) {
            if (node.role != TextField || (node.flags & Multiline)) return false;
            const auto mask = QByteArrayView(scene.bytes).sliced(node.value_offset, node.value_length);
            if (mask.size() % 3) return false;
            for (qsizetype at = 0; at < mask.size(); at += 3)
                if (mask.sliced(at, 3) != QByteArrayView("\xe2\x80\xa2")) return false;
        }
        if (node.role != TextField) continue;
        if (node.value_length > limit) return false;
        if (!(node.flags & TextReplacement) && !validSelection(node, scene.bytes)) return false;
    }
    return true;
}

// Only the window thread can read the last presented document. Share that
// document across scrolls and selections. An edit creates a new value so
// failed frames cannot change what the input method or screen reader sees.
bool Snapshot::resolve(const Snapshot &previous) {
    for (auto &node : nodes) {
        if (!(node.flags & Multiline)) continue;
        auto &document = documents[node.id];
        if (node.flags & TextReplacement) {
            const auto found = previous.documents.find(node.id);
            if (found == previous.documents.end()) return false;
            const auto &base = found->second->bytes;
            const auto start = node.replace_start;
            const auto removed = node.replace_length;
            if (!boundary(base, start) || removed > size_t(base.size()) - start ||
                !boundary(base, start + removed) ||
                size_t(base.size()) - removed + node.value_length > std::numeric_limits<int>::max())
                return false;
            if (!removed && !node.value_length) {
                document = found->second;
            } else {
                auto next = std::make_shared<Document>();
                next->bytes = base;
                next->bytes.replace(start, removed, scene.bytes.constData() + node.value_offset,
                                    node.value_length);
                document = std::move(next);
            }
        } else {
            auto next = std::make_shared<Document>();
            next->bytes = scene.bytes.sliced(node.value_offset, node.value_length);
            document = std::move(next);
        }
        node.value_offset = 0;
        node.value_length = size_t(document->bytes.size());
        if (!validSelection(node, document->bytes)) return false;
    }
    return true;
}

const Semantic *Snapshot::focused() const {
    return focus < 0 ? nullptr : &nodes[focus];
}

const Semantic *Snapshot::field() const {
    const auto *node = focused();
    return node && node->role == TextField && !(node->flags & Disabled) ? node : nullptr;
}

const Semantic *Snapshot::editor() const {
    const auto *node = field();
    return node && (node->flags & Editable) ? node : nullptr;
}

QString Snapshot::label(const Semantic &node) const {
    return decode(scene.bytes, node.offset, node.length);
}

const QByteArray &Snapshot::pool(const Semantic &node) const {
    return (node.flags & Multiline) ? documents.at(node.id)->bytes : scene.bytes;
}

QString Snapshot::value(const Semantic &node) const {
    if (!(node.flags & Multiline)) return decode(scene.bytes, node.value_offset, node.value_length);
    const auto &document = *documents.at(node.id);
    if (document.decoded.isNull()) document.decoded = decode(document.bytes, 0, node.value_length);
    return document.decoded;
}

QString Snapshot::substring(const Semantic &node, size_t offset, size_t length) const {
    return decode(pool(node), node.value_offset + offset, length);
}

int Snapshot::utf16Offset(const Semantic &node, size_t offset) const {
    return int(substring(node, 0, std::min(offset, node.value_length)).size());
}

// A run contains one visible paragraph. Preedit or a placeholder can
// replace some of the visible glyphs. Character queries always use the
// committed bytes with the same font, line width and text origin.
TextRequest Snapshot::paragraph(const Semantic &node, const Draw &run, size_t offset) const {
    size_t end = node.value_length;
    if (node.flags & Multiline) {
        const auto newline = pool(node).indexOf('\n', run.text_start);
        if (newline >= 0) end = size_t(newline);
    }
    return {run.rect.w, run.size, run.flags, node.value_offset + run.text_start,
            end - run.text_start, offset - run.text_start, 0.0, 0.0};
}

const Draw *Snapshot::textRun(const Semantic &node, size_t offset) const {
    for (const Draw &draw : scene.commands) {
        if (draw.op != 3 || draw.resource != node.id || draw.text_start > offset) continue;
        const auto request = paragraph(node, draw, offset);
        if (request.cursor <= request.length) return &draw;
    }
    return nullptr;
}

} // namespace view_qt

