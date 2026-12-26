#include "dispatch.hpp"
#include <QAccessible>
#include <QClipboard>
#include <QDragEnterEvent>
#include <QDropEvent>
#include <QFileInfo>
#include <QGuiApplication>
#include <QInputMethodEvent>
#include <QKeyEvent>
#include <QMimeData>
#include <QMouseEvent>
#include <algorithm>
#include <limits>

namespace {

// Test through the public text interfaces. The application and the
// accessible client count bytes and UTF-16 positions independently.
template<class Fn> bool editor(Fn fn) {
    return view_qt::test::query([=](QWindow &window) {
        auto *root = window.accessibleRoot();
        auto *field = root ? root->focusChild() : nullptr;
        auto *text = field ? field->textInterface() : nullptr;
        if (!text || !field->state().multiLine) return false;
        return fn(window, *field, *text);
    });
}

int position(QByteArrayView bytes, size_t offset) {
    if (offset > size_t(bytes.size())) return -1;
    auto prefix = bytes.first(qsizetype(offset));
    if (!prefix.isValidUtf8()) return -1;
    return int(QString::fromUtf8(prefix).size());
}

} // namespace

extern "C" bool some_qt_document_state(const uint8_t *data, size_t length, size_t anchor, size_t cursor) {
    if (length > size_t(std::numeric_limits<int>::max())) return false;
    return editor([=](QWindow &window, auto &, auto &text) {
        const QByteArrayView expected(reinterpret_cast<const char *>(data), qsizetype(length));
        const int a = position(expected, anchor);
        const int b = position(expected, cursor);
        if (a < 0 || b < 0 || text.cursorPosition() != b || text.selectionCount() != (a != b)) return false;
        if (a != b) {
            int first, end;
            text.selection(0, &first, &end);
            if (first != std::min(a, b) || end != std::max(a, b)) return false;
        }
        const auto value = text.text(0, -1);
        if (value.toUtf8() != expected || value.size() != text.characterCount()) return false;
        QInputMethodQueryEvent query(Qt::ImEnabled | Qt::ImHints | Qt::ImSurroundingText |
            Qt::ImCurrentSelection | Qt::ImCursorPosition | Qt::ImAnchorPosition | Qt::ImCursorRectangle);
        QCoreApplication::sendEvent(&window, &query);
        return query.value(Qt::ImEnabled).toBool() &&
               (query.value(Qt::ImHints).toInt() & Qt::ImhMultiLine) &&
               query.value(Qt::ImSurroundingText).toString() == value &&
               query.value(Qt::ImCurrentSelection).toString() == value.mid(std::min(a, b), std::abs(a-b)) &&
               query.value(Qt::ImCursorPosition).toInt() == b &&
               query.value(Qt::ImAnchorPosition).toInt() == a &&
               !query.value(Qt::ImCursorRectangle).toRectF().isEmpty();
    });
}

extern "C" bool some_qt_document_range(size_t first, size_t end, bool reveal) {
    return editor([=](QWindow &, auto &, auto &text) {
        const auto value = text.text(0, -1).toUtf8();
        const int a = position(value, first);
        const int b = position(value, end);
        if (a < 0 || b < a) return false;
        if (reveal) text.scrollToSubstring(a, b);
        else text.setSelection(0, a, b);
        return true;
    });
}

extern "C" bool some_qt_document_glyph(size_t offset, int32_t clicks) {
    return editor([=](QWindow &window, auto &field, auto &text) {
        const int index = position(text.text(0, -1).toUtf8(), offset);
        if (index < 0) return false;
        const auto glyph = text.characterRect(index);
        if (glyph.isEmpty() || !field.rect().contains(glyph.center()) ||
            text.offsetAtPoint(glyph.center()) != index) return false;
        const QPointF pos = window.mapFromGlobal(glyph.center());
        for (int i = 0; i < clicks; ++i) {
            const auto type = i == 1 ? QEvent::MouseButtonDblClick : QEvent::MouseButtonPress;
            QMouseEvent press(type, pos, window.mapToGlobal(pos),
                              Qt::LeftButton, Qt::LeftButton, Qt::NoModifier);
            QCoreApplication::sendEvent(&window, &press);
            QMouseEvent up(QEvent::MouseButtonRelease, pos, window.mapToGlobal(pos),
                           Qt::LeftButton, Qt::NoButton, Qt::NoModifier);
            QCoreApplication::sendEvent(&window, &up);
        }
        return true;
    });
}

extern "C" bool some_qt_document_repeat_cut() {
    return editor([](QWindow &window, auto &, auto &text) {
        if (QGuiApplication::platformName() != "offscreen" || text.selectionCount() != 1) return false;
        int start, end;
        text.selection(0, &start, &end);
        const auto selected = text.text(start, end);
        // Deliver both requests in one GUI invocation. No new frame can
        // replace the displayed selection between the two key presses.
        for (int i = 0; i < 2; ++i) {
            QKeyEvent cut(QEvent::KeyPress, Qt::Key_X, Qt::ControlModifier);
            QCoreApplication::sendEvent(&window, &cut);
        }
        return !selected.isEmpty() && QGuiApplication::clipboard()->text() == selected;
    });
}

namespace {

bool drop(QWindow &window, QMimeData &data, Qt::DropActions actions) {
    const QPoint pos(32, 48);
    QDragEnterEvent enter(pos, actions, &data, Qt::LeftButton, Qt::ShiftModifier);
    QCoreApplication::sendEvent(&window, &enter);
    if (!enter.isAccepted()) return false;
    QDragMoveEvent move(pos, actions, &data, Qt::LeftButton, Qt::ShiftModifier);
    QCoreApplication::sendEvent(&window, &move);
    if (!move.isAccepted()) return false;
    QDropEvent event(pos, actions, &data, Qt::LeftButton, Qt::ShiftModifier);
    QCoreApplication::sendEvent(&window, &event);
    return event.isAccepted() && event.dropAction() == Qt::CopyAction;
}

} // namespace

extern "C" bool some_qt_test_drop_file(const uint8_t *path, size_t size) {
    if (!size || size > size_t(std::numeric_limits<int>::max())) return false;
    return view_qt::test::query([=](QWindow &window) {
        const QByteArrayView bytes(reinterpret_cast<const char *>(path), qsizetype(size));
        if (!bytes.isValidUtf8() || bytes.contains('\0')) return false;
        QMimeData data;
        data.setUrls({QUrl::fromLocalFile(QFileInfo(QString::fromUtf8(bytes)).absoluteFilePath())});
        return drop(window, data, Qt::CopyAction);
    });
}

extern "C" bool some_qt_test_drops(bool enabled) {
    return view_qt::test::query([=](QWindow &window) {
        QMimeData data;
        data.setText("plain text");
        if (drop(window, data, Qt::CopyAction)) return false;
        const auto local = QUrl::fromLocalFile("/tmp/file 1");
        data.setUrls({local, QUrl("https://example.org/")});
        if (drop(window, data, Qt::CopyAction)) return false;
        data.setUrls({local, QUrl::fromLocalFile(QStringLiteral("/tmp/+\u00e9"))});
        if (drop(window, data, Qt::MoveAction)) return false;
        return drop(window, data, Qt::CopyAction | Qt::MoveAction) == enabled;
    });
}

extern "C" bool some_qt_test_input_devices() {
    return view_qt::test::query([](QWindow &window) {
        const auto pointer = [&](QEvent::Type kind, Qt::MouseButton button, QPointF point) {
            QMouseEvent input(kind, point, window.mapToGlobal(point), button,
                              kind == QEvent::MouseButtonPress ? button : Qt::NoButton, Qt::NoModifier);
            QCoreApplication::sendEvent(&window, &input);
        };
        pointer(QEvent::MouseMove, Qt::NoButton, {25, 30});
        if (window.cursor().shape() != Qt::IBeamCursor) return false;
        pointer(QEvent::MouseMove, Qt::NoButton, {35, 80});
        if (window.cursor().shape() != Qt::ArrowCursor) return false;
        for (auto button : {Qt::RightButton, Qt::MiddleButton}) {
            pointer(QEvent::MouseButtonPress, button, {35, 80});
            pointer(QEvent::MouseButtonRelease, button, {35, 80});
        }
        const auto key = [&](int code, Qt::KeyboardModifiers mods, const QString &text) {
            for (auto type : {QEvent::KeyPress, QEvent::KeyRelease}) {
                QKeyEvent event(type, code, mods, text);
                QCoreApplication::sendEvent(&window, &event);
            }
        };
        key(Qt::Key_A, Qt::ShiftModifier, "A");
        key(Qt::Key_Q, Qt::ControlModifier | Qt::AltModifier, "@");
        key(Qt::Key_S, Qt::ControlModifier, "s");
        key(Qt::Key_F1, Qt::NoModifier, {});
        key(Qt::Key_F24, Qt::NoModifier, {});
        return true;
    });
}
