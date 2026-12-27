#include "dispatch.hpp"
#include <QAccessible>
#include <QCoreApplication>
#include <QGuiApplication>
#include <QInputMethodEvent>
#include <QKeyEvent>
#include <QKeySequence>
#include <QMouseEvent>
#include <QPalette>
#include <QStringDecoder>
#include <QThread>
#include <QWheelEvent>
#include <QWindow>
#include <cmath>
#include <limits>
#include <optional>

namespace {

using view_qt::test::post;
using view_qt::test::query;

void pointer(QWindow &window, int32_t kind, QPointF pos) {
    const auto type = kind == 3 ? QEvent::MouseMove
                    : kind == 4 ? QEvent::MouseButtonPress : QEvent::MouseButtonRelease;
    const auto button = kind == 3 ? Qt::NoButton : Qt::LeftButton;
    const auto buttons = kind == 4 ? Qt::LeftButton : Qt::NoButton;
    QMouseEvent event(type, pos, window.mapToGlobal(pos), button, buttons, Qt::NoModifier);
    QCoreApplication::sendEvent(&window, &event);
}

QList<QAccessibleInterface *> named(QWindow &window, std::optional<QAccessible::Role> role,
                                    const uint8_t *data, size_t count) {
    auto *root = window.accessibleRoot();
    if (!root || !count || count > size_t(INT_MAX)) return {};
    const QByteArrayView bytes(reinterpret_cast<const char *>(data), qsizetype(count));
    if (!bytes.isValidUtf8()) return {};
    using Flag = QStringConverter::Flag;
    QStringDecoder decoder(QStringDecoder::Utf8, Flag::Stateless | Flag::ConvertInitialBom);
    const QString name = decoder(bytes);
    QList<QAccessibleInterface *> results;
    for (int i = 0; i < root->childCount(); ++i) {
        auto *child = root->child(i);
        if (child && (!role || child->role() == *role) && child->text(QAccessible::Name) == name)
            results.append(child);
    }
    return results;
}

QAccessibleInterface *enabledButton(QWindow &window, const uint8_t *label, size_t count) {
    QAccessibleInterface *match = nullptr;
    // Radios, checkboxes and switches expose the same press action.
    for (auto *child : named(window, std::nullopt, label, count)) {
        auto *actions = child->actionInterface();
        if (child->state().disabled || !actions ||
            !actions->actionNames().contains(QAccessibleActionInterface::pressAction())) continue;
        if (match) return nullptr;
        match = child;
    }
    return match;
}

} // namespace

extern "C" bool some_qt_test_pointer(int32_t kind, double x, double y) {
    if (!std::isfinite(x) || !std::isfinite(y) || kind < 3 || kind > 5) return false;
    return post([=](QWindow &window) { pointer(window, kind, {x, y}); });
}

extern "C" bool some_qt_test_has_name(const uint8_t *label, size_t count, bool button) {
    return query([=](QWindow &window) {
        const auto role = button ? QAccessible::Button : QAccessible::StaticText;
        return !named(window, role, label, count).isEmpty();
    });
}

extern "C" bool some_qt_test_slider_value(const uint8_t *label, size_t count, double *result) {
    return query([=](QWindow &window) {
        const auto matches = named(window, QAccessible::Slider, label, count);
        if (matches.size() != 1) return false;
        auto *range = matches.first()->valueInterface();
        if (!range) return false;
        bool ok = false;
        const double value = range->currentValue().toDouble(&ok);
        if (!ok || !std::isfinite(value)) return false;
        *result = value;
        return true;
    });
}

extern "C" bool some_qt_test_click_in(uint64_t key, const uint8_t *label, size_t count) {
    return query([=](QWindow &window) {
        auto *match = enabledButton(window, label, count);
        if (!match) return false;
        const auto pos = window.mapFromGlobal(match->rect().center());
        if (!QRect(QPoint(), window.size()).contains(pos)) return false;
        pointer(window, 4, pos);
        pointer(window, 5, pos);
        return true;
    }, key);
}

extern "C" bool some_qt_test_has_window(uint64_t key, const uint8_t *title, size_t count) {
    return query([=](QWindow &window) {
        const QByteArrayView text(reinterpret_cast<const char *>(title), qsizetype(count));
        return window.isVisible() && window.title().toUtf8() == text;
    }, key);
}

extern "C" bool some_qt_test_activate(const uint8_t *label, size_t count) {
    return query([=](QWindow &window) {
        auto *match = enabledButton(window, label, count);
        auto *actions = match ? match->actionInterface() : nullptr;
        const auto &press = QAccessibleActionInterface::pressAction();
        if (!actions || !actions->actionNames().contains(press)) return false;
        actions->doAction(press);
        return true;
    });
}

extern "C" bool some_qt_test_edit(const uint8_t *data, size_t count, size_t cursor, bool preedit) {
    if (cursor > count || count > size_t(INT_MAX)) return false;
    return query([=](QWindow &window) {
        const QByteArrayView bytes(reinterpret_cast<const char *>(data), qsizetype(count));
        if (!bytes.isValidUtf8() || !bytes.first(qsizetype(cursor)).isValidUtf8()) return false;
        using Flag = QStringConverter::Flag;
        QStringDecoder decoder(QStringDecoder::Utf8, Flag::Stateless | Flag::ConvertInitialBom);
        const QString text = decoder(bytes);
        QList<QInputMethodEvent::Attribute> attributes;
        if (preedit) {
            const QString prefix = decoder(bytes.first(qsizetype(cursor)));
            attributes.append({QInputMethodEvent::Cursor, int(prefix.size()), 1});
        }
        QInputMethodEvent input(preedit ? text : QString(), attributes);
        if (!preedit) input.setCommitString(text);
        QCoreApplication::sendEvent(&window, &input);
        return input.isAccepted();
    });
}

extern "C" bool some_qt_test_editor(const uint8_t *data, size_t count, bool selected) {
    return query([=](QWindow &window) {
        QInputMethodQueryEvent input(Qt::ImEnabled | Qt::ImSurroundingText |
                                     Qt::ImCurrentSelection | Qt::ImCursorRectangle);
        QCoreApplication::sendEvent(&window, &input);
        const auto text = input.value(Qt::ImSurroundingText).toString();
        const auto selection = input.value(Qt::ImCurrentSelection).toString();
        return input.value(Qt::ImEnabled).toBool() &&
               !input.value(Qt::ImCursorRectangle).toRectF().isEmpty() &&
               text.toUtf8() == QByteArrayView(reinterpret_cast<const char *>(data), qsizetype(count)) &&
               (selected ? selection == text : selection.isEmpty());
    });
}

extern "C" bool some_qt_test_wheel(double x, double y, int32_t dy) {
    if (!std::isfinite(x) || !std::isfinite(y) || !dy || dy == INT_MIN) return false;
    return post([=](QWindow &window) {
        const QPointF pos(x, y);
        QWheelEvent event(pos, window.mapToGlobal(pos), QPoint(0, -dy), QPoint(), Qt::NoButton,
                          Qt::NoModifier, Qt::ScrollUpdate, false);
        QCoreApplication::sendEvent(&window, &event);
    });
}

extern "C" bool some_qt_test_key(int32_t code, uint32_t bits) {
    static const int keys[] = {0, Qt::Key_Tab, Qt::Key_Return, Qt::Key_Space, Qt::Key_Escape,
                               Qt::Key_Left, Qt::Key_Right, Qt::Key_Up, Qt::Key_Down, Qt::Key_Home,
                               Qt::Key_End, Qt::Key_Backspace, Qt::Key_Delete};
    static const QKeySequence::StandardKey editing[] = {
        QKeySequence::SelectAll, QKeySequence::Copy, QKeySequence::Cut, QKeySequence::Paste,
        QKeySequence::Undo, QKeySequence::Redo, QKeySequence::MoveToPreviousPage,
        QKeySequence::MoveToNextPage, QKeySequence::MoveToStartOfDocument,
        QKeySequence::MoveToEndOfDocument, QKeySequence::MoveToPreviousWord,
        QKeySequence::MoveToNextWord, QKeySequence::DeleteStartOfWord, QKeySequence::DeleteEndOfWord,
    };
    const bool letter = (code >= 'A' && code <= 'Z') || (code >= '0' && code <= '9');
    const bool function = code >= 1001 && code <= 1024;
    if (code < 1 || (!letter && !function && code >= int(std::size(keys) + std::size(editing)))) return false;
    return post([=](QWindow &window) {
        Qt::KeyboardModifiers mods;
        int key = code;
        if (function) {
            key = Qt::Key_F1 + code - 1001;
        } else if (code < int(std::size(keys))) {
            key = keys[code];
        } else if (!letter) {
            const QKeySequence sequence(editing[code - std::size(keys)]);
            if (sequence.isEmpty()) return;
            key = sequence[0].key();
            mods = sequence[0].keyboardModifiers();
        }
        if (bits & 1) mods |= Qt::ShiftModifier;
        if (bits & 2) mods |= Qt::ControlModifier;
        if (bits & 4) mods |= Qt::AltModifier;
        if (bits & 8) mods |= Qt::MetaModifier;
        for (auto type : {QEvent::KeyPress, QEvent::KeyRelease}) {
            QKeyEvent event(type, key, mods, code == 3 ? QStringLiteral(" ") : QString(),
                            bool(bits & 16));
            QCoreApplication::sendEvent(&window, &event);
        }
    });
}

extern "C" bool some_qt_test_resize(int32_t width, int32_t height) {
    if (width < 1 || height < 1 || width > 32768 || height > 32768) return false;
    return post([=](QWindow &window) { window.resize(width, height); });
}

extern "C" bool some_qt_test_close_window(uint64_t key) {
    return post([](QWindow &window) { window.close(); }, key);
}

extern "C" bool some_qt_test_capture_in(uint64_t key, const uint8_t *path, size_t size) {
    if (!size || size > size_t(INT_MAX)) return false;
    return query([=](QWindow &window) {
        const QImage frame = window.property("_some_test_frame").value<QImage>();
        const auto name = QString::fromUtf8(reinterpret_cast<const char *>(path), qsizetype(size));
        if (name.contains(QChar::Null) || frame.isNull() || !frame.save(name, "PNG")) return false;
        window.setProperty("_some_test_capture", frame);
        return true;
    }, key);
}

extern "C" bool some_qt_test_capture(const uint8_t *path, size_t size) {
    return some_qt_test_capture_in(0, path, size);
}

extern "C" bool some_qt_test_changed(int32_t x, int32_t y, int32_t width, int32_t height) {
    if (width <= 0 || height <= 0) return false;
    return query([=](QWindow &window) {
        const auto frame = window.property("_some_test_frame").value<QImage>();
        const auto baseline = window.property("_some_test_capture").value<QImage>();
        const qreal scale = frame.devicePixelRatio();
        if (frame.isNull() || frame.size() != baseline.size() ||
            scale != baseline.devicePixelRatio()) return false;
        const QRectF area(x * scale, y * scale, width * scale, height * scale);
        const QRect pixels = area.intersected(frame.rect()).toAlignedRect();
        return !pixels.isEmpty() && frame.copy(pixels) != baseline.copy(pixels);
    });
}

extern "C" bool some_qt_test_show_window(uint64_t key, bool visible) {
    return query([=](QWindow &window) {
        window.setVisible(visible);
        return window.isVisible() == visible;
    }, key);
}

extern "C" bool some_qt_test_visible(bool visible) {
    return some_qt_test_show_window(0, visible);
}

extern "C" bool some_qt_test_palette(bool dark) {
    return post([=](QWindow &) {
        auto palette = QGuiApplication::palette();
        palette.setColor(QPalette::Window, dark ? Qt::black : Qt::white);
        palette.setColor(QPalette::WindowText, dark ? Qt::white : Qt::black);
        QGuiApplication::setPalette(palette);
    });
}

extern "C" bool some_qt_test_progress() {
    return query([](QWindow &) {
        using namespace view_qt;
        mediaUpdate(81, MediaPosition, 100, 500);
        mediaUpdate(81, MediaPosition, 150, 500);
        mediaUpdate(82, MediaPosition, 120, 600);
        mediaUpdate(82, 4, 120, 600);
        mediaUpdate(82, MediaPosition, 130, 600);
        mediaUpdate(82, MediaPosition, 140, 600);
        mediaUpdate(82, 8, 140, 600, "Failure");
        return true;
    });
}

extern "C" bool some_qt_test_quit() {
    return post([](QWindow &) { QGuiApplication::quit(); });
}

extern "C" bool some_qt_test_overflow() {
    return query([](QWindow &window) {
        QInputMethodEvent input;
        input.setCommitString(QString(8 * 1024 * 1024 + 1, QChar('a')));
        QCoreApplication::sendEvent(&window, &input);
        return input.isAccepted();
    });
}

namespace {
QAccessible::Id editorId = 0;
QAccessible::Id buttonId = 0;

bool checkQueries(QWindow &window, bool second) {
    if (QThread::currentThread() != qGuiApp->thread() || !window.isExposed()) return false;
    const auto image = window.property("_some_test_frame").value<QImage>();
    if (image.isNull() || image.devicePixelRatio() != window.devicePixelRatio() ||
        image.pixel(0, 0) != 0xff183453U) {
        qWarning("Frame pixels or device scale do not match the submission");
        return false;
    }
    const QString rocket = QStringLiteral("\U0001f680");
    const QString value = "A" + rocket + "x";
    QInputMethodQueryEvent ime(Qt::ImQueryAll);
    QCoreApplication::sendEvent(&window, &ime);
    if (!ime.value(Qt::ImEnabled).toBool() ||
        ime.value(Qt::ImSurroundingText).toString() != value ||
        ime.value(Qt::ImCurrentSelection).toString() != rocket ||
        ime.value(Qt::ImCursorPosition).toInt() != 3 ||
        ime.value(Qt::ImAnchorPosition).toInt() != 1 ||
        ime.value(Qt::ImCursorRectangle).toRectF().x() != 88) {
        qWarning("Input method snapshot mismatch");
        return false;
    }
    auto *root = window.accessibleRoot();
    if (!root || root->childCount() != (second ? 3 : 2)) {
        qWarning("Missing accessible window");
        return false;
    }
    auto *editor = root->child(0);
    auto *button = root->child(1);
    if (!editor || !button || editor != root->focusChild() || !editor->state().focused ||
        root->indexOfChild(button) != 1 || button->role() != QAccessible::Button ||
        editor->text(QAccessible::Name) != "Name" || editor->text(QAccessible::Value) != value ||
        button->text(QAccessible::Name) != "Run" || !button->actionInterface() ||
        !editor->textInterface() || !editor->editableTextInterface()) {
        qWarning("Accessible children do not match the scene");
        return false;
    }
    auto *text = editor->textInterface();
    int from = -1, to = -1;
    text->selection(0, &from, &to);
    if (from != 1 || to != 3 || text->characterCount() != 4 || text->cursorPosition() != 3 ||
        text->text(1, 3) != rocket || text->characterRect(1).width() <= 1 ||
        text->offsetAtPoint(text->characterRect(0).topLeft()) != 0) {
        qWarning() << "Accessible text geometry mismatch" << from << to << text->characterCount()
                   << text->cursorPosition() << text->text(1, 3) << text->characterRect(1)
                   << text->characterRect(0) << text->offsetAtPoint(text->characterRect(0).topLeft());
        return false;
    }
    if (second) {
        if (QAccessible::uniqueId(editor) != editorId || QAccessible::uniqueId(button) == buttonId ||
            QAccessible::accessibleInterface(buttonId)) {
            qWarning("Stale accessibility target after replacement");
            return false;
        }
        auto *other = root->child(2);
        if (!other || other->state().focused || !other->editableTextInterface()) return false;
        other->editableTextInterface()->replaceText(0, 1, "B");
        return true;
    }
    editorId = QAccessible::uniqueId(editor);
    buttonId = QAccessible::uniqueId(button);
    button->actionInterface()->doAction(QAccessibleActionInterface::pressAction());
    text->setSelection(0, 1, 3);
    editor->editableTextInterface()->replaceText(1, 3, "R");
    QInputMethodEvent preedit("ab", {{QInputMethodEvent::Cursor, 1, 1}});
    QCoreApplication::sendEvent(&window, &preedit);
    QInputMethodEvent commit;
    // Replace the selected rocket and one more character to its right.
    commit.setCommitString("+", 0, 1);
    QCoreApplication::sendEvent(&window, &commit);
    return true;
}
} // namespace

extern "C" bool some_qt_test_queries(bool second) {
    return query([=](QWindow &window) { return checkQueries(window, second); });
}

extern "C" bool some_qt_test_selection(const uint8_t *data, size_t count) {
    if (count > size_t(INT_MAX)) return false;
    return query([=](QWindow &window) {
        QInputMethodQueryEvent input(Qt::ImEnabled | Qt::ImCurrentSelection);
        QCoreApplication::sendEvent(&window, &input);
        return input.value(Qt::ImEnabled).toBool() &&
               input.value(Qt::ImCurrentSelection).toString().toUtf8() ==
                   QByteArrayView(reinterpret_cast<const char *>(data), qsizetype(count));
    });
}
