#include "dispatch.hpp"
#include <QAccessible>
#include <QClipboard>
#include <QFocusEvent>
#include <QGuiApplication>
#include <QInputMethodEvent>
#include <QKeyEvent>
#include <QMimeData>
#include <QMouseEvent>
#include <QPointer>
#include <QScreen>
#include <QSet>
#include <QWheelEvent>
#include <atomic>
#include <limits>

using view_qt::test::query;

namespace {
std::atomic<int32_t> starts = 0;
void applicationStarted() { ++starts; }
Q_COREAPP_STARTUP_FUNCTION(applicationStarted)

// The update hook belongs to the offscreen test process. Check ID resolution
// while the new snapshot and the corresponding Qt objects are still live.
struct Notifications {
    bool active = false;
    bool valid = true;
    QAccessible::UpdateHandler previous = nullptr;
    QSet<QAccessible::Event> missing{
        QAccessible::ObjectReorder, QAccessible::NameChanged, QAccessible::LocationChanged,
        QAccessible::StateChanged, QAccessible::TextUpdated, QAccessible::TextSelectionChanged,
        QAccessible::TextCaretMoved, QAccessible::Focus, QAccessible::ValueChanged,
    };
};

Notifications notifications;

void observe(QAccessibleEvent *event) {
    const auto id = event->uniqueId();
    auto *target = event->accessibleInterface();
    if (!id || !target || !target->isValid() || target->object() != event->object() ||
        target->window() != view_qt::windowContext() || QAccessible::accessibleInterface(id) != target) {
        qWarning() << "Invalid accessibility target" << event->type() << event->child() << id;
        notifications.valid = false;
    } else if (auto *value = dynamic_cast<QAccessibleValueChangeEvent *>(event)) {
        auto *slider = target->valueInterface();
        if (!slider || slider->currentValue() != value->value() || value->value().toDouble() != 8) {
            qWarning() << "Incorrect accessible value" << value->value();
            notifications.valid = false;
        }
    } else if (auto *edit = dynamic_cast<QAccessibleTextCursorEvent *>(event)) {
        auto *field = target->textInterface();
        if (!field || edit->cursorPosition() != field->cursorPosition()) {
            qWarning() << "Incorrect accessible caret" << event->type() << edit->cursorPosition();
            notifications.valid = false;
        } else if (auto *selection = dynamic_cast<QAccessibleTextSelectionEvent *>(event)) {
            int start, end;
            field->selection(0, &start, &end);
            if (start != selection->selectionStart() || end != selection->selectionEnd()) {
                qWarning() << "Incorrect accessible selection" << start << end;
                notifications.valid = false;
            }
        }
    }
    notifications.missing.remove(event->type());
}
} // namespace

extern "C" int32_t some_qt_test_starts() { return starts.load(); }

extern "C" bool some_qt_test_offscreen() {
    return qgetenv("QT_QPA_PLATFORM").startsWith("offscreen:configfile=");
}

// The first and last paragraphs are outside the viewport. The visible
// selection spans a supplementary character and a line break.
extern "C" bool some_qt_test_document(int32_t phase) {
    return query([=](QWindow &window) {
        const bool readonly = phase == 2;
        const auto glyph = phase ? QStringLiteral("\u00e9") : QStringLiteral("\U0001f680");
        const auto value = "top\nA" + glyph + "\nSecond\nend";
        const auto selection = glyph + "\nSe";
        auto *root = window.accessibleRoot();
        auto *field = root ? root->focusChild() : nullptr;
        if (!field || !field->state().multiLine || !field->state().selectableText ||
            bool(field->state().readOnly) != readonly || bool(field->editableTextInterface()) == readonly)
            return false;
        auto *text = field->textInterface();
        const int second = int(value.indexOf("Second"));
        if (!text || text->text(0, -1) != value || text->cursorPosition() != second + 2 ||
            !text->characterRect(0).isEmpty() || !text->characterRect(value.size() - 1).isEmpty())
            return false;
        const auto a = text->characterRect(4);
        const auto b = text->characterRect(second);
        if (a.isEmpty() || b.isEmpty() || a.bottom() >= b.top() ||
            text->offsetAtPoint(a.center()) != 4 || text->offsetAtPoint(b.center()) != second) return false;

        QInputMethodQueryEvent ime(Qt::ImEnabled | Qt::ImHints | Qt::ImSurroundingText |
            Qt::ImCurrentSelection | Qt::ImCursorPosition | Qt::ImAnchorPosition |
            Qt::ImCursorRectangle | Qt::ImAnchorRectangle);
        QCoreApplication::sendEvent(&window, &ime);
        if (ime.value(Qt::ImEnabled).toBool() == readonly) return false;
        if (!readonly && (!(ime.value(Qt::ImHints).toInt() & Qt::ImhMultiLine) ||
            ime.value(Qt::ImSurroundingText).toString() != value ||
            ime.value(Qt::ImCurrentSelection).toString() != selection ||
            ime.value(Qt::ImAnchorPosition).toInt() != 5 ||
            ime.value(Qt::ImCursorPosition).toInt() != second + 2 ||
            ime.value(Qt::ImAnchorRectangle).toRectF().y() != 20 ||
            ime.value(Qt::ImCursorRectangle).toRectF().y() != 60)) return false;

        auto command = [&](int code) {
            QKeyEvent event(QEvent::KeyPress, code, Qt::ControlModifier);
            QCoreApplication::sendEvent(&window, &event);
        };
        auto *clipboard = QGuiApplication::clipboard();
        command(Qt::Key_C);
        if (clipboard->text() != selection) return false;
        if (!phase) {
            command(Qt::Key_X);
            clipboard->setText(QStringLiteral("a\r\nb\u2028c"));
            command(Qt::Key_V);
            QInputMethodEvent commit(QStringLiteral("u\r\nv"), {{QInputMethodEvent::Selection, 9, 2},
                                                                  {QInputMethodEvent::Cursor, 3, 1}});
            commit.setCommitString(QStringLiteral("x\r\ny"));
            QCoreApplication::sendEvent(&window, &commit);
            // The first press must end this composition before delivery.
            // Offscreen has no native input context to commit it.
            const QPointF pos(35, 24);
            for (auto kind : {QEvent::MouseButtonPress, QEvent::MouseButtonDblClick,
                              QEvent::MouseButtonPress}) {
                QMouseEvent press(kind, pos, window.mapToGlobal(pos),
                                  Qt::LeftButton, Qt::LeftButton, Qt::NoModifier);
                QCoreApplication::sendEvent(&window, &press);
                QMouseEvent release(QEvent::MouseButtonRelease, pos, window.mapToGlobal(pos),
                                    Qt::LeftButton, Qt::NoButton, Qt::NoModifier);
                QCoreApplication::sendEvent(&window, &release);
            }
        }
        if (readonly) {
            clipboard->setText("unchanged");
            command(Qt::Key_X);
            command(Qt::Key_V);
            if (clipboard->text() != "unchanged") return false;
        }
        text->scrollToSubstring(0, 2);
        return true;
    });
}

extern "C" bool some_qt_test_ime_focus() {
    return query([](QWindow &) {
        auto *active = QGuiApplication::focusWindow();
        if (!active) return false;
        int fields = 0;
        for (auto *window : QGuiApplication::topLevelWindows()) {
            auto *root = window->accessibleRoot();
            auto *field = root ? root->focusChild() : nullptr;
            if (!field || !field->state().editable) continue;
            ++fields;
            QInputMethodEvent edit;
            edit.setCommitString(window == active ? "active" : "stale");
            QCoreApplication::sendEvent(window, &edit);
            if (edit.isAccepted() != (window == active)) return false;
        }
        return fields == 2;
    });
}

extern "C" bool some_qt_test_notifications(bool start) {
    return query([=](QWindow &) {
        if (QGuiApplication::platformName() != "offscreen") return false;
        if (start) {
            notifications = {};
            notifications.active = QAccessible::isActive();
            QAccessible::setActive(true);
            notifications.previous = QAccessible::installUpdateHandler(observe);
            return true;
        }
        QAccessible::installUpdateHandler(notifications.previous);
        const bool active = QAccessible::isActive();
        QAccessible::setActive(notifications.active);
        // Older offscreen plugins cannot enable delivery through setActive.
        if (!active) qInfo("Offscreen accessibility notifications unavailable");
        if (active && !notifications.missing.isEmpty())
            qWarning() << "Missing accessibility updates" << notifications.missing;
        return notifications.valid && (!active || notifications.missing.isEmpty());
    });
}

extern "C" bool some_qt_test_update(bool exposed) {
    return query([=](QWindow &window) {
        if (window.isExposed() != exposed) return false;
        QEvent update(QEvent::UpdateRequest);
        QCoreApplication::sendEvent(&window, &update);
        return true;
    });
}

// The test controls the refresh boundary, not the backend's frame queue.
extern "C" bool some_qt_test_pause_refresh(bool pause) {
    return query([=](QWindow &window) {
        class Gate final : public QObject {
        public:
            using QObject::QObject;
            bool eventFilter(QObject *, QEvent *event) override {
                return event->type() == QEvent::UpdateRequest;
            }
        };
        static QPointer<Gate> gate;
        if (!window.isExposed() || pause == bool(gate)) return false;
        if (pause) {
            gate = new Gate(&window);
            window.installEventFilter(gate);
        } else {
            delete gate.data();
        }
        return true;
    });
}

// The UI task waits for this call, so the entire burst is queued before
// the first poll. Keep the request independent of display refresh timing.
extern "C" bool some_qt_test_wheel_batch() {
    return query([](QWindow &window) {
        auto wheel = [&](int dx, int dy, Qt::ScrollPhase phase = Qt::ScrollUpdate,
                         int x = 30, Qt::KeyboardModifiers mods = Qt::NoModifier) {
            const QPointF pos(x, 60);
            QWheelEvent event(pos, window.mapToGlobal(pos), QPoint(-dx, -dy), QPoint(),
                              Qt::NoButton, mods, phase, false);
            QCoreApplication::sendEvent(&window, &event);
        };
        wheel(0, 1, Qt::ScrollBegin);
        wheel(0, 2, Qt::ScrollBegin);
        for (int i = 0; i < 64; ++i) wheel(0, 3);
        wheel(0, -5);
        wheel(0, -6);
        wheel(1, -5);
        wheel(3, -4);
        wheel(-1, -4);
        wheel(0, -4);
        wheel(0, 0);
        wheel(0, 0);
        wheel(0, 8);
        wheel(0, 9, Qt::ScrollMomentum);
        wheel(0, 10, Qt::ScrollEnd);
        wheel(0, 11, Qt::ScrollEnd);
        wheel(0, 12, Qt::NoScrollPhase);
        wheel(0, 13, Qt::NoScrollPhase);
        wheel(0, 14, Qt::NoScrollPhase, 31);
        wheel(0, 15, Qt::NoScrollPhase, 31, Qt::ShiftModifier);
        QKeyEvent down(QEvent::KeyPress, Qt::Key_Tab, Qt::NoModifier);
        QCoreApplication::sendEvent(&window, &down);
        wheel(0, 16, Qt::NoScrollPhase, 31, Qt::ShiftModifier);
        QKeyEvent up(QEvent::KeyRelease, Qt::Key_Tab, Qt::NoModifier);
        QCoreApplication::sendEvent(&window, &up);
        return true;
    });
}

extern "C" bool some_qt_test_screen(bool scaled) {
    return query([=](QWindow &window) {
        if (QGuiApplication::platformName() != "offscreen") return false;
        const QString name = scaled ? "scaled" : "regular";
        for (auto *screen : QGuiApplication::screens()) {
            if (screen->name() != name) continue;
            window.setScreen(screen);
            window.setPosition(screen->geometry().topLeft() + QPoint(10, 10));
            window.resize(320, 240);
            return window.screen() == screen;
        }
        return false;
    });
}

extern "C" bool some_qt_test_raster() {
    return query([](QWindow &window) {
        const QImage frame = window.property("_some_test_frame").value<QImage>();
        const qreal scale = window.devicePixelRatio();
        if (frame.isNull() || frame.devicePixelRatio() != scale ||
            frame.width() != qCeil(window.width() * scale) ||
            frame.height() != qCeil(window.height() * scale)) return false;
        auto *root = window.accessibleRoot();
        if (!root || !root->focusChild()) return false;
        auto *text = root->focusChild()->textInterface();
        return text && text->offsetAtPoint(text->characterRect(0).topLeft()) == 0;
    });
}

// Exercise Qt's two coordinate spaces. The fixture selects the rocket in
// A, rocket, x. Applying B yields ABx before Qt selects the final x.
extern "C" bool some_qt_test_edits() {
    return query([](QWindow &window) {
        if (QGuiApplication::platformName() != "offscreen") return false;
        auto *clipboard = QGuiApplication::clipboard();
        auto *nonText = new QMimeData;
        nonText->setData("application/octet-stream", "binary");
        clipboard->setMimeData(nonText);
        QKeyEvent paste(QEvent::KeyPress, Qt::Key_V, Qt::ControlModifier);
        QCoreApplication::sendEvent(&window, &paste);
        const auto separators = QStringLiteral("\r\n\u0085\u2028\u2029");
        clipboard->setText(separators);
        QCoreApplication::sendEvent(&window, &paste);
        clipboard->setText("one" + separators + "two");
        QCoreApplication::sendEvent(&window, &paste);

        QInputMethodEvent combined("uv", {{QInputMethodEvent::Selection, 2, 1},
                                           {QInputMethodEvent::Cursor, 1, 1}});
        combined.setCommitString("B");
        QCoreApplication::sendEvent(&window, &combined);
        QFocusEvent loss(QEvent::FocusOut);
        QCoreApplication::sendEvent(&window, &loss);

        // No new scene has been submitted. In the original selection, a
        // replacement spanning one character on each side consumes all A...x.
        QInputMethodEvent spanning;
        spanning.setCommitString("Z", -1, 2);
        QCoreApplication::sendEvent(&window, &spanning);
        // Inserting before A leaves A between the edit and the selection.
        // One replacement must preserve it and put the caret before it.
        QInputMethodEvent separate;
        separate.setCommitString("+", -1, 0);
        QCoreApplication::sendEvent(&window, &separate);
        auto *root = window.accessibleRoot();
        auto *child = root ? root->focusChild() : nullptr;
        auto *text = child ? child->textInterface() : nullptr;
        const auto character = QStringLiteral("\U0001f680");
        return text && child->state().selectableText && child->state().editable &&
               text->text(1, 2) == character && text->text(2, 3) == character;
    });
}

extern "C" bool some_qt_test_replace_pair() {
    return query([](QWindow &window) {
        QInputMethodEvent replacement;
        replacement.setCommitString("+", -2, 2);
        QCoreApplication::sendEvent(&window, &replacement);
        return replacement.isAccepted();
    });
}

extern "C" bool some_qt_test_disabled() {
    return query([](QWindow &window) {
        auto *root = window.accessibleRoot();
        auto *child = root ? root->child(0) : nullptr;
        if (!child || root->focusChild() || child->editableTextInterface()) return false;
        const auto state = child->state();
        QInputMethodQueryEvent ime(Qt::ImEnabled | Qt::ImReadOnly);
        QCoreApplication::sendEvent(&window, &ime);
        return state.disabled && state.readOnly && !state.selectableText && !state.editable &&
               !ime.value(Qt::ImEnabled).toBool() && ime.value(Qt::ImReadOnly).toBool();
    });
}

extern "C" bool some_qt_test_controls(bool disabled) {
    return query([=](QWindow &window) {
        using Action = QAccessibleActionInterface;
        auto *root = window.accessibleRoot();
        if (!root || root->childCount() != 8) return false;
        auto *button = root->child(1);
        auto *group = root->child(2);
        auto *slider = root->child(3);
        if (!button || !button->actionInterface() || button->valueInterface() ||
            !group || group->role() != QAccessible::Grouping || !group->state().focusable ||
            !slider || slider->role() != QAccessible::Slider ||
            group->state().disabled != disabled || slider->state().disabled != disabled)
            return false;
        auto *press = group->actionInterface();
        auto *adjust = slider->actionInterface();
        auto *value = slider->valueInterface();
        if (!press || !adjust || !value || press->actionNames().isEmpty() != disabled ||
            adjust->actionNames().isEmpty() != disabled ||
            value->minimumValue().toDouble() != -5 || value->maximumValue().toDouble() != 10 ||
            value->currentValue().toDouble() != (disabled ? 8 : 2.5) ||
            value->minimumStepSize().toDouble() != 0.5) return false;
        press->doAction(Action::setFocusAction());
        press->doAction(Action::pressAction());
        adjust->doAction(Action::setFocusAction());
        adjust->doAction(Action::increaseAction());
        adjust->doAction(Action::decreaseAction());
        value->setCurrentValue(7.5);
        value->setCurrentValue(12);
        // None of these requests can edit the control.
        value->setCurrentValue(QStringLiteral("invalid"));
        value->setCurrentValue(std::numeric_limits<double>::quiet_NaN());
        adjust->doAction(Action::pressAction());
        auto *progress = root->child(4);
        if (!progress || progress->role() != QAccessible::ProgressBar || progress->state().focusable ||
            !progress->state().readOnly || progress->actionInterface() || !progress->valueInterface() ||
            progress->valueInterface()->currentValue() != value->currentValue()) return false;
        progress->valueInterface()->setCurrentValue(4);
#if QT_VERSION >= QT_VERSION_CHECK(6, 11, 0)
        constexpr auto switchRole = QAccessible::Switch;
#else
        constexpr auto switchRole = QAccessible::CheckBox;
#endif
        int index = 5;
        for (auto role : {QAccessible::CheckBox, QAccessible::RadioButton, switchRole}) {
            auto *choice = root->child(index++);
            if (!choice || choice->role() != role || !choice->state().checkable ||
                !choice->state().focusable || choice->state().checked != disabled ||
                choice->state().disabled != disabled) return false;
            auto *actions = choice->actionInterface();
            if (!actions || actions->actionNames().contains(Action::toggleAction()) == disabled) return false;
            actions->doAction(Action::toggleAction());
        }
        button->actionInterface()->doAction(Action::pressAction());
        // A request does not change the committed scene.
        return value->currentValue().toDouble() == (disabled ? 8 : 2.5);
    });
}

extern "C" bool some_qt_test_bidi(double expectedAnchor) {
    return query([=](QWindow &window) {
        auto *root = window.accessibleRoot();
        auto *child = root ? root->focusChild() : nullptr;
        auto *text = child ? child->textInterface() : nullptr;
        if (!text || text->characterCount() != 5) return false;
        // The three Hebrew letters run right to left between A and B.
        const auto middle = text->characterRect(2);
        if (text->characterRect(1).center().x() <= middle.center().x() ||
            text->characterRect(3).center().x() >= middle.center().x()) {
            qWarning() << "Incorrect visual order" << text->characterRect(1)
                       << middle << text->characterRect(3);
            return false;
        }
        for (int i = 0; i < 5; ++i) {
            const auto rect = text->characterRect(i);
            const auto hit = text->offsetAtPoint(rect.center());
            if (hit != i) {
                qWarning() << "Incorrect accessible hit" << i << rect << hit;
                return false;
            }
        }

        // Qt's anchor and the application's cursor must agree at the same
        // UTF-8 offset, independent of the run's direction.
        QInputMethodQueryEvent ime(Qt::ImAnchorRectangle | Qt::ImAnchorPosition | Qt::ImCursorRectangle);
        QCoreApplication::sendEvent(&window, &ime);
        const auto anchor = ime.value(Qt::ImAnchorRectangle).toRectF();
        const auto cursor = ime.value(Qt::ImCursorRectangle).toRectF();
        if (ime.value(Qt::ImAnchorPosition).toInt() != 2 ||
            qAbs(anchor.x() - expectedAnchor) > 0.01 || anchor.y() != cursor.y() ||
            anchor.size() != cursor.size()) {
            qWarning() << "Incorrect anchor" << ime.value(Qt::ImAnchorPosition) << anchor << expectedAnchor;
            return false;
        }
        return true;
    });
}
