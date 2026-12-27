#include "accessibility.hpp"
#include "window.hpp"
#include <QAccessibleObject>
#include <QGuiApplication>
#include <algorithm>
#include <cmath>

namespace view_qt {
namespace {

bool hasRange(const Semantic &item) {
    return (item.role == Slider || item.role == ProgressBar) && item.range.step > 0;
}

bool checkable(const Semantic &item) {
    return item.role == CheckBox || item.role == RadioButton || item.role == Switch;
}

bool disabled(const Semantic &item) {
    return (item.flags & Disabled) || (hasRange(item) && item.range.minimum == item.range.maximum);
}

QAccessible::State semanticState(const Semantic &item) {
    QAccessible::State state;
    state.focused = bool(item.flags & Focused);
    state.disabled = disabled(item);
    state.checked = bool(item.flags & Checked);
    state.checkable = checkable(item) || state.checked;
    state.focusable = item.role == Button || item.role == TextField || item.role == Slider || checkable(item) ||
                      (item.role == Group && (item.flags & (Focusable | Activatable)));
    state.selectableText = item.role == TextField && !state.disabled;
    state.editable = state.selectableText && (item.flags & Editable);
    state.passwordEdit = bool(item.flags & Password);
    state.readOnly = item.role == ProgressBar || (item.role == TextField && !state.editable);
    state.multiLine = item.flags & Multiline ? 1 : 0;
    return state;
}

// Proxies own no text or geometry. The accessible object follows a live
// semantic ID and reads the same snapshot as the input method.
struct Proxy final : QObject {
    Window &owner;
    uint64_t id;
    Proxy(Window &owner, uint64_t id) : owner(owner), id(id) {}
};

class Control final : public QAccessibleObject, public QAccessibleActionInterface,
                      public QAccessibleValueInterface,
                      public QAccessibleTextInterface, public QAccessibleEditableTextInterface {
public:
    explicit Control(Proxy *proxy) : QAccessibleObject(proxy), owner(proxy->owner), id(proxy->id) {}

    bool isValid() const override { return QAccessibleObject::isValid() && node(); }
    QWindow *window() const override { return &owner; }
    QAccessibleInterface *parent() const override { return owner.accessibleRoot(); }
    int childCount() const override { return 0; }
    int indexOfChild(const QAccessibleInterface *) const override { return -1; }
    QAccessibleInterface *child(int) const override { return nullptr; }
    QAccessibleInterface *childAt(int, int) const override { return nullptr; }

    QRect rect() const override {
        auto *item = node();
        return item ? owner.screenRect(bounds(item->rect)) : QRect();
    }

    QString text(QAccessible::Text type) const override {
        if (auto *item = node()) {
            if (type == QAccessible::Name) return owner.current().label(*item);
            if (type == QAccessible::Value) {
                if (hasRange(*item)) return QString::number(item->range.current, 'g', 15);
                return owner.current().value(*item);
            }
        }
        return {};
    }

    void setText(QAccessible::Text type, const QString &value) override {
        if (type != QAccessible::Value) return;
        if (valueInterface()) setCurrentValue(value);
        else if (state().editable) replaceText(0, text(type).size(), value);
    }

    QAccessible::Role role() const override {
        auto *item = node();
        if (!item) return QAccessible::NoRole;
        switch (item->role) {
        case Button: return QAccessible::Button;
        case TextField: return QAccessible::EditableText;
        case Group: return QAccessible::Grouping;
        case Slider: return QAccessible::Slider;
        case CheckBox: return QAccessible::CheckBox;
        case RadioButton: return QAccessible::RadioButton;
        case ProgressBar: return QAccessible::ProgressBar;
#if QT_VERSION >= QT_VERSION_CHECK(6, 11, 0)
        case Switch: return QAccessible::Switch;
#else
        case Switch: return QAccessible::CheckBox;
#endif
        default: return QAccessible::StaticText;
        }
    }

    QAccessible::State state() const override {
        if (auto *item = node()) return semanticState(*item);
        QAccessible::State value;
        value.invalid = true;
        return value;
    }

    void *interface_cast(QAccessible::InterfaceType type) override {
        if (type == QAccessible::ActionInterface && state().focusable)
            return static_cast<QAccessibleActionInterface *>(this);
        if (type == QAccessible::ValueInterface && range())
            return static_cast<QAccessibleValueInterface *>(this);
        if (type == QAccessible::TextInterface && role() == QAccessible::EditableText)
            return static_cast<QAccessibleTextInterface *>(this);
        if (type == QAccessible::EditableTextInterface && state().editable)
            return static_cast<QAccessibleEditableTextInterface *>(this);
        return nullptr;
    }

    QStringList actionNames() const override {
        const auto *item = node();
        if (!item || disabled(*item) || !semanticState(*item).focusable) return {};
        if (checkable(*item)) return {toggleAction(), pressAction(), setFocusAction()};
        if (item->role == Button || (item->role == Group && (item->flags & Activatable)))
            return {pressAction(), setFocusAction()};
        if (hasRange(*item)) return {increaseAction(), decreaseAction(), setFocusAction()};
        return {setFocusAction()};
    }

    void doAction(const QString &action) override {
        if (!actionNames().contains(action)) return;
        if (action == pressAction() || action == toggleAction()) invoke(0);
        else if (action == setFocusAction()) invoke(1);
        else if (action == increaseAction()) invoke(3);
        else if (action == decreaseAction()) invoke(4);
    }

    QStringList keyBindingsForAction(const QString &) const override { return {}; }

    QVariant currentValue() const override { return number(&ValueRange::current); }
    QVariant minimumValue() const override { return number(&ValueRange::minimum); }
    QVariant maximumValue() const override { return number(&ValueRange::maximum); }
    QVariant minimumStepSize() const override { return number(&ValueRange::step); }
    void setCurrentValue(const QVariant &value) override {
        const auto *r = range();
        if (!r || state().disabled || state().readOnly) return;
        bool ok;
        const double requested = value.toDouble(&ok);
        if (ok && std::isfinite(requested))
            invoke(2, std::clamp(requested, r->minimum, r->maximum));
    }

    void replaceText(int start, int end, const QString &value) override {
        if (auto *item = node()) {
            if (!(item->flags & Focused) && (item->flags & Editable)) doAction(setFocusAction());
            owner.replace(*item, start, end, value);
        }
    }
    void deleteText(int start, int end) override { replaceText(start, end, {}); }
    void insertText(int offset, const QString &value) override { replaceText(offset, offset, value); }

    int selectionCount() const override {
        auto *item = node();
        return item && item->anchor != item->cursor ? 1 : 0;
    }

    void selection(int index, int *start, int *end) const override {
        *start = *end = -1;
        if (index != 0 || !selectionCount()) return;
        const auto &item = *node();
        *start = owner.current().utf16Offset(item, std::min(item.anchor, item.cursor));
        *end = owner.current().utf16Offset(item, std::max(item.anchor, item.cursor));
    }

    void setSelection(int index, int start, int end) override {
        if (auto *item = node(); index == 0 && item && !(item->flags & Disabled))
            owner.select(*item, start, end);
    }
    void addSelection(int start, int end) override { setSelection(0, start, end); }
    void removeSelection(int index) override { setSelection(index, cursorPosition(), cursorPosition()); }

    int cursorPosition() const override {
        if (auto *item = node())
            return owner.current().utf16Offset(*item, item->cursor);
        return -1;
    }
    void setCursorPosition(int offset) override { setSelection(0, offset, offset); }
    int characterCount() const override { return int(text(QAccessible::Value).size()); }
    QString text(int start, int end) const override {
        const QString value = text(QAccessible::Value);
        if (start < 0 || start > value.size()) return {};
        if (end == -1) end = int(value.size());
        if (end < start) return {};
        const auto span = utf16Range(value, start, end);
        return value.sliced(span.start, span.length());
    }

    QRect characterRect(int offset) const override {
        const auto *item = node();
        if (!item || offset < 0) return {};
        const auto value = owner.current().value(*item);
        if (offset > value.size()) return {};
        return owner.characterRect(*item, utf8Offset(value, offset));
    }

    int offsetAtPoint(const QPoint &point) const override {
        if (auto *item = node(); item && owner.screenRect(bounds(item->rect)).contains(point))
            return owner.characterAt(*item, point);
        return -1;
    }

    QString attributes(int, int *start, int *end) const override {
        *start = 0;
        *end = characterCount();
        return {};
    }

    void scrollToSubstring(int start, int end) override {
        if (auto *item = node(); item && (item->flags & Multiline) && !disabled(*item))
            owner.reveal(*item, start, end);
    }

private:
    const Semantic *node() const { return owner.current().find(id); }

    const ValueRange *range() const {
        const auto *item = node();
        return item && hasRange(*item) ? &item->range : nullptr;
    }

    QVariant number(double ValueRange::*field) const {
        if (auto *r = range()) return r->*field;
        return {};
    }

    void invoke(int32_t action, double value = 0) {
        auto event = owner.input(Invoke);
        event.target = id;
        event.key = action;
        event.x = value;
        owner.send(event);
    }

    Window &owner;
    uint64_t id;
};

class Root final : public QAccessibleObject {
public:
    Root(Window &window, Accessibility &tree)
        : QAccessibleObject(&window), owner(window), tree(tree) {}
    QWindow *window() const override { return &owner; }
    QAccessibleInterface *parent() const override {
        return QAccessible::queryAccessibleInterface(qGuiApp);
    }
    int childCount() const override { return int(owner.current().nodes.size()); }
    int indexOfChild(const QAccessibleInterface *child) const override {
        if (!child) return -1;
        auto *proxy = dynamic_cast<Proxy *>(child->object());
        if (!proxy || &proxy->owner != &owner) return -1;
        return owner.current().indexOf(proxy->id);
    }
    QAccessibleInterface *child(int index) const override {
        const auto &nodes = owner.current().nodes;
        if (index < 0 || size_t(index) >= nodes.size()) return nullptr;
        return tree.child(nodes[size_t(index)].id);
    }
    QAccessibleInterface *childAt(int x, int y) const override {
        const QPoint point(x, y);
        const auto &nodes = owner.current().nodes;
        for (auto it = nodes.rbegin(); it != nodes.rend(); ++it)
            if (owner.screenRect(bounds(it->rect)).contains(point)) return tree.child(it->id);
        return nullptr;
    }
    QAccessibleInterface *focusChild() const override {
        const auto *item = owner.current().focused();
        return item ? tree.child(item->id) : nullptr;
    }
    QString text(QAccessible::Text type) const override {
        return type == QAccessible::Name ? owner.title() : QString();
    }
    QRect rect() const override { return owner.geometry(); }
    QAccessible::Role role() const override { return QAccessible::Window; }
    QAccessible::State state() const override {
        QAccessible::State value;
        value.active = owner.isActive();
        value.invisible = !owner.isVisible();
        return value;
    }

private:
    Window &owner;
    Accessibility &tree;
};

} // namespace

Accessibility::Accessibility(Window &window) : window(window) {
    rootId = QAccessible::registerAccessibleInterface(new Root(window, *this));
}

Accessibility::~Accessibility() {
    proxies.clear();
    QAccessible::deleteAccessibleInterface(rootId);
}

QAccessibleInterface *Accessibility::root() {
    return QAccessible::accessibleInterface(rootId);
}

QObject *Accessibility::proxyFor(uint64_t id) {
    auto &proxy = proxies[id];
    if (!proxy) {
        auto object = std::make_unique<Proxy>(window, id);
        QAccessible::registerAccessibleInterface(new Control(object.get()));
        proxy = std::move(object);
    }
    return proxy.get();
}

QAccessibleInterface *Accessibility::child(uint64_t id) {
    return QAccessible::queryAccessibleInterface(proxyFor(id));
}

void Accessibility::committed(const Snapshot &previous) {
    const auto &next = window.current();
    for (auto it = proxies.begin(); it != proxies.end();) {
        if (next.find(it->first)) ++it;
        else it = proxies.erase(it);
    }
    if (!QAccessible::isActive()) return;
    // Our interfaces all have QObjects. Use the object constructors so Qt
    // resolves the interface ID without interpreting it as a child index.
    bool reordered = previous.nodes.size() != next.nodes.size();
    for (size_t i = 0; !reordered && i < next.nodes.size(); ++i)
        reordered = previous.nodes[i].id != next.nodes[i].id;
    if (reordered) {
        QAccessibleEvent event(&window, QAccessible::ObjectReorder);
        QAccessible::updateAccessibility(&event);
    }
    for (const auto &item : next.nodes) {
        const auto *old = previous.find(item.id);
        if (!old) continue;
        if (previous.label(*old) != next.label(item)) {
            QAccessibleEvent event(proxyFor(item.id), QAccessible::NameChanged);
            QAccessible::updateAccessibility(&event);
        }
        if (bounds(old->rect) != bounds(item.rect)) {
            QAccessibleEvent event(proxyFor(item.id), QAccessible::LocationChanged);
            QAccessible::updateAccessibility(&event);
        }
        const auto stateFlags = Focused | Disabled | Checked | Editable | Focusable | Activatable | Multiline | Password;
        if (((old->flags ^ item.flags) & stateFlags) || old->role != item.role || disabled(*old) != disabled(item)) {
            const auto before = semanticState(*old);
            const auto after = semanticState(item);
            QAccessible::State state;
            state.focused = before.focused != after.focused;
            state.focusable = before.focusable != after.focusable;
            state.disabled = before.disabled != after.disabled;
            state.checked = before.checked != after.checked;
            state.checkable = before.checkable != after.checkable;
            state.selectableText = before.selectableText != after.selectableText;
            state.editable = before.editable != after.editable;
            state.passwordEdit = before.passwordEdit != after.passwordEdit;
            state.readOnly = before.readOnly != after.readOnly;
            state.multiLine = before.multiLine != after.multiLine;
            QAccessibleStateChangeEvent event(proxyFor(item.id), state);
            QAccessible::updateAccessibility(&event);
        }
        if (hasRange(item) && (old->range.current != item.range.current ||
                               old->range.minimum != item.range.minimum ||
                               old->range.maximum != item.range.maximum ||
                               old->range.step != item.range.step)) {
            QAccessibleValueChangeEvent event(proxyFor(item.id), item.range.current);
            QAccessible::updateAccessibility(&event);
        }
        if (item.role != TextField) continue;
        // Notify readers of the edited range. Scrolling and cursor moves
        // carry an empty replacement and need no document conversion.
        const bool delta = item.flags & TextReplacement;
        const size_t start = delta ? item.replace_start : 0;
        const size_t removed = delta ? item.replace_length : old->value_length;
        const size_t inserted = item.value_length - (old->value_length - removed);
        const auto before = previous.substring(*old, start, removed);
        const auto after = next.substring(item, start, inserted);
        if (before == after && old->cursor == item.cursor && old->anchor == item.anchor) continue;

        auto *target = proxyFor(item.id);
        const int cursor = next.utf16Offset(item, item.cursor);
        if (before != after) {
            QAccessibleTextUpdateEvent event(target, previous.utf16Offset(*old, start), before, after);
            event.setCursorPosition(cursor);
            QAccessible::updateAccessibility(&event);
        }
        const bool selected = item.cursor != item.anchor;
        if (selected || old->cursor != old->anchor) {
            // A cleared selection has no endpoints. The caret is independent.
            const int anchor = next.utf16Offset(item, item.anchor);
            QAccessibleTextSelectionEvent event(target, selected ? std::min(anchor, cursor) : -1,
                                                selected ? std::max(anchor, cursor) : -1);
            event.setCursorPosition(cursor);
            QAccessible::updateAccessibility(&event);
        } else if (old->cursor != item.cursor) {
            QAccessibleTextCursorEvent event(target, cursor);
            QAccessible::updateAccessibility(&event);
        }
    }
    auto *oldFocus = previous.focused();
    auto *focus = next.focused();
    if (focus && (!oldFocus || focus->id != oldFocus->id)) {
        QAccessibleEvent event(proxyFor(focus->id), QAccessible::Focus);
        QAccessible::updateAccessibility(&event);
    }
}

} // namespace view_qt
