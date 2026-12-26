#pragma once

#include <cstdint>
#include <functional>
#include <memory>

class QWindow;

namespace view_qt {

// These numbers match the platform's standard editing keys.
enum EditCommand : int32_t { SelectAll = 13, Copy, Cut, Paste, Undo, Redo };

class CocoaWindow {
public:
    using Enabled = std::function<bool(EditCommand)>;
    using Trigger = std::function<void(EditCommand)>;

    CocoaWindow(QWindow &window, Enabled enabled, Trigger trigger);
    ~CocoaWindow();
    void updateMenu();
    bool reducedMotion() const;

private:
    struct Items;
    std::unique_ptr<Items> items;
};

} // namespace view_qt
