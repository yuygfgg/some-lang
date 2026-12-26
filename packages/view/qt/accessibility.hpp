#pragma once

#include <QAccessible>
#include <cstdint>
#include <memory>
#include <unordered_map>

namespace view_qt {

class Window;
struct Snapshot;

class Accessibility {
public:
    explicit Accessibility(Window &window);
    ~Accessibility();
    QAccessibleInterface *root();
    QAccessibleInterface *child(uint64_t id);
    void committed(const Snapshot &previous);

private:
    QObject *proxyFor(uint64_t id);
    Window &window;
    QAccessible::Id rootId;
    std::unordered_map<uint64_t, std::unique_ptr<QObject>> proxies;
};

} // namespace view_qt
