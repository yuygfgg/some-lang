#pragma once

#include "bridge.hpp"
#include <QWindow>
#include <future>

namespace view_qt::test {

template<class F> bool post(F fn, uint64_t key = 0) {
    try {
        return view_qt::postToWindow(key, std::move(fn));
    } catch (...) {
        return false;
    }
}

// Returning a result requires the window thread. A discarded invocation
// destroys the packaged task, so the worker also resumes on shutdown.
template<class F> bool query(F fn, uint64_t key = 0) {
    if (view_qt::windowContext()) return false;
    try {
        auto task = std::make_shared<std::packaged_task<bool(QWindow &)>>(std::move(fn));
        auto result = task->get_future();
        if (!post([task = std::move(task)](QWindow &window) { (*task)(window); }, key)) return false;
        return result.get();
    } catch (...) {
        return false;
    }
}

} // namespace view_qt::test
