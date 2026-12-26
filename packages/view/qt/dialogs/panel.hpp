#pragma once

#include <QWindow>
#include <functional>
#include <utility>

namespace view_dialogs {

enum class Kind { Open = 1, Save, Directory };
enum class Result { Selected = 1, Cancelled, Failed };
using Completion = std::function<void(Result, QByteArray)>;

// A window owns the panel until it finishes or the window closes.
// Finish at most once, even if a native reply races with cancellation.
class Panel : public QObject {
    Completion complete;

protected:
    Panel(QWindow &parent, Completion done) : QObject(&parent), complete(std::move(done)) {}

    void finish(Result result, QByteArray data = {}) {
        if (!complete) return;
        auto done = std::exchange(complete, {});
        deleteLater();
        done(result, std::move(data));
    }

    void abandon() { complete = {}; }
    bool pending() const { return bool(complete); }

public:
    static bool busy(QWindow &window) {
        for (auto *child : window.children()) {
            auto *panel = dynamic_cast<Panel *>(child);
            if (panel && panel->pending()) return true;
        }
        return false;
    }
};

void present(QWindow &window, Kind kind, const QString &title, const QString &name, Completion done);

} // namespace view_dialogs
