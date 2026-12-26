#include "bridge.hpp"
#include "window.hpp"
#include "some_event.h"
#include <QGuiApplication>
#include <QScreen>
#include <chrono>
#include <cmath>
#include <cstring>
#include <deque>
#include <future>
#include <limits>
#include <map>
#include <mutex>
#include <stdexcept>
#include <utility>
#include <vector>
#ifdef Q_OS_MACOS
#include <pthread.h>
#elif defined(Q_OS_LINUX)
#include <sys/syscall.h>
#include <unistd.h>
#endif

namespace view_qt {

uint64_t nowMs() {
    using namespace std::chrono;
    return duration_cast<milliseconds>(steady_clock::now().time_since_epoch()).count();
}

namespace {

bool sameDirection(double a, double b) {
    return (a == 0 && b == 0) || (a < 0 && b < 0) || (a > 0 && b > 0);
}

struct Message {
    Input input;
    QByteArray bytes;
    Qt::ScrollPhase phase;

    // A reversal can move away from a scroll limit. Summing across it
    // would lose motion. Keep axis changes and gesture boundaries too.
    bool continuesScroll(const Input &next, Qt::ScrollPhase nextPhase) const {
        return phase == nextPhase && phase != Qt::ScrollBegin && phase != Qt::ScrollEnd &&
               input.x == next.x && input.y == next.y && input.mods == next.mods &&
               (next.dx != 0 || next.dy != 0) &&
               sameDirection(input.dx, next.dx) && sameDirection(input.dy, next.dy);
    }

    bool merge(Input next, Qt::ScrollPhase nextPhase) {
        if (!bytes.isEmpty() || next.window != input.window || next.kind != input.kind ||
            next.frame != input.frame) return false;
        switch (input.kind) {
        case Move:
        case Resize:
        case Tick:
        case Appearance:
            break;
        case Media:
            if (input.target != next.target || input.key != MediaPosition || next.key != MediaPosition)
                return false;
            break;
        case Scroll:
            if (!continuesScroll(next, nextPhase)) return false;
            next.dx += input.dx;
            next.dy += input.dy;
            if (!std::isfinite(next.dx) || !std::isfinite(next.dy)) return false;
            break;
        default:
            return false;
        }
        input = next;
        return true;
    }
};

void wake(void *waiter) {
    if (waiter) {
        some_event_signal(waiter);
        some_event_release(waiter);
    }
}

class Queue;

// All GUI commands go through this receiver in posting order, including
// opening and destroying windows. Only the GUI thread accesses its contents.
class Windows final : public QObject {
public:
    explicit Windows(Queue &queue) : queue(queue) {}
    void open(uint64_t id, const QString &title, const WindowSpec &spec);
    void close(uint64_t id) { windows.erase(id); }
    Window &at(uint64_t id) { return *windows.at(id); }

    void video(uint64_t id, const VideoPaint &paint) {
        if (paint) streams[id] = paint;
        else streams.erase(id);
        for (auto &entry : windows) entry.second->video(id, paint);
    }

private:
    void placeAdditional(Window &window);
    Queue &queue;
    std::map<uint64_t, std::unique_ptr<Window>> windows;
    std::map<uint64_t, VideoPaint> streams;
};

bool validSize(const WindowSpec &spec) {
    return spec.width > 0 && spec.height > 0 && spec.width <= 32768 && spec.height <= 32768 &&
           spec.min_width > 0 && spec.min_height > 0 &&
           spec.min_width <= spec.max_width && spec.min_height <= spec.max_height &&
           spec.max_width <= 32768 && spec.max_height <= 32768;
}

class Queue {
public:
    ~Queue() { wake(waiter); }

    bool isStopped() {
        std::lock_guard lock(mutex);
        return stopped;
    }

    void arm(void *ready) {
        void *previous;
        bool available;
        {
            std::lock_guard lock(mutex);
            available = !events.empty() || stopped;
            previous = std::exchange(waiter, available ? nullptr : some_event_retain(ready));
        }
        if (previous) some_event_release(previous);
        if (available) some_event_signal(ready);
    }

    QtDelivery poll() {
        std::lock_guard lock(mutex);
        if (events.empty()) return {};
        auto &first = events.front();
        QtDelivery result{};
        result.input = first.input;
        result.count = size_t(first.bytes.size());
        if (result.count) result.text = new QByteArray(std::move(first.bytes));
        queuedBytes -= result.count;
        events.pop_front();
        return result;
    }

    void push(Input input, QByteArray bytes = {}, Qt::ScrollPhase phase = Qt::NoScrollPhase) {
        void *ready;
        {
            std::lock_guard lock(mutex);
            if (stopped) return;
            auto window = routes.find(input.window);
            if (window == routes.end() && (input.window != 0 || input.kind != Error)) return;
            if (input.kind == Presented) window->second.inFlight = false;
            // Never merge across a click, an edit or a presentation.
            if (bytes.isEmpty() && !events.empty() && events.back().merge(input, phase)) return;
            if (events.size() >= 4096 || size_t(bytes.size()) > 8 * 1024 * 1024 - queuedBytes) {
                input.kind = Error;
                bytes = "Qt input queue capacity exceeded";
            }
            if (input.kind == Error) stopped = true;
            queuedBytes += size_t(bytes.size());
            events.push_back({input, std::move(bytes), phase});
            ready = std::exchange(waiter, nullptr);
        }
        wake(ready);
    }

    void fail(const char *message) {
        Input error{};
        error.kind = Error;
        error.time_ms = nowMs();
        error.scale = 1;
        error.start = -1;
        push(error, message);
    }

    bool attach(Windows &windows) {
        std::lock_guard lock(mutex);
        if (finished || stopped || target) return false;
        routes.emplace(0, Route{0, false});
        target = &windows;
        return true;
    }

    void detach() {
        bool unexpected;
        {
            std::lock_guard lock(mutex);
            target = nullptr;
            unexpected = !finished && !stopped;
        }
        if (unexpected) fail("Qt event loop exited before shutdown");
    }

    bool open(uint64_t id, uint64_t key, QString title, const WindowSpec &spec) {
        std::lock_guard lock(mutex);
        if (!validSize(spec) || !id || id <= lastHandle) return false;
        for (const auto &entry : routes) if (entry.second.key == key) return false;
        if (!enqueue([id, title = std::move(title), spec](Windows &windows) {
                windows.open(id, title, spec);
            })) return false;
        routes.emplace(id, Route{key, false});
        lastHandle = id;
        return true;
    }

    bool close(uint64_t id) {
        std::lock_guard lock(mutex);
        if (!id || !routes.count(id)) return false;
        if (!enqueue([id](Windows &windows) { windows.close(id); })) return false;
        routes.erase(id);
        return true;
    }

    bool post(uint64_t id, std::function<void(Window &)> fn, bool frame = false) {
        std::lock_guard lock(mutex);
        auto it = routes.find(id);
        if (it == routes.end() || (frame && it->second.inFlight)) return false;
        if (!enqueue([id, fn = std::move(fn)](Windows &windows) {
                fn(windows.at(id));
            })) return false;
        if (frame) it->second.inFlight = true;
        return true;
    }

    bool postByKey(uint64_t key, std::function<void(Window &)> fn) {
        std::lock_guard lock(mutex);
        for (const auto &entry : routes) {
            if (entry.second.key != key) continue;
            return enqueue([id = entry.first, fn = std::move(fn)](Windows &windows) {
                fn(windows.at(id));
            });
        }
        return false;
    }

    void finish() {
        void *ready;
        {
            std::lock_guard lock(mutex);
            if (finished) return;
            finished = true;
            stopped = true;
            ready = std::exchange(waiter, nullptr);
            if (target) {
                QMetaObject::invokeMethod(target, [] { QCoreApplication::exit(0); },
                                          Qt::QueuedConnection);
            }
        }
        wake(ready);
    }

private:
    // Call with the mutex held. Detach uses the same lock before Qt
    // destroys unprocessed invocations and wakes any waiting measurements.
    bool enqueue(std::function<void(Windows &)> fn) {
        if (!target || stopped || finished) return false;
        return QMetaObject::invokeMethod(target, [this, windows = target, fn = std::move(fn)] {
            try {
                fn(*windows);
            } catch (...) {
                fail("Could not execute a Qt window command");
            }
        }, Qt::QueuedConnection);
    }

    std::mutex mutex;
    std::deque<Message> events;
    size_t queuedBytes = 0;
    void *waiter = nullptr;
    Windows *target = nullptr;
    bool stopped = false;
    bool finished = false;
    uint64_t lastHandle = 0;
    struct Route { uint64_t key; bool inFlight; };
    std::map<uint64_t, Route> routes;
};

// Try the right side of the main window first. On a crowded screen, keep
// the new frame on screen and cover as little of the existing UI as possible.
void Windows::placeAdditional(Window &window) {
    auto *screen = at(0).screen();
    if (!screen || QGuiApplication::platformName().startsWith("wayland")) return;
    std::vector<QRect> occupied;
    for (const auto &[id, other] : windows) {
        if (other->screen() == screen && other->isVisible() && other->windowState() != Qt::WindowMinimized)
            occupied.push_back(other->frameGeometry());
    }
    if (occupied.empty()) return;

    window.setScreen(screen);
    window.create(); // Include native title bars and borders before the first show.
    const QSize size = window.frameGeometry().size();
    const QRect area = screen->availableGeometry();
    const int lastX = area.left() + qMax(0, area.width() - size.width());
    const int lastY = area.top() + qMax(0, area.height() - size.height());
    constexpr int gap = 16;
    QPoint best;
    qint64 least = std::numeric_limits<qint64>::max();
    for (const auto &anchor : occupied) {
        const QPoint positions[] = {
            {anchor.right() + 1 + gap, anchor.top()},
            {anchor.left() - gap - size.width(), anchor.top()},
            {anchor.left(), anchor.bottom() + 1 + gap},
            {anchor.left(), anchor.top() - gap - size.height()},
        };
        for (auto pos : positions) {
            pos.setX(qBound(area.left(), pos.x(), lastX));
            pos.setY(qBound(area.top(), pos.y(), lastY));
            qint64 overlap = 0;
            for (const auto &frame : occupied) {
                const auto shared = frame.intersected(QRect(pos, size));
                overlap += qint64(shared.width()) * shared.height();
            }
            if (overlap == 0) return window.setFramePosition(pos);
            if (overlap < least) {
                best = pos;
                least = overlap;
            }
        }
    }
    window.setFramePosition(best);
}

void Windows::open(uint64_t id, const QString &title, const WindowSpec &spec) {
    auto window = std::make_unique<Window>(id, [this](Input input, QByteArray text, Qt::ScrollPhase phase) {
        queue.push(input, std::move(text), phase);
    });
    window->setTitle(title);
    const QSize minimum(spec.min_width, spec.min_height);
    const QSize maximum(spec.max_width, spec.max_height);
    window->setMinimumSize(minimum);
    window->setMaximumSize(maximum);
    window->resize(QSize(spec.width, spec.height).expandedTo(minimum).boundedTo(maximum));
    if (id != 0) placeAdditional(*window);
    // Paused streams have no next frame. Start with their latest image.
    for (const auto &entry : streams) window->video(entry.first, entry.second);
    windows.emplace(id, std::move(window));
    at(id).start();
}

// Qt permits one application event loop. The optional media package can
// post work without linking the window package to Qt Multimedia.
std::mutex activeMutex;
Queue *activeQueue = nullptr;
thread_local Windows *activeWindows = nullptr;

struct Connection {
    Queue &queue;
    Connection(Queue &q, Windows &windows) : queue(q) {
        std::lock_guard lock(activeMutex);
        activeQueue = &q;
        activeWindows = &windows;
    }
    ~Connection() {
        std::lock_guard lock(activeMutex);
        activeWindows = nullptr;
        activeQueue = nullptr;
        queue.detach();
    }
};

bool entryThread() {
#ifdef Q_OS_MACOS
    return pthread_main_np();
#elif defined(Q_OS_LINUX)
    return getpid() == syscall(SYS_gettid);
#else
    return true;
#endif
}

void serve(Queue &queue, const QString &title, const WindowSpec &spec) {
    if (queue.isStopped()) return;
    if (!entryThread() || QCoreApplication::instance()) {
        queue.fail("Qt requires a dedicated process entry thread");
        return;
    }
    if (!validSize(spec)) {
        queue.fail("Invalid initial window dimensions");
        return;
    }
#ifdef Q_OS_LINUX
    if (qEnvironmentVariableIsEmpty("QT_QPA_PLATFORM") && qEnvironmentVariableIsEmpty("DISPLAY")
        && qEnvironmentVariableIsEmpty("WAYLAND_DISPLAY")) {
        queue.fail("No display. Set QT_QPA_PLATFORM=offscreen for tests");
        return;
    }
#endif
    int argc = 1;
    char name[] = "some-lang";
    char *argv[] = {name, nullptr};
    QGuiApplication application(argc, argv);
    application.setQuitOnLastWindowClosed(false);
    Windows windows(queue);
    if (!queue.attach(windows)) return;
    Connection connection(queue, windows);
    windows.open(0, title, spec);
    // show() can deliver queued work before the event loop starts. A quit
    // already handled in that interval cannot interrupt a later exec().
    if (!queue.isStopped()) application.exec();
}

QByteArray copyBytes(const uint8_t *data, size_t count) {
    if (count > size_t(std::numeric_limits<qsizetype>::max())) throw std::length_error("text");
    return QByteArray(reinterpret_cast<const char *>(data), qsizetype(count));
}

} // namespace

bool postToWindow(std::function<void()> fn) {
    std::lock_guard lock(activeMutex);
    return activeQueue && activeQueue->post(0, [fn = std::move(fn)](Window &) { fn(); });
}

bool postToWindow(uint64_t key, std::function<void(QWindow &)> fn) {
    std::lock_guard lock(activeMutex);
    return activeQueue && activeQueue->postByKey(key, std::move(fn));
}

void dialogResponse(QWindow &parent, uint64_t request, int32_t code, QByteArray data) {
    auto *window = dynamic_cast<Window *>(&parent);
    if (!window) return;
    auto event = window->input(FileDialog);
    event.target = request;
    event.key = code;
    window->send(event, std::move(data));
}

QObject *windowContext() { return activeWindows ? &activeWindows->at(0) : nullptr; }

void refreshVideo(uint64_t id, VideoPaint paint) {
    if (activeWindows) activeWindows->video(id, paint);
}

void mediaUpdate(uint64_t id, int32_t code, double position, double duration,
                 const QByteArray &detail) {
    if (!activeWindows) return;
    auto &main = activeWindows->at(0);
    Input event = main.input(Media);
    event.target = id;
    event.key = code;
    event.x = position;
    event.y = duration;
    main.send(event, detail);
}

} // namespace view_qt

using namespace view_qt;

extern "C" bool some_qt_accept_file_drops(uint64_t key, bool enabled) {
    try {
        std::lock_guard lock(activeMutex);
        return activeQueue && activeQueue->postByKey(key, [enabled](Window &window) {
            window.acceptFileDrops(enabled);
        });
    } catch (...) {
        return false;
    }
}

extern "C" void *some_qt_new() {
    try {
        return new Queue;
    } catch (...) {
        return nullptr;
    }
}

extern "C" void some_qt_drop(void *handle) { delete static_cast<Queue *>(handle); }

extern "C" void some_qt_serve(void *handle, const uint8_t *title, size_t count,
                              const WindowSpec *spec) {
    auto &queue = *static_cast<Queue *>(handle);
    try {
        serve(queue, QString::fromUtf8(copyBytes(title, count)), *spec);
    } catch (...) {
        queue.fail("Could not start the Qt backend");
    }
}

extern "C" QtDelivery some_qt_poll(void *handle) {
    try {
        return static_cast<Queue *>(handle)->poll();
    } catch (...) {
        QtDelivery failure{};
        failure.input.kind = Error;
        return failure;
    }
}

extern "C" void some_qt_take_text(void *text, uint8_t *out, size_t count) {
    std::unique_ptr<QByteArray> bytes(static_cast<QByteArray *>(text));
    if (bytes && count == size_t(bytes->size())) std::memcpy(out, bytes->constData(), count);
}

extern "C" void some_qt_arm(void *handle, void *ready) { static_cast<Queue *>(handle)->arm(ready); }

extern "C" bool some_qt_open(void *handle, uint64_t id, uint64_t key, const uint8_t *title, size_t count,
                              const WindowSpec *spec) {
    try {
        return static_cast<Queue *>(handle)->open(id, key, QString::fromUtf8(copyBytes(title, count)), *spec);
    } catch (...) {
        return false;
    }
}

extern "C" bool some_qt_close(void *handle, uint64_t id) {
    try {
        return static_cast<Queue *>(handle)->close(id);
    } catch (...) {
        return false;
    }
}

extern "C" bool some_qt_set_mode(void *handle, uint64_t id, int32_t mode) {
    try {
        Qt::WindowState state;
        switch (mode) {
        case 1: state = Qt::WindowNoState; break;
        case 2: state = Qt::WindowMinimized; break;
        case 3: state = Qt::WindowMaximized; break;
        case 4: state = Qt::WindowFullScreen; break;
        default: return false;
        }
        return static_cast<Queue *>(handle)->post(id, [state](Window &window) {
            window.setWindowState(state);
        });
    } catch (...) {
        return false;
    }
}

extern "C" bool some_qt_title(void *handle, uint64_t id, const uint8_t *title, size_t count) {
    try {
        return static_cast<Queue *>(handle)->post(id,
            [value = QString::fromUtf8(copyBytes(title, count))](Window &window) {
                window.setTitle(value);
            });
    } catch (...) {
        return false;
    }
}

extern "C" bool some_qt_submit(void *handle, uint64_t id, uint64_t number, const Draw *commands, size_t count,
                               const uint8_t *text, size_t bytes, const Semantic *nodes,
                               size_t nodeCount, const Effect *effects, size_t effectCount,
                               const double *samples, size_t sampleCount) {
    try {
        auto snapshot = std::make_shared<Snapshot>();
        snapshot->number = number;
        if (count) snapshot->scene.commands.assign(commands, commands + count);
        snapshot->scene.bytes = copyBytes(text, bytes);
        if (nodeCount) snapshot->nodes.assign(nodes, nodes + nodeCount);
        if (effectCount) snapshot->scene.effects.assign(effects, effects + effectCount);
        if (sampleCount) snapshot->scene.samples.assign(samples, samples + sampleCount);
        if (!snapshot->prepare()) return false;
        return static_cast<Queue *>(handle)->post(id,
            [snapshot = std::move(snapshot)](Window &window) { window.accept(snapshot); }, true);
    } catch (...) {
        return false;
    }
}

extern "C" bool some_qt_measure(void *handle, uint64_t id, const TextRequest *data, size_t count,
                                const uint8_t *text, size_t bytes, Metrics *out, size_t outCount) {
    if (count != outCount || entryThread()) return false;
    if (count == 0) return true;
    try {
        // A discarded Qt event destroys the packaged task and wakes get()
        // with a broken promise. The GUI never waits for a worker callback.
        using Batch = std::packaged_task<bool(Window &)>;
        auto task = std::make_shared<Batch>([data, count, text = copyBytes(text, bytes), out]
                                            (Window &window) {
            return window.measure(data, count, text, out);
        });
        auto result = task->get_future();
        if (!static_cast<Queue *>(handle)->post(id,
                [task = std::move(task)](Window &window) { (*task)(window); })) return false;
        return result.get();
    } catch (...) {
        return false;
    }
}

extern "C" void some_qt_finish(void *handle) { static_cast<Queue *>(handle)->finish(); }

extern "C" void some_qt_request(void *handle, uint64_t id, uint32_t delay) {
    auto &queue = *static_cast<Queue *>(handle);
    try {
        uint64_t deadline = delay ? nowMs() + delay : 0;
        queue.post(id, [deadline](Window &window) { window.request(deadline); });
    } catch (...) {
        queue.fail("Could not schedule Qt update");
    }
}
