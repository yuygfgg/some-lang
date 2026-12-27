#pragma once

#include "renderer.hpp"
#include "cocoa.hpp"
#include <QBackingStore>
#include <QInputMethodEvent>
#include <QTimer>
#include <QWindow>
#include <functional>
#include <memory>
#include <optional>
#include <unordered_map>

namespace view_qt {

// Event numbers belong to the view_platform protocol. Only this package
// translates between platform input and these values.
enum EventKind : int32_t {
    Ready = 1, Resize, Move, Down, Up, Scroll, KeyDown, KeyUp, Commit, Preedit,
    Cancel, Tick, Close, Error, Appearance, Presented, Invoke, Leave, Media, Select, ResourceErrorEvent,
    FileDialog, AuxiliaryDown, AuxiliaryUp, FileDrop, ModeChanged, Activation
};
enum NodeRole : int32_t { Label = 1, Button, TextField, Group, Slider, CheckBox, RadioButton, Switch, ProgressBar };
enum NodeFlags : uint32_t {
    Focused = 1, Disabled = 2, Checked = 4, Editable = 8, Focusable = 16, Activatable = 32,
    Multiline = 64, TextReplacement = 128, CanUndo = 256, CanRedo = 512, Password = 1024
};

uint64_t nowMs();
QRectF bounds(const Rect &rect);
struct Utf16Range {
    qsizetype start, end;
    qsizetype length() const { return end - start; }
};
Utf16Range utf16Range(const QString &text, qsizetype start, qsizetype end);
size_t utf8Offset(const QString &text, qsizetype position);

struct Snapshot {
    uint64_t number = 0;
    Frame scene;
    std::vector<Semantic> nodes;
    bool prepare();
    bool resolve(const Snapshot &previous);
    int indexOf(uint64_t id) const;
    const Semantic *find(uint64_t id) const;
    const Draw *textRun(const Semantic &field, size_t offset) const;
    TextRequest paragraph(const Semantic &field, const Draw &run, size_t offset) const;
    const Semantic *focused() const;
    const Semantic *field() const;
    const Semantic *editor() const;
    QString label(const Semantic &node) const;
    QString value(const Semantic &node) const;
    const QByteArray &pool(const Semantic &node) const;
    QString substring(const Semantic &node, size_t offset, size_t length) const;
    int utf16Offset(const Semantic &node, size_t offset) const;

private:
    std::unordered_map<uint64_t, int> positions;
    struct Document {
        QByteArray bytes;
        mutable QString decoded;
    };
    std::unordered_map<uint64_t, std::shared_ptr<const Document>> documents;
    int focus = -1;
};

class Accessibility;
class Window final : public QWindow {
public:
    using Deliver = std::function<void(Input, QByteArray, Qt::ScrollPhase)>;
    Window(uint64_t handle, Deliver send);
    ~Window() override;

    void start();
    void accept(std::shared_ptr<Snapshot> scene);
    void request(uint64_t deadline);
    void acceptFileDrops(bool enabled) { fileDrops = enabled; }
    void video(uint64_t id, VideoPaint paint);
    bool measure(const TextRequest *requests, size_t count, const QByteArray &bytes, Metrics *out);

    Input input(EventKind kind) const;
    void send(Input event, QByteArray bytes = {}, Qt::ScrollPhase phase = Qt::NoScrollPhase);
    const Snapshot &current() const { return *committed; }
    void replace(const Semantic &node, int start, int end, const QString &text);
    void select(const Semantic &node, int start, int end);
    void reveal(const Semantic &node, int start, int end);
    QRect screenRect(QRectF local) const;
    QRect characterRect(const Semantic &node, size_t offset);
    int characterAt(const Semantic &node, QPoint screen);
    QObject *focusObject() const override;
    QAccessibleInterface *accessibleRoot() const override;

private:
    bool event(QEvent *event) override;
    bool eventFilter(QObject *watched, QEvent *event) override;
    void handlePointer(EventKind kind, QMouseEvent *event);
    void updateCursor();
    void handleDrop(QDropEvent *event);
    void handleKey(EventKind kind, QKeyEvent *event);
    void handleCommand(Input event);
    void inputMethod(QInputMethodEvent *event);
    void cancelComposition();
    void resetInputMethod();
    QRectF anchorRect(const Semantic &node);
    void queryInput(QInputMethodQueryEvent *event);
    void closeRequest();
    void reportActivation();
    void reportMode();
    void paint();
    void armTimer();

    const uint64_t handle;
    Deliver deliver;
    QBackingStore backing;
    Renderer renderer;
    std::shared_ptr<Snapshot> committed = std::make_shared<Snapshot>();
    std::shared_ptr<Snapshot> pending;
    std::unique_ptr<Accessibility> accessibility;
#ifdef Q_OS_MACOS
    std::unique_ptr<CocoaWindow> cocoa;
#endif
    QTimer timer;
    uint64_t deadlineMs = 0;
    uint64_t tripleClickDeadline = 0;
    QPointF doubleClickPoint;
    std::optional<QPointF> pointer;
    bool fileDrops = false;
    bool started = false;
    bool active = false;
    int32_t mode = 1;
    bool closeBeforeReady = false;
    bool resettingInput = false;
    bool composing = false;
    bool waitingForRefresh = false;
    bool tickOnUpdate = false;
    bool repaint = false;
};

} // namespace view_qt
