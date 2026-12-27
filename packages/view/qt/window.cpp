#include "window.hpp"
#include "accessibility.hpp"
#include "local_path.hpp"
#include <QClipboard>
#include <QCursor>
#include <QDropEvent>
#include <QGuiApplication>
#include <QInputMethod>
#include <QKeySequence>
#include <QMimeData>
#include <QPalette>
#include <QScopedValueRollback>
#include <QStyleHints>
#include <QTextBoundaryFinder>
#include <algorithm>
#include <cmath>
#include <limits>
#include <optional>
#include <utility>

namespace view_qt {

namespace {

uint32_t modifiers(Qt::KeyboardModifiers mods) {
    return (mods.testFlag(Qt::ShiftModifier) ? 1 : 0) |
           (mods.testFlag(Qt::ControlModifier) ? 2 : 0) |
           (mods.testFlag(Qt::AltModifier) ? 4 : 0) |
           (mods.testFlag(Qt::MetaModifier) ? 8 : 0);
}

bool letterOrDigit(int key) {
    return (key >= Qt::Key_A && key <= Qt::Key_Z) || (key >= Qt::Key_0 && key <= Qt::Key_9);
}

int translateKey(const QKeyEvent &key, bool textField) {
    // Resolve native editing shortcuts before the underlying physical key.
    // The modifier mask distinguishes movement from selection extension.
    using K = QKeySequence;
    static constexpr std::pair<K::StandardKey, int> bindings[] = {
        {K::SelectAll, SelectAll}, {K::Copy, Copy}, {K::Cut, Cut}, {K::Paste, Paste},
        {K::Undo, Undo}, {K::Redo, Redo},
    };
    for (const auto &[sequence, code] : bindings)
        if (key.matches(sequence)) return code;
    // Cocoa assigns Home and End to document navigation. Outside a text
    // field, sliders and timelines need the physical keys on every desktop.
    if (textField) {
        static constexpr std::pair<K::StandardKey, int> navigation[] = {
            {K::MoveToStartOfLine, 9}, {K::SelectStartOfLine, 9},
            {K::MoveToEndOfLine, 10}, {K::SelectEndOfLine, 10},
            {K::MoveToPreviousPage, 19}, {K::SelectPreviousPage, 19},
            {K::MoveToNextPage, 20}, {K::SelectNextPage, 20},
            {K::MoveToStartOfDocument, 21}, {K::SelectStartOfDocument, 21},
            {K::MoveToEndOfDocument, 22}, {K::SelectEndOfDocument, 22},
            {K::MoveToPreviousWord, 23}, {K::SelectPreviousWord, 23},
            {K::MoveToNextWord, 24}, {K::SelectNextWord, 24},
            {K::DeleteStartOfWord, 25}, {K::DeleteEndOfWord, 26},
        };
        for (const auto &[sequence, code] : navigation)
            if (key.matches(sequence)) return code;
    }
    if (letterOrDigit(key.key())) return key.key();
    if (key.key() >= Qt::Key_F1 && key.key() <= Qt::Key_F24) return 1001 + key.key() - Qt::Key_F1;
    switch (key.key()) {
    case Qt::Key_Tab:
    case Qt::Key_Backtab: return 1;
    case Qt::Key_Return:
    case Qt::Key_Enter: return 2;
    case Qt::Key_Space: return 3;
    case Qt::Key_Escape: return 4;
    case Qt::Key_Left: return 5;
    case Qt::Key_Right: return 6;
    case Qt::Key_Up: return 7;
    case Qt::Key_Down: return 8;
    case Qt::Key_Home: return 9;
    case Qt::Key_End: return 10;
    case Qt::Key_Backspace: return 11;
    case Qt::Key_Delete: return 12;
    case Qt::Key_PageUp: return 19;
    case Qt::Key_PageDown: return 20;
    default: return 0;
    }
}

QString lineBreaks(QString text, const Semantic &field) {
    if (field.flags & Multiline) {
        text.replace(QStringLiteral("\r\n"), QStringLiteral("\n"));
        for (QChar c : {u'\r', u'\u0085', u'\u2028', u'\u2029'}) text.replace(c, u'\n');
    } else {
        for (QChar c : {u'\r', u'\n', u'\u0085', u'\u2028', u'\u2029'}) text.remove(c);
    }
    return text;
}

} // namespace

QRectF bounds(const Rect &r) { return {r.x, r.y, r.w, r.h}; }

Window::Window(uint64_t handle, Deliver sink)
    : handle(handle), deliver(std::move(sink)), backing(this), accessibility(std::make_unique<Accessibility>(*this)) {
    setSurfaceType(QSurface::RasterSurface);
    timer.setSingleShot(true);
    timer.setTimerType(Qt::PreciseTimer);
    connect(&timer, &QTimer::timeout, this, &Window::armTimer);
    connect(this, &QWindow::activeChanged, this, &Window::reportActivation);
    connect(this, &QWindow::windowStateChanged, this, &Window::reportMode);
    connect(this, &QWindow::screenChanged, this, [this] {
        if (started) send(this->input(Resize));
    });
}

Window::~Window() {
    disconnect(this, nullptr, this, nullptr);
    qGuiApp->removeEventFilter(this);
}

void Window::start() {
    qGuiApp->installEventFilter(this);
    show();
    // Some platform plugins dispatch events synchronously during show().
    // A close request must follow Ready even in this short interval.
#ifdef Q_OS_MACOS
    if (QGuiApplication::platformName() == "cocoa") {
        cocoa = std::make_unique<CocoaWindow>(*this, [this](EditCommand command) {
            const auto *field = committed->field();
            if (!field) return false;
            const bool selection = !(field->flags & Password) && field->anchor != field->cursor;
            const bool editable = field->flags & Editable;
            switch (command) {
            case Undo: return editable && (field->flags & CanUndo);
            case Redo: return editable && (field->flags & CanRedo);
            case SelectAll: return true;
            case Copy: return selection;
            case Cut: return editable && selection;
            case Paste: return editable;
            }
            return false;
        }, [this](EditCommand command) {
            auto event = input(KeyDown);
            event.key = command;
            handleCommand(event);
        });
    }
#endif
    started = true;
    deliver(input(Ready), {}, Qt::NoScrollPhase);
    reportMode();
    reportActivation();
    if (closeBeforeReady) closeRequest();
}

Input Window::input(EventKind kind) const {
    Input event{};
    event.window = handle;
    event.kind = kind;
    event.frame = committed->number;
    event.time_ms = nowMs();
    event.start = -1;
    event.width = width();
    event.height = height();
    event.scale = devicePixelRatio();
    const auto palette = QGuiApplication::palette();
    if (palette.color(QPalette::Window).lightnessF() < palette.color(QPalette::WindowText).lightnessF())
        event.mods |= 32;
#ifdef Q_OS_MACOS
    if ((kind == Ready || kind == Appearance) && cocoa && cocoa->reducedMotion())
        event.mods |= 64;
#endif
    return event;
}

void Window::send(Input event, QByteArray text, Qt::ScrollPhase phase) {
    if (started) deliver(event, std::move(text), phase);
}

void Window::reportActivation() {
    if (!started || active == isActive()) return;
    active = isActive();
    auto event = input(Activation);
    event.key = active ? 1 : 0;
    send(event);
}

void Window::reportMode() {
    if (!started) return;
    int32_t state = 1;
    switch (windowState()) {
    case Qt::WindowMinimized: state = 2; break;
    case Qt::WindowMaximized: state = 3; break;
    case Qt::WindowFullScreen: state = 4; break;
    default: break;
    }
    if (mode == state) return;
    mode = state;
    auto event = input(ModeChanged);
    event.key = mode;
    send(event);
}

void Window::closeRequest() {
    // The application can cancel a close or wait for a save operation.
    // Continue to deliver input and frames until the owner removes the window.
    if (!started) closeBeforeReady = true;
    else send(input(Close));
}

void Window::request(uint64_t deadline) {
    if (!deadline) {
        tickOnUpdate = true;
        if (isExposed()) requestUpdate();
    } else if (!deadlineMs || deadline < deadlineMs) {
        deadlineMs = deadline;
        armTimer();
    }
}

void Window::armTimer() {
    uint64_t now = nowMs();
    if (now >= deadlineMs) {
        timer.stop();
        deadlineMs = 0;
        send(input(Tick));
        return;
    }
    timer.start(int(std::min<uint64_t>(deadlineMs - now, std::numeric_limits<int>::max())));
}

bool Window::measure(const TextRequest *requests, size_t count, const QByteArray &bytes, Metrics *out) {
    return renderer.measure(requests, count, bytes, out);
}

void Window::accept(std::shared_ptr<Snapshot> scene) {
    if (!scene->resolve(*committed)) {
        send(input(Error), "Invalid text replacement or resulting selection");
        return;
    }
    pending = std::move(scene);
    // The first input after an idle interval can paint on delivery. Keep
    // subsequent frames on the display clock until a refresh has no work.
    if (!waitingForRefresh) paint();
}

void Window::video(uint64_t id, VideoPaint paint) {
    renderer.setVideoFrame(id, std::move(paint));
    for (const Draw &draw : committed->scene.commands) {
        if (draw.op == 10 && draw.resource == id) {
            repaint = true;
            if (isExposed()) requestUpdate();
            return;
        }
    }
}

void Window::paint() {
    if (!isExposed() || size().isEmpty()) return;
    repaint = false;
    if (!pending && committed->scene.commands.empty() && !committed->number) return;
    const auto frame = pending ? pending : committed;
    QImage image = renderer.render(frame->scene, size(), devicePixelRatio());
    if (image.isNull()) {
        send(input(Error), "Qt could not render the submitted scene");
        return;
    }
    QRegion region(QRect(QPoint(), size()));
    backing.resize(size());
    backing.beginPaint(region);
    {
        QPainter painter(backing.paintDevice());
        if (!painter.isActive()) {
            backing.endPaint();
            send(input(Error), "Qt could not paint the window backing store");
            return;
        }
        painter.setCompositionMode(QPainter::CompositionMode_Source);
        painter.drawImage(QPointF(), image);
    }
    backing.endPaint();
    backing.flush(region);
#ifdef VIEW_QT_TESTING
    setProperty("_some_test_frame", image);
#endif

    // flush is the observable submission boundary. Keep the image, hit
    // snapshot and accessibility queries on one side of the same FIFO marker.
    if (pending) {
        waitingForRefresh = true;
        requestUpdate();
        auto previous = std::exchange(committed, std::move(pending));
        send(input(Presented));
        updateCursor();
        accessibility->committed(*previous);
        const auto *oldEditor = previous->editor();
        const auto *newEditor = committed->editor();
#ifdef Q_OS_MACOS
        if (cocoa && (previous->field() || committed->field())) cocoa->updateMenu();
#endif
        // Qt has one input method for the application. A background
        // repaint must not move another window's candidate panel.
        if ((oldEditor || newEditor) && QGuiApplication::focusWindow() == this) {
            auto *ime = QGuiApplication::inputMethod();
            if (!oldEditor || !newEditor || oldEditor->id != newEditor->id) {
                if (oldEditor) resetInputMethod();
                Q_EMIT focusObjectChanged(focusObject());
            }
            ime->setInputItemRectangle(newEditor ? bounds(newEditor->rect) : QRectF());
            // Scroll and preedit frames can move the caret without editing
            // the document. Avoid asking the input method to reread it.
            const bool geometryOnly = oldEditor && newEditor && oldEditor->id == newEditor->id &&
                (newEditor->flags & TextReplacement) && !newEditor->replace_length &&
                oldEditor->value_length == newEditor->value_length &&
                oldEditor->anchor == newEditor->anchor && oldEditor->cursor == newEditor->cursor;
            ime->update(geometryOnly ? Qt::ImCursorRectangle | Qt::ImAnchorRectangle |
                Qt::ImInputItemClipRectangle | Qt::ImFont : Qt::ImQueryAll);
        }
    }
    for (auto &error : renderer.takeErrors()) {
        auto event = input(ResourceErrorEvent);
        event.target = error.resource;
        send(event, std::move(error.message));
    }
}

void Window::updateCursor() {
    Qt::CursorShape shape = Qt::ArrowCursor;
    if (pointer) {
        for (auto it = committed->nodes.rbegin(); it != committed->nodes.rend(); ++it) {
            if (!bounds(it->rect).contains(*pointer)) continue;
            if (it->role == TextField && !(it->flags & Disabled)) shape = Qt::IBeamCursor;
            break;
        }
    }
    if (cursor().shape() != shape) setCursor(shape);
}

void Window::handlePointer(EventKind kind, QMouseEvent *mouse) {
    if (kind == Down && mouse->button() == Qt::LeftButton && composing) {
        // Commit through the input method while the old field still has
        // focus. Only the platform can decide what the preedit commits.
        if (QGuiApplication::focusWindow() == this) QGuiApplication::inputMethod()->commit();
        if (composing) cancelComposition();
    }
    pointer = mouse->position();
    updateCursor();
    Input e = input(kind);
    e.x = pointer->x();
    e.y = pointer->y();
    e.mods |= modifiers(mouse->modifiers());
    if (kind != Move && mouse->button() != Qt::LeftButton) {
        if (mouse->button() != Qt::RightButton && mouse->button() != Qt::MiddleButton) return;
        e.kind = kind == Down ? AuxiliaryDown : AuxiliaryUp;
        e.key = mouse->button() == Qt::RightButton ? 1 : 2;
        tripleClickDeadline = 0;
    } else if (kind == Down) {
        const auto *hints = QGuiApplication::styleHints();
        if (mouse->type() == QEvent::MouseButtonDblClick) {
            e.key = 2;
            tripleClickDeadline = e.time_ms + hints->mouseDoubleClickInterval();
            doubleClickPoint = *pointer;
        } else {
            const auto distance = (*pointer - doubleClickPoint).manhattanLength();
            e.key = (e.time_ms <= tripleClickDeadline && distance <= hints->mouseDoubleClickDistance()) ? 3 : 1;
            tripleClickDeadline = 0;
        }
    }
    send(e);
}

void Window::handleDrop(QDropEvent *drop) {
    drop->ignore();
    if (!fileDrops || !(drop->possibleActions() & Qt::CopyAction) ||
        !drop->mimeData() || !drop->mimeData()->hasUrls()) return;
    // Read the payload only on drop. The source can supply it lazily.
    // Reject a mixed list before queuing any path.
    if (drop->type() == QEvent::Drop) {
        const auto urls = drop->mimeData()->urls();
        if (urls.isEmpty()) return;
        QList<QByteArray> paths;
        for (const auto &url : urls) {
            auto path = localPath(url);
            if (path.isEmpty()) return;
            paths.append(std::move(path));
        }
        auto event = input(FileDrop);
        event.x = drop->position().x();
        event.y = drop->position().y();
        event.mods |= modifiers(drop->modifiers());
        event.length = size_t(paths.size());
        for (qsizetype i = 0; i < paths.size(); ++i) {
            event.start = i;
            send(event, std::move(paths[i]));
        }
    }
    drop->setDropAction(Qt::CopyAction);
    drop->accept();
}

void Window::handleCommand(Input event) {
    const Semantic *field = committed->field();
    if (event.kind != KeyDown || !field || event.key < Copy || event.key > Paste) {
        send(event);
        return;
    }
    if (event.key != Copy && !(field->flags & Editable)) return;
    if (event.key != Paste && (field->flags & Password)) return;
    QClipboard *clipboard = QGuiApplication::clipboard();
    event.kind = Commit;
    event.target = field->id;
    if (event.key == Paste) {
        // An empty commit deletes the selection. Ignore a clipboard
        // without any text the field can insert.
        const auto text = lineBreaks(clipboard->text(), *field);
        if (!text.isEmpty()) send(event, text.toUtf8());
    } else if (field->cursor != field->anchor) {
        const size_t start = std::min(field->cursor, field->anchor);
        const size_t length = std::max(field->cursor, field->anchor) - start;
        clipboard->setText(committed->substring(*field, start, length));
        if (event.key == Cut) {
            event.start = int64_t(start);
            event.length = length;
            send(event);
        }
    }
}

void Window::handleKey(EventKind kind, QKeyEvent *key) {
    Input event = input(kind);
    event.key = translateKey(*key, committed->field() != nullptr);
    event.mods |= modifiers(key->modifiers());
    if (key->isAutoRepeat()) event.mods |= 16;
    if (key->key() == Qt::Key_Backtab) event.mods |= 1;
    if (event.key) handleCommand(event);
    const auto mods = key->modifiers();
    const bool shortcut = mods.testFlag(Qt::MetaModifier) ||
        (mods.testFlag(Qt::ControlModifier) && !mods.testFlag(Qt::AltModifier));
    const bool textKey = event.key == 0 || event.key == 3 || letterOrDigit(event.key);
    if (kind == KeyDown && textKey && !shortcut &&
        !key->text().isEmpty() && key->text().front().unicode() >= 32) {
        // The UI can have processed a focus change before the next flush.
        // Ordinary keystrokes follow that FIFO focus. IME replacement ranges
        // and clipboard edits still name the snapshot they were based on.
        event.kind = Commit;
        event.key = 0;
        send(event, key->text().toUtf8());
    }
}

static void setRange(Input &event, const QString &value, qsizetype start, qsizetype end) {
    const auto span = utf16Range(value, start, end);
    event.start = int64_t(utf8Offset(value, span.start));
    event.length = utf8Offset(value, span.end) - size_t(event.start);
}

// An IME selection addresses the displayed text after the commit. Convert
// its UTF-16 positions to offsets in the next UTF-8 string of U+2022 marks.
static void setMaskedRange(Input &event, const QString &value, Utf16Range selection) {
    const auto span = utf16Range(value, selection.start, selection.end);
    QTextBoundaryFinder clusters(QTextBoundaryFinder::Grapheme, value);
    event.start = 0;
    event.length = 0;
    for (qsizetype i = 0; i >= 0 && i < span.end; i = clusters.toNextBoundary()) {
        if (i < span.start) event.start += 3;
        else event.length += 3;
    }
}

void Window::replace(const Semantic &node, int start, int end, const QString &text) {
    if (node.role != TextField || (node.flags & (Disabled | Editable)) != Editable) return;
    auto event = input(Commit);
    event.target = node.id;
    setRange(event, committed->value(node), start, end);
    send(event, lineBreaks(text, node).toUtf8());
}

void Window::select(const Semantic &node, int start, int end) {
    auto event = input(Select);
    event.target = node.id;
    setRange(event, committed->value(node), start, end);
    send(event);
}

void Window::reveal(const Semantic &node, int start, int end) {
    auto event = input(Invoke);
    event.target = node.id;
    event.key = 5;
    setRange(event, committed->value(node), start, end);
    send(event);
}

void Window::cancelComposition() {
    if (const auto *field = committed->editor()) {
        auto clear = input(Preedit);
        clear.target = field->id;
        send(clear);
    }
    resetInputMethod();
}

void Window::resetInputMethod() {
    // Reset can synchronously send a final preedit for the previous field.
    composing = false;
    if (QGuiApplication::focusWindow() != this) return;
    QScopedValueRollback<bool> guard(resettingInput, true);
    QGuiApplication::inputMethod()->reset();
}

struct Replacement {
    Utf16Range removed; // In the committed value.
    qsizetype stop;     // End of the replacement in the new value.
    qsizetype caret;    // Cursor requested by the input method.
};

static Replacement compose(QString &text, Utf16Range selection, const QInputMethodEvent &ime,
                           const QString &inserted) {
    // Qt counts the relative edit after removing the selection.
    const auto original = text.size();
    text.remove(selection.start, selection.length());
    const auto from = selection.start + ime.replacementStart();
    const auto edit = utf16Range(text, from, from + std::max(0, ime.replacementLength()));
    text.replace(edit.start, edit.length(), inserted);

    // The editor accepts one atomic replacement. Include unchanged text
    // between disjoint removals, keeping the untouched suffix outside it.
    auto removed = edit;
    if (selection.length()) {
        removed.start = std::min(selection.start, edit.start);
        removed.end = std::max(selection.start, edit.end) + selection.length();
    }
    return {removed, text.size() - (original - removed.end), edit.start + inserted.size()};
}

void Window::inputMethod(QInputMethodEvent *ime) {
    const auto *field = committed->editor();
    auto *focus = QGuiApplication::focusWindow();
    if (!field || resettingInput || (focus && focus != this)) {
        ime->ignore();
        return;
    }
    int64_t compositionCursor = -1;
    std::optional<Utf16Range> selection;
    for (const auto &attribute : ime->attributes()) {
        if (attribute.type == QInputMethodEvent::Selection)
            selection = Utf16Range{attribute.start, qsizetype(attribute.start) + attribute.length};
        if (attribute.type == QInputMethodEvent::Cursor) {
            const auto &text = ime->preeditString();
            const auto prefix = text.left(utf16Range(text, attribute.start, attribute.start).start);
            compositionCursor = lineBreaks(prefix, *field).toUtf8().size();
        }
    }

    auto edit = input(Commit);
    edit.target = field->id;
    const bool explicitRange = ime->replacementStart() || ime->replacementLength();
    const auto &original = ime->commitString();
    const auto inserted = lineBreaks(original, *field);
    if (!explicitRange && !selection) {
        if (!inserted.isEmpty()) send(edit, inserted.toUtf8());
    } else {
        QString before = committed->value(*field);
        QString after = before;
        if (explicitRange || !inserted.isEmpty()) {
            const qsizetype left = committed->utf16Offset(*field, std::min(field->anchor, field->cursor));
            const qsizetype right = committed->utf16Offset(*field, std::max(field->anchor, field->cursor));
            Utf16Range selected{left, right};
            if ((field->flags & Password) && explicitRange && left != right) {
                // The backend only has masks. Ask the editor to remove the
                // selection first so a disjoint edit preserves the real gap.
                before.remove(left, right - left);
                after = before;
                selected.end = left;
                edit.key = 1;
            }
            const auto change = compose(after, selected, *ime, inserted);
            const auto start = change.removed.start;
            if (explicitRange) setRange(edit, before, start, change.removed.end);
            send(edit, after.sliced(start, change.stop - start).toUtf8());
            if (selection && original.size() != inserted.size()) {
                // Selection counts the original UTF-16 commit. Shortening
                // CRLF to LF shifts positions inside and after that commit.
                const auto at = change.caret - inserted.size();
                const auto map = [&](qsizetype position) {
                    const auto prefix = std::clamp(position - at, qsizetype(0), original.size());
                    return position - prefix + lineBreaks(original.left(prefix), *field).size();
                };
                selection = Utf16Range{map(selection->start), map(selection->end)};
            }
            if (!selection && change.stop != change.caret)
                selection = Utf16Range{change.caret, change.caret};
        }
        // A Selection attribute addresses the document after the commit.
        if (selection) {
            auto selected = input(Select);
            selected.target = field->id;
            // An input method may finish after Tab moved the UI focus.
            // Only an accessibility selection can request focus.
            selected.key = 1;
            if (field->flags & Password) setMaskedRange(selected, after, *selection);
            else setRange(selected, after, selection->start, selection->end);
            send(selected);
        }
    }
    const auto preview = lineBreaks(ime->preeditString(), *field);
    composing = !preview.isEmpty();
    auto preedit = input(Preedit);
    preedit.target = field->id;
    preedit.start = compositionCursor;
    send(preedit, preview.toUtf8());
    ime->accept();
}

QRect Window::screenRect(QRectF local) const {
    local.moveTopLeft(mapToGlobal(local.topLeft()));
    return local.toAlignedRect();
}

static QPointF textOrigin(const Draw &run, double height) {
    const double dy = (run.flags & 8) ? (run.rect.h - height) / 2 : 0;
    return {run.rect.x, run.rect.y + dy};
}

QRect Window::characterRect(const Semantic &node, size_t offset) {
    if (!node.value_length) return screenRect(bounds(node.caret));
    const auto *run = committed->textRun(node, offset);
    if (!run) return {};
    const auto request = committed->paragraph(node, *run, offset);
    QRectF glyph;
    if (!renderer.character(request, committed->pool(node), glyph)) return {};
    glyph.translate(textOrigin(*run, glyph.height()));
    if (node.flags & Multiline) glyph = glyph.intersected(bounds(node.rect));
    return glyph.isEmpty() ? QRect() : screenRect(glyph);
}

int Window::characterAt(const Semantic &node, QPoint screen) {
    const auto local = mapFromGlobal(QPointF(screen));
    for (const auto &run : committed->scene.commands) {
        if (run.op != 3 || run.resource != node.id || run.text_start > node.value_length ||
            !screenRect(bounds(run.rect)).contains(screen)) continue;
        auto request = committed->paragraph(node, run, run.text_start);
        request.x = local.x() - run.rect.x;
        request.y = local.y() - run.rect.y;
        size_t hit = 0;
        QRectF glyph;
        if (!renderer.character(request, committed->pool(node), glyph, &hit)) return -1;
        if (hit < request.length &&
            screenRect(glyph.translated(textOrigin(run, glyph.height()))).contains(screen))
            return committed->utf16Offset(node, run.text_start + hit);
    }
    return -1;
}

QRectF Window::anchorRect(const Semantic &node) {
    auto rect = bounds(node.caret);
    if (node.cursor == node.anchor) return rect;
    const auto *run = committed->textRun(node, node.anchor);
    if (!run) return {};
    const auto request = committed->paragraph(node, *run, node.anchor);
    Metrics at{};
    if (measure(&request, 1, committed->pool(node), &at)) {
        rect.moveLeft(run->rect.x + at.caret_x);
        if (node.flags & Multiline) {
            rect.moveTop(run->rect.y + at.caret_y);
            rect.setHeight(at.caret_h);
        }
    }
    return rect;
}

void Window::queryInput(QInputMethodQueryEvent *query) {
    const auto *field = committed->editor();
    query->setValue(Qt::ImEnabled, field != nullptr);
    query->setValue(Qt::ImReadOnly, field == nullptr);
    if (field) {
        const auto wants = query->queries();
        query->setValue(Qt::ImCursorRectangle, bounds(field->caret));
        if (wants.testFlag(Qt::ImAnchorRectangle))
            query->setValue(Qt::ImAnchorRectangle, anchorRect(*field));
        query->setValue(Qt::ImInputItemClipRectangle, bounds(field->rect));
        Qt::InputMethodHints hints = field->flags & Multiline ? Qt::ImhMultiLine : Qt::ImhNone;
        if (field->flags & Password)
            hints |= Qt::ImhHiddenText | Qt::ImhSensitiveData | Qt::ImhNoPredictiveText | Qt::ImhNoAutoUppercase;
        query->setValue(Qt::ImHints, int(hints));
        if (wants.testFlag(Qt::ImFont)) {
            const auto *run = committed->textRun(*field, field->cursor);
            query->setValue(Qt::ImFont, run ? textFont(run->size, run->flags) : QGuiApplication::font());
        }
        // A caret-only query must not decode the full document.
        if (wants & (Qt::ImCursorPosition | Qt::ImAbsolutePosition)) {
            const int cursor = committed->utf16Offset(*field, field->cursor);
            query->setValue(Qt::ImCursorPosition, cursor);
            query->setValue(Qt::ImAbsolutePosition, cursor);
        }
        if (wants.testFlag(Qt::ImAnchorPosition))
            query->setValue(Qt::ImAnchorPosition, committed->utf16Offset(*field, field->anchor));
        if (wants.testFlag(Qt::ImSurroundingText))
            query->setValue(Qt::ImSurroundingText, committed->value(*field));
        if (wants.testFlag(Qt::ImCurrentSelection)) {
            const auto start = std::min(field->anchor, field->cursor);
            const auto end = std::max(field->anchor, field->cursor);
            query->setValue(Qt::ImCurrentSelection, committed->substring(*field, start, end - start));
        }
        if (wants.testFlag(Qt::ImTextBeforeCursor))
            query->setValue(Qt::ImTextBeforeCursor, committed->substring(*field, 0, field->cursor));
        if (wants.testFlag(Qt::ImTextAfterCursor))
            query->setValue(Qt::ImTextAfterCursor,
                            committed->substring(*field, field->cursor, field->value_length - field->cursor));
    }
    query->accept();
}

QObject *Window::focusObject() const { return const_cast<Window *>(this); }
QAccessibleInterface *Window::accessibleRoot() const { return accessibility->root(); }

bool Window::eventFilter(QObject *watched, QEvent *event) {
    if (watched != qGuiApp) return false;
    switch (event->type()) {
    case QEvent::Quit:
        if (handle != 0) return false;
        closeRequest();
        return true;
    case QEvent::ApplicationFontChange:
        renderer.clearCache();
        Q_FALLTHROUGH();
    case QEvent::ApplicationPaletteChange:
        send(input(Appearance));
        break;
    default: break;
    }
    return false;
}

bool Window::event(QEvent *e) {
    try {
        if (e->type() == QEvent::Close) {
            e->ignore();
            closeRequest();
            return true;
        }
        if (!started) return QWindow::event(e);
        switch (e->type()) {
        case QEvent::Expose:
            if (isExposed()) {
                repaint = true;
                requestUpdate();
            }
            break;
        case QEvent::Resize:
#if QT_VERSION >= QT_VERSION_CHECK(6, 6, 0)
        case QEvent::DevicePixelRatioChange:
#endif
            send(input(Resize));
            break;
        case QEvent::StyleChange:
            send(input(Appearance));
            break;
        case QEvent::UpdateRequest:
            waitingForRefresh = false;
            if (pending || repaint) paint();
            if (isExposed() && std::exchange(tickOnUpdate, false)) send(input(Tick));
            return true;
        case QEvent::Enter:
            pointer = static_cast<QEnterEvent *>(e)->position();
            updateCursor();
            break;
        case QEvent::MouseMove:
            handlePointer(Move, static_cast<QMouseEvent *>(e));
            return true;
        case QEvent::MouseButtonDblClick:
        case QEvent::MouseButtonPress:
            handlePointer(Down, static_cast<QMouseEvent *>(e));
            return true;
        case QEvent::MouseButtonRelease:
            handlePointer(Up, static_cast<QMouseEvent *>(e));
            return true;
        case QEvent::DragEnter:
        case QEvent::DragMove:
        case QEvent::Drop:
            handleDrop(static_cast<QDropEvent *>(e));
            return true;
        case QEvent::Wheel: {
            auto *wheel = static_cast<QWheelEvent *>(e);
            auto event = input(Scroll);
            event.x = wheel->position().x();
            event.y = wheel->position().y();
            const QPointF delta = wheel->pixelDelta().isNull()
                ? QPointF(wheel->angleDelta()) / 3.0 : QPointF(wheel->pixelDelta());
            event.dx = -delta.x();
            event.dy = -delta.y();
            event.mods |= modifiers(wheel->modifiers());
            send(event, {}, wheel->phase());
            return true;
        }
        case QEvent::Leave:
            pointer.reset();
            tripleClickDeadline = 0;
            updateCursor();
            send(input(Leave));
            break;
        case QEvent::FocusIn: {
#ifdef Q_OS_MACOS
            if (cocoa) cocoa->updateMenu();
#endif
            const auto *field = committed->editor();
            auto *ime = QGuiApplication::inputMethod();
            ime->setInputItemRectangle(field ? bounds(field->rect) : QRectF());
            ime->update(Qt::ImQueryAll);
            break;
        }
        case QEvent::FocusOut:
            if (composing) cancelComposition();
            Q_FALLTHROUGH();
        case QEvent::UngrabMouse:
            send(input(Cancel));
            break;
        case QEvent::KeyPress:
        case QEvent::KeyRelease:
            handleKey(e->type() == QEvent::KeyPress ? KeyDown : KeyUp,
                      static_cast<QKeyEvent *>(e));
            return true;
        case QEvent::InputMethod:
            inputMethod(static_cast<QInputMethodEvent *>(e));
            return true;
        case QEvent::InputMethodQuery:
            queryInput(static_cast<QInputMethodQueryEvent *>(e));
            return true;
        default: break;
        }
        return QWindow::event(e);
    } catch (...) {
        send(input(Error), "Exception while processing a Qt event");
        return true;
    }
}

} // namespace view_qt
