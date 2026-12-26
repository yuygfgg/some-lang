#include "bridge.hpp"
#include "some_lang_ffi.h"

#include <QAudioOutput>
#include <QFileInfo>
#include <QMediaPlayer>
#include <QPointer>
#include <QTimer>
#include <QVideoFrame>
#include <QVideoSink>
#include <atomic>
#include <cmath>
#include <limits>
#include <map>
#include <memory>
#include <mutex>

namespace {

enum Status {
    Loading = 1, Ready = 2, Playing = 3, Paused = 4, Stopped = 5,
    Position = view_qt::MediaPosition, Ended = 7, Failed = 8, FirstFrame = 9,
};

// A decoder thread can produce frames faster than the GUI paints them.
// Queue one wakeup. Each producer replaces only the pending frame.
struct Mailbox {
    std::mutex mutex;
    QVideoFrame pending;
    bool queued = false;
    bool retired = false;
};

class Playback final : public QObject {
    const uint64_t id;
    QAudioOutput audio;
    QVideoSink sink;
    QMediaPlayer player;
    QTimer progress;
    std::shared_ptr<Mailbox> mailbox = std::make_shared<Mailbox>();
    bool ready = false;
    bool first = true;
    bool failed = false;

    void notify(Status code, const QByteArray &detail = {}) {
        view_qt::mediaUpdate(id, code, player.position(), player.duration(), detail);
    }

    void fail(const QString &message) {
        if (failed)
            return;
        failed = true;
        progress.stop();
        view_qt::refreshVideo(id, {});
        notify(Failed, message.toUtf8());
    }

    void status(QMediaPlayer::MediaStatus status) {
        if (failed)
            return;
        switch (status) {
        case QMediaPlayer::LoadedMedia:
        case QMediaPlayer::BufferedMedia:
            if (!ready) {
                ready = true;
                notify(Ready);
            }
            break;
        case QMediaPlayer::EndOfMedia:
            progress.stop();
            notify(Ended);
            break;
        case QMediaPlayer::InvalidMedia:
            fail(player.errorString().isEmpty() ? QStringLiteral("Cannot open source")
                                                : player.errorString());
            break;
        default:
            break;
        }
    }

    void present() {
        QVideoFrame frame;
        {
            std::lock_guard lock(mailbox->mutex);
            mailbox->queued = false;
            frame.swap(mailbox->pending);
        }
        if (failed)
            return;
        if (!frame.isValid()) {
            view_qt::refreshVideo(id, {});
            return;
        }
        // The renderer owns this reference until a new frame replaces it.
        // All surfaces in one scene read the same frame on the GUI thread.
        view_qt::refreshVideo(id, [frame = std::move(frame)](
            QPainter &p, const QRectF &rect, Qt::AspectRatioMode fit) mutable {
            QVideoFrame::PaintOptions options;
            options.aspectRatioMode = fit;
            options.paintFlags = QVideoFrame::PaintOptions::DontDrawSubtitles;
            frame.paint(&p, rect, options);
        });
        if (first) {
            first = false;
            notify(FirstFrame);
        }
    }

public:
    Playback(uint64_t stream, const QString &path, double gain, bool muted) : id(stream) {
        notify(Loading);
        if (!QFileInfo(path).isFile()) {
            fail(QStringLiteral("Media source is not a local file"));
            return;
        }
        if (!player.isAvailable()) {
            fail(QStringLiteral("Qt Multimedia has no playback backend"));
            return;
        }
        audio.setMuted(muted);
        audio.setVolume(float(gain));
        player.setAudioOutput(&audio);
        player.setVideoSink(&sink);
        progress.setSingleShot(true);
        progress.setInterval(100);
        connect(&progress, &QTimer::timeout, this, [this] { notify(Position); });
        connect(&player, &QMediaPlayer::positionChanged, this, [this] {
            if (!failed && !progress.isActive() && player.mediaStatus() != QMediaPlayer::EndOfMedia)
                progress.start();
        });
        connect(&player, &QMediaPlayer::playbackStateChanged, this, [this](auto state) {
            if (failed)
                return;
            switch (state) {
            case QMediaPlayer::PlayingState: notify(Playing); break;
            case QMediaPlayer::PausedState: notify(Paused); break;
            case QMediaPlayer::StoppedState: notify(Stopped); break;
            }
        });
        connect(&player, &QMediaPlayer::mediaStatusChanged, this, &Playback::status);
        connect(&player, &QMediaPlayer::errorOccurred, this, [this](auto, const QString &text) {
            fail(text);
        });
        connect(&sink, &QVideoSink::videoFrameChanged, this,
                [this, box = mailbox](const QVideoFrame &frame) {
                    std::lock_guard lock(box->mutex);
                    if (box->retired)
                        return;
                    box->pending = frame;
                    if (!box->queued)
                        box->queued = QMetaObject::invokeMethod(
                            this, [this] { present(); }, Qt::QueuedConnection);
                }, Qt::DirectConnection);
        player.setSource(QUrl::fromLocalFile(QFileInfo(path).absoluteFilePath()));
    }

    ~Playback() override {
        // No decoder can queue a call on this object after the lock is released.
        {
            std::lock_guard lock(mailbox->mutex);
            mailbox->retired = true;
        }
        player.disconnect(this);
        sink.disconnect(this);
        player.stop();
        player.setVideoSink(nullptr);
        player.setAudioOutput(nullptr);
    }

    void play() { if (!failed) player.play(); }
    void pause() { if (!failed) player.pause(); }
    void stop() { if (!failed) player.stop(); }
    void seek(int64_t position) { if (!failed) player.setPosition(position); }
    void volume(double gain) { audio.setVolume(float(gain)); }
    void mute(bool muted) { audio.setMuted(muted); }
};

// The window owns all players. Closing the event loop also releases sessions
// whose final queued close operation has not yet run.
class Players final : public QObject {
public:
    using QObject::QObject;
    std::map<uint64_t, std::unique_ptr<Playback>> active;

    void close(uint64_t id) {
        if (active.erase(id))
            view_qt::refreshVideo(id, {});
    }
};

Players &players() {
    static thread_local QPointer<Players> registry;
    if (!registry)
        registry = new Players(view_qt::windowContext());
    return *registry;
}

template<class Operation>
bool submit(uint64_t id, Operation operation) noexcept {
    if (id == 0)
        return false;
    try {
        return view_qt::postToWindow([id, op = std::move(operation)] {
            try {
                op(players(), id);
            } catch (...) {
                view_qt::mediaUpdate(id, Failed, 0, 0, "Media command failed");
            }
        });
    } catch (...) {
        return false;
    }
}

template<class Method, class... Args>
bool control(uint64_t id, Method method, Args... args) {
    return submit(id, [=](Players &pool, uint64_t stream) {
        const auto it = pool.active.find(stream);
        if (it != pool.active.end())
            ((*it->second).*method)(args...);
    });
}

} // namespace

uint64_t some_media_open(uint64_t previous, const uint8_t *path, size_t length, double gain,
                         bool muted) {
    if (!path || !length || length > size_t(std::numeric_limits<qsizetype>::max())
        || !(gain >= 0 && gain <= 1))
        return 0;
    try {
        const QByteArrayView bytes(reinterpret_cast<const char *>(path), qsizetype(length));
        if (!bytes.isValidUtf8() || bytes.contains('\0'))
            return 0;
        // The path is copied before the caller releases its borrowed slice.
        const auto file = QString::fromUtf8(bytes);
        static std::atomic<uint64_t> next{1};
        const auto id = next.fetch_add(1, std::memory_order_relaxed);
        if (!submit(id, [=](Players &pool, uint64_t stream) {
            pool.close(previous);
            pool.active.emplace(stream, std::make_unique<Playback>(stream, file, gain, muted));
        }))
            return 0;
        return id;
    } catch (...) {
        return 0;
    }
}

bool some_media_play(uint64_t id) { return control(id, &Playback::play); }
bool some_media_pause(uint64_t id) { return control(id, &Playback::pause); }
bool some_media_stop(uint64_t id) { return control(id, &Playback::stop); }
bool some_media_seek(uint64_t id, int64_t position) {
    return position >= 0 && control(id, &Playback::seek, position);
}
bool some_media_volume(uint64_t id, double gain) {
    return gain >= 0 && gain <= 1 && control(id, &Playback::volume, gain);
}
bool some_media_mute(uint64_t id, bool muted) { return control(id, &Playback::mute, muted); }
bool some_media_close(uint64_t id) {
    return submit(id, [](Players &pool, uint64_t stream) { pool.close(stream); });
}
