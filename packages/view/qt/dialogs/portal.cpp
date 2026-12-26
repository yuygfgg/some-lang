#include "panel.hpp"
#include "local_path.hpp"
#include <QDBusConnection>
#include <QDBusMessage>
#include <QDBusPendingCallWatcher>
#include <QDBusPendingReply>
#include <QDBusServiceWatcher>
#include <QFileInfo>
#include <QGuiApplication>
#include <QUrl>
#include <QUuid>

namespace view_dialogs {
namespace {

const QString service = QStringLiteral("org.freedesktop.portal.Desktop");
const QString desktop = QStringLiteral("/org/freedesktop/portal/desktop");
const QString fileChooser = QStringLiteral("org.freedesktop.portal.FileChooser");
const QString request = QStringLiteral("org.freedesktop.portal.Request");

QString parentId(QWindow &window) {
    if (QGuiApplication::platformName() == "xcb")
        return QStringLiteral("x11:") + QString::number(qulonglong(window.winId()), 16);
    // A Wayland window ID is not an xdg_foreign handle. The portal
    // accepts an empty parent identifier when no handle is available.
    return {};
}

class Portal final : public Panel {
    Q_OBJECT

    const Kind kind;
    QDBusConnection bus = QDBusConnection::sessionBus();
    QString handle;

    bool subscribe(const QString &path) {
        if (!handle.isEmpty())
            bus.disconnect(service, handle, request, "Response", this, SLOT(response(uint,QVariantMap)));
        handle = path;
        return bus.connect(service, handle, request, "Response", this, SLOT(response(uint,QVariantMap)));
    }

    void accepted(QDBusPendingCallWatcher *call) {
        if (!pending()) return;
        QDBusPendingReply<QDBusObjectPath> reply = *call;
        if (reply.isError()) {
            finish(Result::Failed, reply.error().message().toUtf8());
            return;
        }
        const auto path = reply.value().path();
        if (path != handle && !subscribe(path))
            finish(Result::Failed, "Could not receive the file dialog response");
    }

private Q_SLOTS:
    void response(uint code, const QVariantMap &values) {
        if (code == 1) {
            finish(Result::Cancelled);
            return;
        }
        if (code != 0) {
            finish(Result::Failed, "The desktop portal closed the file dialog");
            return;
        }
        const auto uris = qdbus_cast<QStringList>(values.value("uris"));
        auto path = uris.size() == 1 ? view_qt::localPath(QUrl(uris.first(), QUrl::StrictMode)) : QByteArray();
        if (path.isEmpty()) {
            finish(Result::Failed, "The desktop portal did not return one local UTF-8 path");
        } else if (kind == Kind::Directory && !QFileInfo(QString::fromUtf8(path)).isDir()) {
            // Old portals can ignore the directory option.
            finish(Result::Failed, "The desktop portal did not return a directory");
        } else {
            finish(Result::Selected, std::move(path));
        }
    }

public:
    Portal(QWindow &window, Kind mode, Completion done)
        : Panel(window, std::move(done)), kind(mode) {}

    ~Portal() override {
        if (pending() && !handle.isEmpty()) {
            abandon();
            bus.send(QDBusMessage::createMethodCall(service, handle, request, "Close"));
        }
    }

    void open(const QString &parent, const QString &title, const QString &name) {
        if (!bus.isConnected()) {
            finish(Result::Failed, "No session bus for the desktop portal");
            return;
        }
        auto *monitor = new QDBusServiceWatcher(service, bus,
            QDBusServiceWatcher::WatchForUnregistration, this);
        connect(monitor, &QDBusServiceWatcher::serviceUnregistered, this, [this] {
            finish(Result::Failed, "The desktop portal stopped");
        });

        // Subscribe before calling OpenFile or SaveFile. A fast response
        // can arrive before the method reply that contains the handle.
        const auto token = "some_view_" + QUuid::createUuid().toString(QUuid::Id128);
        const auto sender = bus.baseService().sliced(1).replace('.', '_');
        if (!subscribe(desktop + "/request/" + sender + "/" + token)) {
            finish(Result::Failed, "Could not subscribe to the file dialog response");
            return;
        }
        QVariantMap options{{"handle_token", token}, {"modal", true}};
        if (kind == Kind::Directory) options.insert("directory", true);
        if (kind == Kind::Save && !name.isEmpty()) options.insert("current_name", name);
        auto message = QDBusMessage::createMethodCall(service, desktop, fileChooser,
            kind == Kind::Save ? "SaveFile" : "OpenFile");
        message << parent << title << options;
        auto *call = new QDBusPendingCallWatcher(bus.asyncCall(message), this);
        connect(call, &QDBusPendingCallWatcher::finished, this, &Portal::accepted);
    }
};

} // namespace

void present(QWindow &window, Kind kind, const QString &title, const QString &name, Completion done) {
    auto *panel = new Portal(window, kind, std::move(done));
    panel->open(parentId(window), title, name);
}

} // namespace view_dialogs

#include "portal.moc"
