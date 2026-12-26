#include "../panel.hpp"
#include <QDBusArgument>
#include <QDBusConnection>
#include <QDBusMessage>
#include <QDBusVirtualObject>
#include <QGuiApplication>
#include <QTemporaryDir>
#include <QTimer>
#include <QUrl>

using namespace view_dialogs;

namespace {
constexpr auto service = "org.freedesktop.portal.Desktop";
constexpr auto path = "/org/freedesktop/portal/desktop";

class Desktop final : public QDBusVirtualObject {
public:
    Kind mode = Kind::Open;
    QStringList uris;
    uint code = 0;
    std::function<void()> closeParent;
    bool closed = false;
    QString handle;

    QString introspect(const QString &) const override { return {}; }

    bool handleMessage(const QDBusMessage &call, const QDBusConnection &bus) override {
        if (call.member() == "Close" && call.path() == handle) {
            closed = true;
            bus.send(call.createReply());
            QCoreApplication::quit();
            return true;
        }
        if (call.path() != path || call.interface() != "org.freedesktop.portal.FileChooser" ||
            call.member() != (mode == Kind::Save ? "SaveFile" : "OpenFile") ||
            call.signature() != "ssa{sv}" || call.arguments()[1].toString() != "Select")
            qFatal("Incorrect FileChooser method");
        const auto options = qdbus_cast<QVariantMap>(call.arguments()[2]);
        const auto token = options.value("handle_token").toString();
        if (token.isEmpty() || options.value("directory").toBool() != (mode == Kind::Directory) ||
            options.value("current_name").toString() != (mode == Kind::Save ? "Draft.txt" : ""))
            qFatal("Incorrect FileChooser options");
        const auto sender = call.service().sliced(1).replace('.', '_');
        handle = QString(path) + "/request/" + sender + "/" + token;
        // Send Response before the method reply to exercise early subscription.
        if (!closeParent) {
            auto message = QDBusMessage::createTargetedSignal(call.service(), handle,
                "org.freedesktop.portal.Request", "Response");
            message << code << QVariantMap{{"uris", uris}};
            if (!bus.send(message)) qFatal("Could not send Response");
        }
        if (!bus.send(call.createReply(QVariant::fromValue(QDBusObjectPath(handle)))))
            qFatal("Could not send the handle");
        if (closeParent) closeParent();
        return true;
    }
};

void check(Desktop &portal, Kind kind, uint code, const QStringList &uris, Result outcome,
           const QString &path = {}) {
    QWindow window;
    portal.mode = kind;
    portal.code = code;
    portal.uris = uris;
    bool received = false;
    present(window, kind, "Select", kind == Kind::Save ? "Draft.txt" : "",
        [&](Result result, QByteArray data) {
            if (result != outcome || received || (outcome == Result::Selected && data != path.toUtf8()) ||
                (outcome == Result::Failed && data.isEmpty()))
                qFatal("Unexpected portal response: %s", data.constData());
            received = true;
            QCoreApplication::quit();
        });
    if (!Panel::busy(window)) qFatal("Missing pending request");
    QCoreApplication::exec();
    if (!received || Panel::busy(window)) qFatal("Request did not complete");
}

} // namespace

int main(int argc, char **argv) {
    if (qgetenv("SOME_PRIVATE_PORTAL") != "1") return 1;
    QGuiApplication application(argc, argv);
    application.setQuitOnLastWindowClosed(false);
    QTimer::singleShot(10000, [] { qFatal("Portal test timed out"); });
    auto bus = QDBusConnection::connectToBus(QDBusConnection::SessionBus, "test-portal");
    Desktop portal;
    if (!bus.registerService(service) ||
        !bus.registerVirtualObject(path, &portal, QDBusConnection::SubPath))
        qFatal("Private portal unavailable");
    QTemporaryDir temp;
    if (!temp.isValid()) return 1;
    const auto file = temp.filePath(QStringLiteral("a + % \u00e9.txt"));
    const auto uri = QString::fromUtf8(QUrl::fromLocalFile(file).toEncoded());
    check(portal, Kind::Open, 0, {uri}, Result::Selected, file);
    check(portal, Kind::Save, 0, {uri}, Result::Selected, file);
    check(portal, Kind::Directory, 0, {QUrl::fromLocalFile(temp.path()).toString()},
          Result::Selected, temp.path());
    check(portal, Kind::Open, 1, {}, Result::Cancelled);
    check(portal, Kind::Open, 2, {}, Result::Failed);
    check(portal, Kind::Open, 0, {uri, uri}, Result::Failed);
    check(portal, Kind::Open, 0, {"https://example.org/"}, Result::Failed);
    check(portal, Kind::Open, 0, {"file:///tmp/a%00b"}, Result::Failed);
    check(portal, Kind::Open, 0, {"file:///tmp/%FF"}, Result::Failed);
    check(portal, Kind::Directory, 0, {uri}, Result::Failed);
    auto window = std::make_unique<QWindow>();
    portal.mode = Kind::Open;
    portal.closeParent = [&] { window.reset(); };
    present(*window, Kind::Open, "Select", {}, [](Result, QByteArray) {
        qFatal("Response sent to a retired window");
    });
    application.exec();
    return portal.closed ? 0 : 1;
}
