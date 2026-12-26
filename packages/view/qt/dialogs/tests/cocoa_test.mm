#import <AppKit/AppKit.h>
#include "../panel.hpp"
#include <QDeadlineTimer>
#include <QFileInfo>
#include <QGuiApplication>
#include <QTemporaryDir>
#include <QThread>
#include <cstdio>
#include <cstdlib>

using namespace view_dialogs;

static void check(bool ok, const char *step) {
    if (ok) return;
    std::fprintf(stderr, "Failed at %s\n", step);
    std::exit(1);
}

template<typename Predicate>
static void waitFor(Predicate ready, const char *why) {
    QDeadlineTimer deadline(5000);
    while (!ready()) {
        check(!deadline.hasExpired(), why);
        QCoreApplication::processEvents();
        QThread::msleep(10);
    }
}

int main(int argc, char **argv) {
    @autoreleasepool {
        QGuiApplication app(argc, argv);
        app.setQuitOnLastWindowClosed(false);
        QTemporaryDir scratch;
        check(scratch.isValid(), "temporary directory");
        QWindow w;
        w.resize(720, 480);
        w.create();
        NSView *native = (__bridge NSView *)reinterpret_cast<void *>(w.winId());
        NSWindow *host = native.window;
        check(host != nil, "host");
        int responses = 0;
        for (auto kind : {Kind::Open, Kind::Directory, Kind::Save}) {
            const int before = responses;
            const QString name = "untitled.txt";
            const QString message = "File dialog test";
            QByteArray proposed;
            present(w, kind, message, name, [&](Result result, QByteArray bytes) {
                if (kind == Kind::Save) {
                    check(result == Result::Selected, "accept");
                    check(!bytes.isEmpty() && bytes == proposed, "returned URL");
                    check(bytes.endsWith("/" + name.toUtf8()), "output name");
                } else {
                    check(result == Result::Cancelled && bytes.isEmpty(), "cancel");
                }
                ++responses;
            });
            check(Panel::busy(w), "request");
            waitFor([&] { return host.attachedSheet != nil; }, "sheet");
            NSSavePanel *panel = (NSSavePanel *)host.attachedSheet;
            check([panel isKindOfClass:NSSavePanel.class], "native type");
            check([panel.message isEqualToString:message.toNSString()], "message");
            if (kind == Kind::Save) {
                check(![panel isKindOfClass:NSOpenPanel.class], "save mode");
                check([panel.nameFieldStringValue isEqualToString:name.toNSString()], "suggested name");
            } else {
                check([panel isKindOfClass:NSOpenPanel.class], "open mode");
                auto *open = (NSOpenPanel *)panel;
                check(!open.allowsMultipleSelection && open.canChooseDirectories == (kind == Kind::Directory)
                    && open.canChooseFiles == (kind == Kind::Open), "selection type");
            }
            bool rejected = false;
            present(w, Kind::Open, message, {}, [&](Result result, QByteArray data) {
                check(result == Result::Failed && !data.isEmpty(), "second sheet");
                rejected = true;
            });
            check(rejected, "immediate rejection");
            if (kind == Kind::Save) {
                panel.directoryURL = [NSURL fileURLWithPath:scratch.path().toNSString() isDirectory:YES];
                waitFor([&] {
                    return QFileInfo(QString::fromNSString(panel.directoryURL.path)).canonicalFilePath()
                        == QFileInfo(scratch.path()).canonicalFilePath();
                }, "temporary folder");
                panel.nameFieldStringValue = name.toNSString();
                waitFor([&] {
                    return panel.URL.isFileURL && [panel.URL.lastPathComponent isEqualToString:name.toNSString()];
                }, "proposed name");
                proposed = QString::fromNSString(panel.URL.path).toUtf8();
                // Test the completion handler without interacting with a desktop user.
                [host endSheet:panel returnCode:NSModalResponseOK];
            } else {
                [panel cancel:nil];
            }
            waitFor([&] { return responses == before + 1 && !host.attachedSheet; }, "closing");
            check(!Panel::busy(w), "completed");
        }
        {
            QWindow owner;
            owner.create();
            present(owner, Kind::Open, "Close window", {}, [&](Result, QByteArray) { ++responses; });
            check(Panel::busy(owner), "closing owner");
        }
        QCoreApplication::processEvents();
        check(responses == 3, "response count");
        std::puts("open, directory and save passed");
    }
}
