#import <AppKit/AppKit.h>
#include "panel.hpp"
#include <QGuiApplication>
#include <QPointer>

namespace view_dialogs {
namespace {

class Sheet final : public Panel {
    NSSavePanel *panel;

public:
    Sheet(QWindow &window, Completion done) : Panel(window, std::move(done)) {}

    ~Sheet() override {
        if (pending()) {
            abandon();
            [panel cancel:nil];
        }
    }

    void open(NSWindow *parent, Kind kind, const QString &title, const QString &name) {
        if (kind == Kind::Save) {
            panel = [NSSavePanel savePanel];
            if (!name.isEmpty()) panel.nameFieldStringValue = name.toNSString();
        } else {
            auto *chooser = [NSOpenPanel openPanel];
            chooser.canChooseDirectories = kind == Kind::Directory;
            chooser.canChooseFiles = kind == Kind::Open;
            chooser.allowsMultipleSelection = NO;
            panel = chooser;
        }
        panel.message = title.toNSString();
        QPointer<Sheet> receiver(this);
        [panel beginSheetModalForWindow:parent completionHandler:^(NSModalResponse response) {
            if (receiver) receiver->selected(response);
        }];
    }

    void selected(NSModalResponse response) {
        if (response == NSModalResponseCancel) {
            finish(Result::Cancelled);
        } else if (response == NSModalResponseOK && panel.URL.isFileURL && panel.URL.path.length) {
            finish(Result::Selected, QString::fromNSString(panel.URL.path).toUtf8());
        } else {
            finish(Result::Failed, "The file dialog returned no local path");
        }
    }
};

} // namespace

void present(QWindow &window, Kind kind, const QString &title, const QString &name, Completion done) {
    if (QGuiApplication::platformName() != "cocoa") {
        done(Result::Failed, "File dialogs require the Cocoa platform");
        return;
    }
    auto *view = (__bridge NSView *)reinterpret_cast<void *>(window.winId());
    if (!view.window || view.window.attachedSheet) {
        done(Result::Failed, "The window cannot present a sheet");
        return;
    }
    auto *sheet = new Sheet(window, std::move(done));
    sheet->open(view.window, kind, title, name);
}

} // namespace view_dialogs
