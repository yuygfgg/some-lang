#import <AppKit/AppKit.h>
#include "cocoa.hpp"
#include <QCoreApplication>
#include <QPointer>
#include <QWindow>
#include <utility>

// Standard AppKit selectors let the system find each command. Restrict
// action delivery to the window that owns this menu, including during sheets.
@interface SomeViewEditTarget : NSObject <NSMenuItemValidation> {
@public
    __weak NSWindow *owner;
    view_qt::CocoaWindow::Enabled enabled;
    view_qt::CocoaWindow::Trigger trigger;
}
@end

@implementation SomeViewEditTarget
- (BOOL)allows:(view_qt::EditCommand)command {
    NSWindow *window = owner;
    return window && window == NSApp.keyWindow && enabled(command);
}

- (BOOL)validateMenuItem:(NSMenuItem *)item {
    return [self allows:static_cast<view_qt::EditCommand>(item.tag)];
}

- (void)run:(view_qt::EditCommand)command {
    if ([self allows:command]) trigger(command);
}

- (void)undo:(id)sender      { [self run:view_qt::Undo]; }
- (void)redo:(id)sender      { [self run:view_qt::Redo]; }
- (void)cut:(id)sender       { [self run:view_qt::Cut]; }
- (void)copy:(id)sender      { [self run:view_qt::Copy]; }
- (void)paste:(id)sender     { [self run:view_qt::Paste]; }
- (void)selectAll:(id)sender { [self run:view_qt::SelectAll]; }
@end

namespace view_qt {

struct CocoaWindow::Items {
    SomeViewEditTarget *target = [SomeViewEditTarget new];
    NSMenuItem *root = [[NSMenuItem alloc] initWithTitle:@"Edit" action:nullptr keyEquivalent:@""];
    id displayObserver = nil;
};

CocoaWindow::CocoaWindow(QWindow &window, Enabled enabled, Trigger trigger)
    : items(std::make_unique<Items>()) {
    NSView *view = (__bridge NSView *)reinterpret_cast<void *>(window.winId());
    items->target->owner = view.window;
    items->target->enabled = std::move(enabled);
    items->target->trigger = std::move(trigger);
    NSMenu *menu = [[NSMenu alloc] initWithTitle:@"Edit"];
    auto add = [&](NSString *title, SEL action, NSString *key, EditCommand command) {
        NSMenuItem *item = [menu addItemWithTitle:title action:action keyEquivalent:key];
        item.keyEquivalentModifierMask = NSEventModifierFlagCommand;
        if (command == Redo) item.keyEquivalentModifierMask |= NSEventModifierFlagShift;
        item.target = items->target;
        item.tag = command;
    };
    add(@"Undo", @selector(undo:), @"z", Undo);
    add(@"Redo", @selector(redo:), @"z", Redo);
    [menu addItem:NSMenuItem.separatorItem];
    add(@"Cut", @selector(cut:), @"x", Cut);
    add(@"Copy", @selector(copy:), @"c", Copy);
    add(@"Paste", @selector(paste:), @"v", Paste);
    [menu addItem:NSMenuItem.separatorItem];
    add(@"Select All", @selector(selectAll:), @"a", SelectAll);
    items->root.submenu = menu;
    updateMenu();

    // Post the change to the owning window. The system can finish a
    // queued notification after the window has begun to close.
    QPointer<QWindow> receiver(&window);
    items->displayObserver = [NSWorkspace.sharedWorkspace.notificationCenter
        addObserverForName:NSWorkspaceAccessibilityDisplayOptionsDidChangeNotification
                    object:nil queue:NSOperationQueue.mainQueue
                usingBlock:^(NSNotification *) {
        if (receiver) QCoreApplication::postEvent(receiver.data(), new QEvent(QEvent::StyleChange));
    }];
}

bool CocoaWindow::reducedMotion() const {
    return NSWorkspace.sharedWorkspace.accessibilityDisplayShouldReduceMotion;
}

void CocoaWindow::updateMenu() {
    // The menu bar belongs to the application. Keep a single Edit menu
    // and switch its owner when another document becomes the key window.
    if (!items->target->owner || items->target->owner != NSApp.keyWindow) return;
    static __weak NSMenuItem *current = nil;
    NSMenuItem *previous = current;
    if (previous != items->root) {
        [previous.menu removeItem:previous];
        current = items->root;
    }
    NSMenu *bar = NSApp.mainMenu;
    if (bar && items->root.menu != bar) {
        [items->root.menu removeItem:items->root];
        [bar addItem:items->root];
    }
    [items->root.submenu update];
}

CocoaWindow::~CocoaWindow() {
    [NSWorkspace.sharedWorkspace.notificationCenter removeObserver:items->displayObserver];
    items->target->owner = nil;
    [items->root.menu removeItem:items->root];
}

} // namespace view_qt
