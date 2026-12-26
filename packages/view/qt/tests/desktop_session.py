"""Exercise one example in the session created by desktop.py."""

from contextlib import contextmanager, nullcontext
import os
from pathlib import Path
import re
import subprocess
import sys
import time


if os.environ.get("VIEW_TEST_HOME") != os.getcwd():
    sys.exit("Use desktop.py to start a private display.")

import gi
gi.require_version("Atspi", "2.0")
gi.require_version("Gdk", "3.0")
from gi.repository import Atspi, Gdk, GLib
from Xlib import X, XK, display, protocol
from Xlib.ext import xtest


def wait_for(what, read):
    context = GLib.MainContext.default()
    deadline = time.monotonic() + 25
    while time.monotonic() < deadline:
        while context.pending():
            context.iteration(False)
        result = read()
        if result:
            return result
        time.sleep(0.05)
    raise TimeoutError(f"Timed out waiting for {what}")


def children(node):
    for index in range(node.get_child_count()):
        child = node.get_child_at_index(index)
        if child:
            yield child


def find(node, name):
    if node.get_name() == name:
        return node
    for child in children(node):
        result = find(child, name)
        if result:
            return result
    return None


def stop(process):
    if process.poll() is None:
        process.terminate()
        try:
            process.wait(timeout=5)
        except subprocess.TimeoutExpired:
            process.kill()
            process.wait()


@contextmanager
def pinyin():
    for key in ("preload-engines", "engines-order"):
        subprocess.run(["gsettings", "set", "org.freedesktop.ibus.general", key,
                        "['libpinyin', 'xkb:us::eng']"], check=True)

    def ready():
        result = subprocess.run(["ibus", "engine"], capture_output=True, text=True, timeout=5)
        return result.stdout.strip() == "libpinyin"

    daemon = subprocess.Popen(["ibus-daemon", "--xim"])
    try:
        wait_for("IBus libpinyin", ready)
        os.environ["IBUS_ADDRESS"] = subprocess.check_output(["ibus", "address"], text=True).strip()
        os.environ["QT_IM_MODULE"] = "ibus"
        yield
    finally:
        stop(daemon)


class Desktop:
    def __init__(self, output):
        self.display = display.Display()
        self.root = self.display.screen().root
        self.desktop = Atspi.get_desktop(0)
        self.output = output
        self.output.mkdir(exist_ok=True, parents=True)

    def visible(self):
        for window in self.root.query_tree().children:
            if window.get_attributes().map_state == X.IsViewable:
                yield window

    def panel(self):
        for window in self.visible():
            if "Ibus-ui-gtk3" in (window.get_wm_class() or ()):
                return window
        return None

    def capture(self, name):
        root = Gdk.get_default_root_window()
        frame = Gdk.pixbuf_get_from_window(root, 0, 0, root.get_width(), root.get_height())
        frame.savev(str(self.output / f"{name}.png"), "png", [], [])

    def key(self, *keys):
        if self.display.get_input_focus().focus != self.window:
            raise RuntimeError("The example does not have X11 focus")
        codes = [self.display.keysym_to_keycode(XK.string_to_keysym(name)) for name in keys]
        for code in codes:
            xtest.fake_input(self.display, X.KeyPress, code)
        for code in reversed(codes):
            xtest.fake_input(self.display, X.KeyRelease, code)
        self.display.sync()

    def close(self):
        atom = self.display.intern_atom
        event = protocol.event.ClientMessage(
            window=self.window, client_type=atom("WM_PROTOCOLS"),
            data=(32, [atom("WM_DELETE_WINDOW"), X.CurrentTime, 0, 0, 0]),
        )
        self.window.send_event(event)
        self.display.flush()

    def run(self, title, binary):
        log = self.output / f"{title}.log"
        env = dict(os.environ, QT_LOGGING_RULES="qt.qpa.input.methods.debug=true")
        with log.open("w") as stream:
            child = subprocess.Popen([binary], env=env, stderr=stream)
        try:
            def window():
                if child.poll() is not None:
                    raise RuntimeError(f"{title} exited before showing its window")
                return next((w for w in self.visible() if w.get_wm_name() == title), None)

            def application():
                return next((app for app in children(self.desktop)
                             if app.get_process_id() == child.pid), None)

            self.window = wait_for(title, window)
            self.window.configure(x=96, y=68, stack_mode=X.Above)
            self.window.set_input_focus(X.RevertToParent, X.CurrentTime)
            self.display.sync()
            app = wait_for("AT-SPI application", application)
            if title == "Counter":
                check_counter(self, app)
            else:
                check_swatches(self, app, log)
            self.close()
            if child.wait(timeout=15):
                raise RuntimeError(f"{title} exited with code {child.returncode}")
        finally:
            stop(child)
        print("PASS", title, os.environ["QT_SCALE_FACTOR"])


def check_counter(screen, app):
    wait_for("zero label", lambda: find(app, "0"))
    screen.capture("counter-start")
    for caption, expected in [("+", "1"), ("Reset", "0")]:
        button = wait_for(caption, lambda: find(app, caption))
        indices = range(Atspi.Action.get_n_actions(button))
        press = next((i for i in indices if Atspi.Action.get_action_name(button, i) == "Press"), None)
        if press is None or not Atspi.Action.do_action(button, press):
            raise RuntimeError(f"Cannot press {caption}")
        wait_for("label " + expected, lambda: find(app, expected))
        print("AT-SPI", caption, expected)
        screen.capture("counter-" + expected)


def compose(screen, log):
    # IBus repositions the panel on a candidate change. Let Qt report the
    # caret for each preedit before asking for the next candidate list.
    report = re.compile(
        r'preedit text: "([^"]+)".*?microFocus QRect\((\d+),(\d+) (\d+)x(\d+)\)', re.S
    )
    for key in "nihao":
        offset = len(log.read_text(errors="replace"))
        screen.key(key)
        match = wait_for("preedit and caret for " + key,
                         lambda: report.search(log.read_text(errors="replace"), offset))
    candidate, x, y, _, height = match.groups()
    return candidate, (int(x), int(y) + int(height))


def check_swatches(screen, app, log):
    field = wait_for("Color name", lambda: find(app, "Color name"))

    def value():
        return Atspi.Text.get_text(field, 0, -1)

    def focused():
        field.clear_cache()
        return field.get_state_set().contains(Atspi.StateType.FOCUSED)

    def selected():
        return Atspi.Text.get_n_selections(field) == 1

    if value() != "Cobalt" or not Atspi.Component.grab_focus(field):
        raise RuntimeError("Cannot focus the original Cobalt name")
    wait_for("editor focus", focused)
    screen.key("Control_L", "a")
    wait_for("text selection", selected)
    screen.capture("swatches-selected")
    candidate, anchor = compose(screen, log)

    def aligned():
        panel = screen.panel()
        if not panel:
            return False
        rect = panel.get_geometry()
        return anchor == (rect.x, rect.y)

    if candidate != "\u4f60\u597d":
        raise RuntimeError("Unexpected first candidate for nihao")
    wait_for("a candidate panel at the preedit caret", aligned)
    if value() != "Cobalt" or not selected():
        raise RuntimeError("Preedit changed the committed text or selection")
    print("IBus candidate anchored at", *anchor)
    screen.capture("swatches-preedit")
    screen.key("space")
    wait_for("committed text", lambda: value() == candidate and not selected())
    wait_for("candidate close", lambda: not screen.panel())
    if Atspi.Text.get_caret_offset(field) != len(candidate):
        raise RuntimeError("Incorrect committed caret offset")
    screen.capture("swatches-commit")


def main():
    title, binary, output = sys.argv[1:]
    subprocess.run([
        "gdbus", "call", "--session", "--dest", "org.a11y.Bus",
        "--object-path", "/org/a11y/bus", "--method", "org.freedesktop.DBus.Properties.Set",
        "org.a11y.Status", "IsEnabled", "<true>",
    ], check=True)
    with pinyin() if title == "Swatches" else nullcontext():
        Atspi.init()
        Desktop(Path(output)).run(title, binary)


if __name__ == "__main__":
    main()
