# Desktop file dialogs

Use `import view/qt/dialogs as dialogs;` to ask for one local file or directory.
Each request runs asynchronously in a [Qt window](../README.md).
The caller owns all file reads and writes. Selecting a path does not open
or change the file.

## Quick lookup

| Task | API |
| --- | --- |
| Open a file | [`open_file`](#open_file) |
| Select an output path | [`save_file`](#save_file) |
| Choose a folder | [`choose_directory`](#choose_directory) |
| Handle the result | [`Response`](#response-enum) · [`response`](#response) |

See [project setup](../../README.md#dependency-and-imports),
[application events](../../README.md#on_event) and the
[platform protocol](../../platform/README.md#event-codes).
The [editor model](../../../../examples/gui_editor/notebook.lang) uses both
Open and Save As. Its observer copies the selected path into a message.

### Request lifetime

Wait for Ready before making a request. Pass zero for the main window.
For a second window, pass the key from the application's event observer.
The call copies the strings. It returns a nonzero request ID when the
window accepts the operation. Zero means the window is unavailable or
an argument is invalid. No response follows a zero result.

Store the ID in the application model. Call [`response`](#response) from
`.on_event`. One window can present one dialog at a time. A second
request while the first is active reports a failure. Closing the owner
window cancels its panel. Discard the ID on close. A new window with
the same key cannot receive the old result.

macOS uses AppKit sheets. Linux needs Qt DBus, a session bus and the
[FileChooser portal](https://flatpak.github.io/xdg-desktop-portal/docs/doc-org.freedesktop.portal.FileChooser.html).
The Linux adapter supplies the X11 window ID on XCB. On Wayland it uses
an [empty parent identifier](https://flatpak.github.io/xdg-desktop-portal/docs/window-identifiers.html).
The compositor can position the dialog independently of the owner.
The result still goes to the requesting window.

### `open_file`

Ask the user to select an existing file.

`fn open_file(window: u64, title: &[u8]) -> u64`

**Args**
- `window` — Key of a live window. Zero selects the main window.
- `title` — UTF-8 prompt without a zero byte.

**Returns** — A [request ID](#request-lifetime), or zero on failure.

### `save_file`

Ask the user for the destination of a save operation.

`fn save_file(window: u64, title: &[u8], name: &[u8]) -> u64`

**Args**
- `window` — Key of a live window. Zero selects the main window.
- `title` — UTF-8 prompt without a zero byte.
- `name` — Suggested UTF-8 file name. Use empty text to let the desktop
  choose a name. A slash, zero byte, `.` or `..` makes the name invalid.

**Returns** — A [request ID](#request-lifetime), or zero on failure.
Wait for a selected path before starting a write.

### `choose_directory`

Ask the user to select a directory.

`fn choose_directory(window: u64, title: &[u8]) -> u64`

**Args**
- `window` — Key of a live window. Zero selects the main window.
- `title` — UTF-8 prompt without a zero byte.

**Returns** — A [request ID](#request-lifetime), or zero on failure.

**Failure** — Linux needs a portal with directory selection. The adapter
reports a failure if an older portal returns a file.

### `Response` enum

Describe the outcome of one request.

`enum Response { Selected(&[u8]), Cancelled, Failed(&[u8]) }`

- `Selected(path)` — Absolute UTF-8 path to the local file or directory.
- `Cancelled` — The user dismissed the dialog.
- `Failed(detail)` — The desktop could not complete the request. The
  payload contains a diagnostic in UTF-8.

### `response`

Read the result for the matching request.

`fn response(request: u64, event: &p::Event) -> Option<Response>`

**Args**
- `request` — ID returned by a request function.
- `event` — Event borrowed from the application observer. Use
  `import view/platform as p;` for this type.

**Returns** — `None` for ID zero, an unrelated event or an unknown
response code. Otherwise, `Some` contains the matching response.
Each byte slice borrows the event. Copy the slice into an owned message
before retaining it.

### Example — match a file selection

This example uses a synthetic response. An application passes the ID
from `dialogs::open_file(0, "Open notes")` instead of 7.

```some-lang
import /bytes as bytes;
import /fmt/raw as out;
import view/qt/dialogs as dialogs;
import view/platform as p;

fn main() -> void {
    let @event = p::event(22);
    event.input.target = 7;
    event.input.key = 1;
    event.bytes = bytes::copy("/tmp/notes.txt");
    match (dialogs::response(7, &event)) {
        Option::Some(dialogs::Response::Selected(path)) => out::write_bytes(path),
        _ => abort(),
    }
    out::write_bytes("\n");
}
```

```output
/tmp/notes.txt
```

## Verification

The [window test](tests/window.lang) uses the Qt offscreen platform.
It checks rejected arguments and missing desktop support without opening
dialogs. Run the commands below from the repository root.

On macOS, the [AppKit test](tests/cocoa_test.mm) needs a desktop session.
It attaches native panels to a hidden window. It checks the save path
returned by AppKit, cancellation, concurrent requests and window closure.
It ends the save sheet programmatically without writing a file.

On Linux, the [portal test](tests/portal_test.cpp) uses a private D-Bus
session and a temporary directory. Install Qt DBus and `dbus-run-session`.
To run this test on macOS, add `-DVIEW_TEST_COCOA=OFF` to the configure command.

```sh
python3 tools/test-gui.py --qt --only qt/dialogs --native
cmake -S packages/view/qt/dialogs/tests -B target/view-dialog-tests
cmake --build target/view-dialog-tests
ctest --test-dir target/view-dialog-tests --output-on-failure
```
