# Notices and confirmation

Use `import view;` and `import view/controls as c;` to display a message
or ask for a decision. The model controls which notices are visible.
For separate imports, use `view/controls/feedback` and `view/controls/tones`.

## Quick lookup

| Topic | Reference |
| --- | --- |
| Give feedback | [`banner`](#banner) · [`toast`](#toast) · [`Tone`](aids.md#tone) |
| Request a decision | [`confirm_dialog`](#confirm_dialog) · [`dialog`](../builders.md#dialog) |
| Explain a control | [`tooltip`](../builders.md#tooltip) |

See [the message loop](../../../docs/gui-design.md#one-update),
[closures](../../../skills/some-lang/references/05-iteration.md)
and the [interaction test](../tests/feedback.lang).

## Notices

### `banner`

Place a message in the normal layout.

`fn banner<M>(message: &[u8], tone: tones::Tone, dismiss: Option<M>) -> Layout<M>`

**Args**
- `message` — UTF-8 text to copy. The message wraps at the available width.
- `tone` — [Status color](aids.md#tone) resolved against the local theme.
- `dismiss` — Owned message for the close button. Use `None` to omit the button.

**Returns** — A full-width layout. The banner blocks clicks to controls
under it. Remove the banner from the next view to hide it.

**Example — offer to dismiss a warning**

```some-lang
import view;
import view/controls as c;
import /fmt/raw as out;

fn main() -> void {
    let alert = c::banner("Select a folder", c::Tone::Warning, Option::Some(7)).into_view();
    out::write_i64(len(&alert.bindings[..]) as i64);
    out::write_bytes("\n");
}
```

```output
1
```

### `toast`

Show a dismissible notification at the bottom right of a stack.

```text
fn toast<M>(id: i64, message: &[u8], tone: tones::Tone, duration_ms: u32,
    dismiss: fn(i64) -> M) -> View<M>
```

**Args**
- `id` — Unique sibling key for this notification. Use a new key to restart the timer.
- `message` — Display text and accessible button name. The view copies the bytes.
- `tone` — [Status color](aids.md#tone).
- `duration_ms` — Lifetime in milliseconds from the first mount. Zero
  disables automatic dismissal. A deadline beyond the clock range also
  disables automatic dismissal.
- `dismiss` — Owned callback that maps the notice ID to an application message.

**Returns** — An inset view with a maximum width of 360 logical units.
The default right and bottom insets are 16 units. Place the toast after
the content in a [stack](../builders.md#stack). A click, keyboard
activation, accessible press or timer expiration sends one dismissal.
Check the ID in the update handler before removing the notice.
An ordinary rebuild keeps the original deadline. Unmounting the toast
cancels delivery.

**Example — attach a timed notice**

```some-lang
import view;
import view/controls as c;
import /fmt/raw as out;

fn main() -> void {
    let notice = c::toast(12, "Copied", c::Tone::Success, 2500, |id| id);
    let page = stack([text("Notes").into_view(), move notice]).into_view();
    out::write_i64(len(&page.bindings[..]) as i64);
    out::write_bytes("\n");
}
```

```output
1
```

## Decisions

### `confirm_dialog`

Ask the user to accept or cancel an action.

```text
fn confirm_dialog<M>(body: View<M>, open: bool, title: &[u8], message: &[u8],
    accept: &[u8], @decide: fn(bool) -> M) -> View<M>
```

**Args**
- `body` — Owned application content behind the dialog.
- `open` — Whether to include the modal panel.
- `title` — Heading to copy.
- `message` — Explanation to copy. The panel wraps long text and can scroll.
- `accept` — Label that names the action, such as `"Discard"`.
- `decide` — Message factory. An open dialog calls the factory during
  construction for Cancel, acceptance and dismissal. Use a repeatable
  function with no side effects. A closed dialog makes no calls.

**Returns** — A stack that keeps the body under the same logical parent.
Only the open dialog accepts input. Cancel receives initial focus.
The accept button sends the message for `true`. Cancel, Escape and
a press outside send a message for `false`. Close the dialog in the
model. Focus returns to the invoking control if it remains available.

**Example — bind the decision to a Boolean**

```some-lang
import view;
import view/controls as c;
import /fmt/raw as out;

fn main() -> void {
    let page = text("Draft").into_view();
    let root = c::confirm_dialog(move page, true, "Discard changes?",
        "The draft will close.", "Discard", |yes| yes);
    out::write_i64(len(&root.bindings[..]) as i64);
    out::write_bytes("\n");
}
```

```output
3
```
