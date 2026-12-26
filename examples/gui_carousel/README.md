# Fieldnotes and Frost

Fieldnotes displays three landscape prints in a desktop carousel.
The application draws each illustration with [vector paths](../../packages/view/platform/vector.md),
lines, rectangles and circles. It needs no image files or network access.

## Run

Install the [Qt desktop dependencies](../../packages/view/qt/README.md#dependencies).
Run these commands from the repository root.

```sh
cargo build --release --locked --bin some-lang
target/release/some-lang build --manifest-path examples/gui_carousel/some.toml -O2 -o /tmp/fieldnotes
/tmp/fieldnotes
```

The first print is Alpine Dusk. The carousel advances every six seconds.
Drag a print left or right to change pages. **Pause** stops the timer.
**Reduce motion** switches pages without a slide. **Reverse order**
keeps the current print selected and changes its position. **Save**
marks the current print for this session. Resize the window to move the
motion control into the footer.

## Compare filters in Frost

Frost applies a [sampled kernel](../../packages/view/effects.md) to the
same prints. Build the `effects` entry from the repository root.

```sh
target/release/some-lang build --manifest-path examples/gui_carousel/some.toml --entry effects -O2 -o /tmp/frost
/tmp/frost
```

1. Select **Gaussian**, **Box** or **Triangle** to compare kernels.
2. Select **Split** to give more weight to distant samples.
3. Move **Radius** to change the sampling distance.
4. Turn off **Gradient** to apply the full effect across the picture.
5. Select **Next print** to keep the settings and change the source.

[effects.lang](effects.lang) defines the Split profile and a smooth
left-to-right change in filter strength. A separate opacity mask darkens
the lower edge. The title and button stay sharp.

## Check the interaction

```sh
python3 tools/test-gui.py --qt --only qt/gui_carousel --backend O2
```

The [window test](tests/smoke.lang) uses a shorter interval. It checks
both swipe directions, page identity after reordering, bookmarks, motion,
automatic advance and the narrow layout. It saves five frames in a
temporary directory and closes the window.
The [Frost test](tests/effects.lang) checks the kernel switch, radius,
mask and print selection. Use `--only qt/gui_carousel/effects` to run it alone.

[gallery.lang](gallery.lang) owns the model and assembles keyed pages.
[prints.lang](prints.lang) records the landscape commands. The
[carousel](../../packages/view/builders.md#carousel) owns the current
selection and its timer.
