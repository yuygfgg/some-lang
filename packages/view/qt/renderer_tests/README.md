# Qt raster tests

Install Qt 6.5 or later with Gui, Svg and the offscreen platform plugin.
Run the tests from the repository root. The tests use an in-memory image
and do not open a window.

```sh
manifest=packages/view/qt/renderer_tests/some.toml
target/release/some-lang run --manifest-path "$manifest"
target/release/some-lang build --manifest-path "$manifest" -O2 -o /tmp/view-qt-pixels
/tmp/view-qt-pixels
```

Each test program exits with status zero on success. A failed assertion
prints a reason to standard error. Qt can also print platform font warnings.

[The test entry](pixels.lang) passes the platform records across the C ABI.
[The pixel checks](pixels.cpp) exercise the [renderer](../renderer.cpp)
and its [filter implementation](../renderer_filter.cpp) at device scales
1, 1.25, 1.5 and 2. The [some-lang entry](pixels.lang) supplies the same
[profiles and masks](../../effects.md) that an application records.
Checks cover Gaussian and custom kernels, variable filter strength,
rotated opacity masks and invalid sample ranges.
The wrapping test places the line edge inside a space in the
current font. It checks soft and explicit breaks, caret positions and
graphemes that exceed the available width.
A font test compares the advance of narrow and wide letters in the
system fixed-pitch family. Install a monospaced font on minimal systems.
The vector test sends contours from some-lang through the C interface.
It checks a path clip with a hole, two nested coordinate systems,
curves, an opacity group and the sampling area of a rotated backdrop.
It also checks color stops and alpha interpolation on both gradient axes.
The SVG tests cover inline and file sources, inherited color and alpha,
the view box, cache invalidation and malformed documents. The
[icon gallery test](../../../../examples/gui/tests/icons.lang) also checks
that the backend can load all bundled icons.
A mixed Latin and Hebrew line checks visual arrow navigation,
logical deletion boundaries, character hit testing and disjoint selection
and preedit marks. Other tests check image eviction, video replacement,
filter storage and malformed input. For real video decoding, run the
[media integration test](../media/README.md).

## Measure full-frame CPU drawing

Build the optimized test executable as shown above. Set the sample count
to a value from 20 to 10000. Leave the variable unset for pixel tests alone.

```sh
SOME_WORKERS=1 VIEW_QT_BENCH_FRAMES=240 /tmp/view-qt-pixels
```

[The benchmark](benchmark.cpp) prints CSV for scales 1 and 2. It scrolls
36 rounded swatches under a fixed 888 × 68 toolbar on a 960 × 540 canvas.
Each frame draws 74 labels. The three modes use the same scroll offsets.

- `flat` draws an opaque toolbar directly onto the target.
- `translucent` adds a translucent toolbar fill and composes the entire panel
  as one isolated group with opacity 0.94.
- `glass` also filters the pixels under the toolbar with a Gaussian blur.
  Sigma is 7 logical pixels.

Each mode warms up for 16 frames. The timer surrounds one call to
`Renderer::render`, including validation, image allocation, rasterization
and compositing. The p50 and p95 columns use nearest ranks in milliseconds.
The timer excludes build time, scene construction, UI layout, event handling
and presentation. The compiler's `-O2` option selects CMake's Release
configuration for C++. Record the C++ flags when comparing machines.

`target_bytes` counts the returned image. `temp_images_bytes` reports the
peak simultaneous storage for isolated layers and backdrop snapshots.
`temp_bytes` includes those images and the filter's row buffers and weights.
These values count buffer payloads. They exclude allocator overhead, Qt
internals, the scene and resource caches. The renderer rejects a frame
if the target and temporary buffers together exceed 512 MiB.

`text_cache_kib` reports the text cache's estimated cost at the last frame.
The text cache admits up to 8192 cost units. Each run costs one unit plus
one per 16 UTF-16 units. The decoded image cache admits up to 65536 KiB.
A request larger than its cache budget bypasses the cache.
