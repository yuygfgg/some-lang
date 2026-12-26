#include "../renderer.hpp"
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <stdexcept>

namespace {
using namespace view_qt;
constexpr QSize viewport(960, 540);
constexpr int warmup = 16;
enum class Mode { Flat, Translucent, Glass };

Draw &add(Frame &frame, int op, Rect rect = {}, QRgb color = 0, double radius = 0, double size = 0) {
    auto &cmd = frame.commands.emplace_back();
    cmd.op = op;
    cmd.rect = rect;
    cmd.color = color;
    cmd.radius = radius;
    cmd.size = size;
    return cmd;
}

void label(Frame &frame, Rect rect, const QByteArray &text, double size, QRgb color, uint32_t flags) {
    auto &cmd = add(frame, 3, rect, color, 0, size);
    cmd.flags = flags | 8; // Center vertically.
    cmd.offset = frame.bytes.size();
    cmd.length = text.size();
    frame.bytes += text;
}

Frame scene(int scroll, Mode mode, const Frame &filters) {
    constexpr std::array<QRgb, 8> colors{
        0xff7861ce, 0xff285897, 0xff098c93, 0xff287257,
        0xff985432, 0xffb34958, 0xff8e4579, 0xff485461,
    };
    constexpr Rect toolbar{36, 32, 888, 68};
    Frame frame = filters;
    add(frame, 1, {0, 0, 960, 540}, 0xffe5e8ed);
    add(frame, 4, {12, 12, 936, 516}, 0, 24);
    if (mode != Mode::Flat)
        add(frame, 8, {}, 0, 0, 0.94);
    add(frame, 1, {12, 12, 936, 516}, 0xfff8f9fb);
    for (int row = 0; row < 6; ++row) {
        for (int col = 0; col < 6; ++col) {
            const auto i = row * 6 + col;
            const QRgb color = colors[i % colors.size()];
            const double x = 18 + 156 * col;
            const double y = 18 + 104 * row - scroll;
            add(frame, 1, {x, y, 144, 92}, color, 12);
            label(frame, {x + 12, y + 30, 120, 24}, "Swatch " + QByteArray::number(i + 1),
                  16, 0xffffffff, 1);
            label(frame, {x + 12, y + 54, 120, 24}, "#" + QByteArray::number(color, 16).mid(2),
                  13, 0xe6ffffff, 0);
        }
    }
    if (mode == Mode::Glass)
        add(frame, 6, toolbar, 0, 20).offset = 0;
    add(frame, 1, toolbar, mode == Mode::Flat ? 0xfff7f8fc : 0xbff7f8fc, 20);
    add(frame, 2, toolbar, 0xffffffff, 20, 1);
    label(frame, {60, 44, 240, 44}, "Color collection", 20, 0xff202734, 1);
    add(frame, 1, {788, 46, 116, 40}, 0xff384eb7, 12);
    label(frame, {788, 46, 116, 40}, "Export", 15, 0xffffffff, 1 | 2);
    if (mode != Mode::Flat)
        add(frame, 9);
    add(frame, 5);
    return frame;
}

void measure(Mode mode, const char *name, int scale, int count, const Frame &filters = {}) {
    using Clock = std::chrono::steady_clock;
    Renderer renderer;
    RasterUsage usage;
    std::vector<double> times;
    times.reserve(count);
    for (int i = -warmup; i < count; ++i) {
        const auto frame = scene(((i + warmup) * 3) % 104, mode, filters);
        const auto start = Clock::now();
        const auto image = renderer.render(frame, viewport, scale, &usage);
        const auto stop = Clock::now();
        if (image.isNull() || image.size() != viewport * scale || !renderer.takeErrors().empty())
            throw std::runtime_error("benchmark frame failed");
        if (i >= 0)
            times.push_back(std::chrono::duration<double, std::milli>(stop - start).count());
    }
    std::sort(times.begin(), times.end());
    const auto percentile = [&](double p) { return times[size_t(std::ceil(count * p)) - 1]; };
    std::printf("%s,%d,%d,%.3f,%.3f,%lld,%lld,%lld,%lld\n", name, scale, count,
                percentile(0.50), percentile(0.95),
                static_cast<long long>(usage.targetBytes),
                static_cast<long long>(usage.temporaryImageBytes),
                static_cast<long long>(usage.temporaryBytes),
                static_cast<long long>(usage.textCacheKiB));
    std::fflush(stdout);
}

} // namespace

void benchmarkRenderer(int samples, const view_qt::Frame &filters, size_t toolbar) {
    if (samples < 20 || samples > 10000)
        throw std::invalid_argument("VIEW_QT_BENCH_FRAMES must be between 20 and 10000");
    // Keep only the unmasked toolbar profile in the benchmark scene.
    view_qt::Frame glass;
    auto effect = filters.effects.at(toolbar);
    const auto first = filters.samples.begin() + effect.offset;
    glass.samples.assign(first, first + effect.length);
    effect.offset = 0;
    glass.effects.push_back(effect);
    std::printf("mode,scale,frames,p50_ms,p95_ms,target_bytes,temp_images_bytes,temp_bytes,text_cache_kib\n");
    for (int scale : {1, 2}) {
        measure(Mode::Flat, "flat", scale, samples);
        measure(Mode::Translucent, "translucent", scale, samples);
        measure(Mode::Glass, "glass", scale, samples, glass);
    }
}
