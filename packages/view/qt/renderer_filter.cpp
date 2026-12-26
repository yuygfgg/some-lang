#include "renderer_filter.hpp"
#include "renderer.hpp"
#include <QPainter>
#include <QVector4D>
#include <algorithm>
#include <stdexcept>
#include <utility>

namespace view_qt {
namespace {

double interpolate(double a, double b, double t) {
    return (1 - t) * a + t * b;
}

QVector4D channels(QRgb c) {
    return QVector4D(qRed(c), qGreen(c), qBlue(c), qAlpha(c));
}

QRgb pixel(const QVector4D &c) {
    return qRgba(qRound(c.x()), qRound(c.y()), qRound(c.z()), qRound(c.w()));
}

} // namespace

RasterFilter::RasterFilter(const Frame &frame, size_t index, QSize pixels, qreal scale,
                           QRectF local, const QTransform &world, std::optional<QPainterPath> backdropClip)
    : clip(std::move(backdropClip)), sample(QPoint(), pixels), output(sample) {
    const auto &effect = frame.effects.at(index);
    if (effect.columns > 257 || effect.rows > 257 || (effect.columns == 0) != (effect.rows == 0)
        || effect.length > 513 || effect.length == 1)
        throw std::invalid_argument("Invalid filter dimensions");
    const size_t count = effect.length + effect.columns * effect.rows;
    if (!count || effect.offset > frame.samples.size() || count > frame.samples.size() - effect.offset)
        throw std::invalid_argument("Invalid filter sample range");
    const auto *values = frame.samples.data() + effect.offset;
    for (size_t i = 0; i < count; ++i) {
        if (!(values[i] >= 0 && values[i] <= 1))
            throw std::invalid_argument("Invalid filter sample");
    }

    const double extent = effect.radius * scale;
    if (effect.length) {
        if (!(extent > 0 && extent <= 512))
            throw std::invalid_argument("Invalid filter radius");
        radius = qCeil(extent);
    } else if (effect.radius != 0 || clip) {
        throw std::invalid_argument("Invalid mask-only filter");
    }
    if (effect.columns && !local.isEmpty()) {
        mask = values + effect.length;
        columns = int(effect.columns);
        rows = int(effect.rows);
        // Device pixel centers map back to a unit square in local space.
        deviceToMask = QTransform::fromScale(1 / scale, 1 / scale) * world.inverted()
                     * QTransform::fromTranslate(-local.left(), -local.top())
                     * QTransform::fromScale(1 / local.width(), 1 / local.height());
    }
    // An unmasked content kernel can spread past the bounds of its child.
    if (clip || effect.columns) {
        const auto bounds = clip ? clip->boundingRect() : world.mapRect(local);
        const auto visible = bounds.intersected(QRectF(QPointF(), QSizeF(pixels) / scale));
        if (local.isEmpty() || visible.isEmpty()) {
            sample = output = {};
        } else {
            output = QRectF(visible.topLeft() * scale, visible.size() * scale)
                         .toAlignedRect().intersected(sample);
            sample = output.adjusted(-radius, -radius, radius, radius).intersected(sample);
            output.translate(-sample.topLeft());
        }
    }
    if (!radius)
        return;
    // Normalize the taps that this device actually samples. A nonzero
    // profile can still yield zero at every sampled distance.
    const auto tap = [&](int d) {
        const double at = std::min(d / extent, 1.0) * (effect.length - 1);
        const auto i = std::min(size_t(at), effect.length - 2);
        return interpolate(values[i], values[i + 1], at - i);
    };
    double total = tap(0);
    for (int d = 1; d <= radius; ++d)
        total += 2 * tap(d);
    if (!(total > 0))
        throw std::invalid_argument("Empty filter kernel");
    if (output.isEmpty())
        return;
    weight.resize(radius + 1);
    for (int d = 0; d <= radius; ++d)
        weight[d] = float(tap(d) / total);
}

int RasterFilter::savedRows() const {
    return std::min(sample.height(), radius * 2 + 1);
}

int RasterFilter::paddedWidth() const {
    return sample.width() + 2 * radius;
}

qint64 RasterFilter::sampleBytes() const {
    return clip ? qint64(sample.width()) * sample.height() * sizeof(QRgb) : 0;
}

qint64 RasterFilter::workspaceBytes() const {
    if (radius == 0 || output.isEmpty())
        return 0;
    const qint64 vectors = qint64(savedRows() + 1) * output.width() + paddedWidth();
    return vectors * sizeof(QVector4D) + (radius + 1) * sizeof(float);
}

float RasterFilter::opacity(int x, int y) const {
    const QPointF point = deviceToMask.map(QPointF(x + 0.5, y + 0.5));
    const double u = point.x(), v = point.y();
    if (!(u >= 0 && u <= 1 && v >= 0 && v <= 1))
        return 0;
    const double sx = u * (columns - 1);
    const double sy = v * (rows - 1);
    const int left = int(sx), right = std::min(left + 1, columns - 1);
    const int top = int(sy), bottom = std::min(top + 1, rows - 1);
    const auto line = [&](int row) {
        const auto *data = mask + row * columns;
        return interpolate(data[left], data[right], sx - left);
    };
    return float(interpolate(line(top), line(bottom), sy - top));
}

void RasterFilter::maskLayer(QImage &image) const {
    for (int y = 0; y < image.height(); ++y) {
        auto *dst = reinterpret_cast<QRgb *>(image.scanLine(y));
        if (y < sample.top() || y > sample.bottom()) {
            std::fill_n(dst, image.width(), 0);
            continue;
        }
        std::fill_n(dst, sample.left(), 0);
        for (int x = sample.left(); x <= sample.right(); ++x)
            dst[x] = pixel(channels(dst[x]) * opacity(x, y));
        std::fill(dst + sample.right() + 1, dst + image.width(), 0);
    }
}

// Filter premultiplied channels. Keep only the rows that the next vertical
// kernel can still read. Each input row is consumed before it is overwritten.
void RasterFilter::apply(QImage &image) const {
    if (!radius) {
        maskLayer(image);
        return;
    }
    if (output.isEmpty())
        return;
    // Backdrops use a cropped snapshot. Content lives in a full-size layer.
    const auto origin = clip ? QPoint() : sample.topLeft();
    const int w = output.width();
    const int h = sample.height();
    const int saved = savedRows();
    std::vector<QVector4D> lines(size_t(saved) * w), padded(paddedWidth()), out(w);
    auto row = [&](int y) {
        return lines.data() + (std::clamp(y, 0, h - 1) % saved) * w;
    };
    // Accumulate a short run of adjacent pixels before writing to the row.
    // Each pixel visits the same taps in the same order, including the tail.
    auto filter = [&](QVector4D *dst, auto span) {
        const auto center = span(0);
        constexpr int width = 16;
        int x = 0;
        for (; x <= w - width; x += width) {
            QVector4D block[width];
            for (int i = 0; i < width; ++i)
                block[i] = center[x + i] * weight[0];
            for (int d = 1; d <= radius; ++d) {
                const auto a = span(-d);
                const auto b = span(d);
                const float f = weight[d];
                for (int i = 0; i < width; ++i)
                    block[i] += (a[x + i] + b[x + i]) * f;
            }
            std::copy_n(block, width, dst + x);
        }
        for (; x < w; ++x) {
            dst[x] = center[x] * weight[0];
            for (int d = 1; d <= radius; ++d)
                dst[x] += (span(-d)[x] + span(d)[x]) * weight[d];
        }
    };
    auto center = padded.data() + radius;
    int consumed = std::max(output.top() - radius, 0);
    for (int y = output.top(); y <= output.bottom(); ++y) {
        while (consumed < std::min(y + radius + 1, h)) {
            const auto src = reinterpret_cast<const QRgb *>(image.constScanLine(origin.y() + consumed)) + origin.x();
            for (int x = 0; x < sample.width(); ++x)
                center[x] = channels(src[x]);
            std::fill_n(padded.data(), radius, center[0]);
            std::fill_n(center + sample.width(), radius, center[sample.width() - 1]);
            filter(row(consumed), [&](int dx) { return center + output.left() + dx; });
            ++consumed;
        }
        filter(out.data(), [&](int dy) { return row(y + dy); });
        auto dst = reinterpret_cast<QRgb *>(image.scanLine(origin.y() + y)) + origin.x() + output.left();
        if (mask) {
            for (int x = 0; x < w; ++x) {
                const float amount = opacity(sample.left() + output.left() + x, sample.top() + y);
                out[x] = channels(dst[x]) * (1 - amount) + out[x] * amount;
            }
        }
        for (int x = 0; x < w; ++x)
            dst[x] = pixel(out[x]);
    }
}

void RasterFilter::backdrop(QPainter &p, const QImage &target) const {
    if (output.isEmpty())
        return;
    QImage snapshot = target.copy(sample);
    if (snapshot.isNull())
        throw std::bad_alloc();
    apply(snapshot);
    p.save();
    p.resetTransform();
    p.setClipPath(*clip, Qt::IntersectClip);
    p.setCompositionMode(QPainter::CompositionMode_Source);
    p.drawImage(QPointF(sample.topLeft()) / target.devicePixelRatio(), snapshot);
    p.restore();
}

} // namespace view_qt
