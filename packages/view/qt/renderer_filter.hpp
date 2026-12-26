#pragma once

#include <QImage>
#include <QPainterPath>
#include <QTransform>
#include <optional>
#include <vector>

class QPainter;

namespace view_qt {

struct Frame;

// The frame owns the samples. Planning and painting use the same device
// kernel and pixel bounds, including the margin around a backdrop.
class RasterFilter {
public:
    RasterFilter(const Frame &frame, size_t index, QSize pixels, qreal scale,
                 QRectF local, const QTransform &world, std::optional<QPainterPath> clip);

    qint64 sampleBytes() const;
    qint64 workspaceBytes() const;
    void apply(QImage &layer) const;
    void backdrop(QPainter &painter, const QImage &target) const;

private:
    int savedRows() const;
    int paddedWidth() const;
    float opacity(int x, int y) const;
    void maskLayer(QImage &layer) const;

    QTransform deviceToMask;
    std::optional<QPainterPath> clip;
    const double *mask = nullptr;
    int columns = 0, rows = 0;
    int radius = 0;
    std::vector<float> weight;
    QRect sample;
    QRect output;
};

} // namespace view_qt
