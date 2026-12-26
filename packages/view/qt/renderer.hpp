#pragma once

#include "some_lang_ffi.h"
#include "renderer_media.hpp"
#include <QByteArray>
#include <QFont>
#include <QImage>
#include <memory>
#include <vector>

namespace view_qt {

// Text shaping and input method queries use the same font and pixel size.
QFont textFont(double size, uint32_t flags);

struct ResourceError {
    uint64_t resource;
    QByteArray message;
};

struct Frame {
    std::vector<Draw> commands;
    QByteArray bytes;
    std::vector<::Effect> effects;
    std::vector<double> samples;
};

// Peak temporary storage excludes the returned image. Cache costs follow
// the renderer's eviction policy. They exclude allocator overhead.
struct RasterUsage {
    qint64 targetBytes = 0;
    qint64 temporaryImageBytes = 0;
    qint64 temporaryBytes = 0;
    qsizetype textCacheKiB = 0;
    qsizetype imageCacheKiB = 0;
};

// Each window owns its renderer. All calls run on the Qt application thread.
class Renderer {
public:
    Renderer();
    ~Renderer();

    void clearCache();
    std::vector<ResourceError> takeErrors();
    void setVideoFrame(uint64_t id, VideoPaint paint);
    bool measure(const TextRequest *requests, size_t count, const QByteArray &bytes, Metrics *out);
    // Query the character at cursor, or at (x,y) when a hit output is present.
    bool character(const TextRequest &request, const QByteArray &bytes, QRectF &out,
                   size_t *hit = nullptr);
    QImage render(const Frame &frame, QSize logical, qreal scale, RasterUsage *usage = nullptr);

private:
    struct Resources;
    std::unique_ptr<Resources> resources;
};

} // namespace view_qt
