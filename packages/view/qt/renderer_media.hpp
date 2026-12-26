#pragma once

#include <QPainter>
#include <functional>

namespace view_qt {

// The optional media adapter captures an owned frame in this paint operation.
// The window replaces the operation on the GUI thread between scene draws.
using VideoPaint = std::function<void(QPainter &, const QRectF &, Qt::AspectRatioMode)>;

} // namespace view_qt
