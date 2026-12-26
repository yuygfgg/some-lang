#pragma once

#include "renderer_media.hpp"
#include <QByteArray>
#include <cstdint>
#include <functional>

class QObject;
class QWindow;

namespace view_qt {

// Only position reports can replace an adjacent report for the same stream.
inline constexpr int32_t MediaPosition = 6;

// The optional media adapter posts owned work from any worker. The other
// operations run on the GUI thread, inside the lifetime of the window.
bool postToWindow(std::function<void()> fn);
// Bind an application key to its current native lifetime before posting.
bool postToWindow(uint64_t key, std::function<void(QWindow &)> fn);
void dialogResponse(QWindow &parent, uint64_t request, int32_t code, QByteArray data);
QObject *windowContext();
void refreshVideo(uint64_t id, VideoPaint paint);
void mediaUpdate(uint64_t id, int32_t code, double position, double duration,
                 const QByteArray &detail = {});

} // namespace view_qt
