#include <QImage>
#include <QPainter>
#include <QPainterPath>
#include <cstdio>
#include <signal.h>

extern "C" bool qt_stack_ready() {
    stack_t stack{};
    if (sigaltstack(nullptr, &stack)) return false;
    std::fprintf(stderr, "after return flags=%d\n", stack.ss_flags);
    return !(stack.ss_flags & SS_ONSTACK);
}

extern "C" void qt_probe() {
    for (int scale : {1, 2, 3, 4, 5, 6, 7, 8}) {
        QImage image(480 * scale, 224 * scale, QImage::Format_ARGB32_Premultiplied);
        image.fill(0xfff6f5f3);
        QPainterPath path;
        path.addRoundedRect(20 * scale, 24 * scale, 440 * scale, 64 * scale, 18 * scale, 18 * scale);
        QPainter p(&image);
        p.setRenderHint(QPainter::Antialiasing);
        p.fillPath(path, QColor(255, 255, 255, 155));
        p.setPen(QPen(QColor(255, 255, 255, 165), scale));
        p.drawPath(path);
        stack_t s{};
        sigaltstack(nullptr, &s);
        std::fprintf(stderr, "scale=%d flags=%d\n", scale, s.ss_flags);
    }
}
