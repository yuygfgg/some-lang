#include "panel.hpp"
#include "bridge.hpp"
#include <QGuiApplication>
#include <QStringDecoder>
#include <atomic>
#include <limits>

namespace {

bool decode(const uint8_t *data, size_t length, QString &text) {
    if (length > size_t(std::numeric_limits<int>::max())) return false;
    using Flag = QStringConverter::Flag;
    QStringDecoder decoder(QStringDecoder::Utf8, Flag::Stateless | Flag::ConvertInitialBom);
    text = decoder(QByteArrayView(reinterpret_cast<const char *>(data), qsizetype(length)));
    return !decoder.hasError() && !text.contains(QChar::Null);
}

} // namespace

extern "C" uint64_t some_dialog_request(uint64_t key, int32_t mode,
                                        const uint8_t *title, size_t titleLength,
                                        const uint8_t *name, size_t nameLength) {
    using namespace view_dialogs;
    try {
        QString caption, suggestion;
        if (mode < int(Kind::Open) || mode > int(Kind::Directory) ||
            !decode(title, titleLength, caption) || !decode(name, nameLength, suggestion) ||
            suggestion.contains('/') || suggestion == "." || suggestion == "..") return 0;
        static std::atomic<uint64_t> next{1};
        const auto id = next.fetch_add(1, std::memory_order_relaxed);
        if (!id) return 0;
        const auto accepted = view_qt::postToWindow(key, [=](QWindow &window) {
            auto done = [&window, id](Result result, QByteArray data) {
                view_qt::dialogResponse(window, id, int32_t(result), std::move(data));
            };
            if (Panel::busy(window)) {
                done(Result::Failed, "The window already has an active file dialog");
                return;
            }
            if (QGuiApplication::platformName() == "offscreen") {
                done(Result::Failed, "File dialogs require a desktop session");
                return;
            }
            present(window, Kind(mode), caption, suggestion, std::move(done));
        });
        return accepted ? id : 0;
    } catch (...) {
        return 0;
    }
}
