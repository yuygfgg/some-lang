#pragma once

#include <QUrl>

namespace view_qt {

// A selected path must name exactly the same file after UTF-8 decoding.
// Reject replacement characters introduced by decoding invalid bytes.
inline QByteArray localPath(const QUrl &url) {
    if (!url.isValid() || !url.isLocalFile() || !url.authority().isEmpty() ||
        url.hasQuery() || url.hasFragment()) return {};
    auto bytes = QByteArray::fromPercentEncoding(url.path(QUrl::FullyEncoded).toUtf8());
    if (!bytes.startsWith('/') || bytes.contains('\0') || !bytes.isValidUtf8()) return {};
    return bytes;
}

} // namespace view_qt
