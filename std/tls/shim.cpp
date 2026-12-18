#include <algorithm>
#include <cstring>
#include <list>
#include <memory>
#include <mutex>
#include <span>
#include <string_view>
#include <vector>

#include <botan/certstor_system.h>
#include <botan/credentials_manager.h>
#include <botan/data_src.h>
#include <botan/dns_name.h>
#include <botan/pk_keys.h>
#include <botan/pkcs8.h>
#include <botan/system_rng.h>
#include <botan/tls_callbacks.h>
#include <botan/tls_client.h>
#include <botan/tls_exceptn.h>
#include <botan/tls_extensions.h>
#include <botan/tls_policy.h>
#include <botan/tls_server.h>
#include <botan/tls_session.h>
#include <botan/tls_session_manager_noop.h>
#include <botan/x509cert.h>

namespace {
namespace TLS = Botan::TLS;
using Chain = std::vector<Botan::X509_Certificate>;

struct Policy final : TLS::Policy {
    explicit Policy(bool resume) : tickets(resume ? 1 : 0) {}
    const size_t tickets;
    bool allow_tls12() const override { return false; }
    bool allow_tls13() const override { return true; }
    // Check supplied revocation evidence. A private CA need not publish a CRL or OCSP response.
    bool require_cert_revocation_info() const override { return false; }
    size_t new_session_tickets_upon_handshake_success() const override { return tickets; }
};

struct Ticket {
    TLS::Session_with_Handle saved;
    uint16_t port;
    std::string protocol;
};

struct Credentials final : Botan::Credentials_Manager {
    Credentials(const uint8_t* names, size_t n, size_t capacity) : capacity(capacity) {
        for (size_t i = 0; i < n;) {
            const size_t length = names[i++];
            if (!length || length > n - i) throw Botan::Invalid_Argument("Invalid ALPN list");
            protocols.emplace_back(reinterpret_cast<const char*>(names + i), length);
            i += length;
        }
    }

    const size_t capacity;
    std::vector<std::string> protocols;
    std::mutex cache;
    std::list<Ticket> tickets;

    // Connections share the parsed credentials. Serialize access during handshake
    // steps only. Never hold this lock across a socket operation.
    std::mutex handshake;
    std::unique_ptr<Botan::Certificate_Store> roots;
    Chain chain;
    std::shared_ptr<Botan::Private_Key> key;

    std::vector<Botan::Certificate_Store*> trusted_certificate_authorities(
            const std::string&, const std::string&) override {
        if (!roots) return {};
        return {roots.get()};
    }

    Chain find_cert_chain(const std::vector<std::string>&,
                          const std::vector<Botan::AlgorithmIdentifier>&,
                          const std::vector<Botan::X509_DN>&,
                          const std::string& type, const std::string&) override {
        return type == "tls-server" ? chain : Chain{};
    }

    std::shared_ptr<Botan::Private_Key> private_key_for(
            const Botan::X509_Certificate& cert, const std::string&, const std::string&) override {
        if (chain.empty() || cert != chain.front()) return nullptr;
        return key;
    }
};

using Config = std::shared_ptr<Credentials>;

std::string_view text(const uint8_t* data, size_t n) {
    return n ? std::string_view(reinterpret_cast<const char*>(data), n) : std::string_view{};
}

Chain certificates(std::string_view pem) {
    constexpr std::string_view end = "-----END CERTIFICATE-----";
    Chain chain;
    for (;;) {
        const auto start = pem.find_first_not_of(" \t\r\n");
        if (start == pem.npos) return chain;
        pem.remove_prefix(start);
        const auto last = pem.find(end);
        if (!pem.starts_with("-----BEGIN CERTIFICATE-----") || last == pem.npos) return {};
        const size_t count = last + end.size();
        chain.emplace_back(reinterpret_cast<const uint8_t*>(pem.data()), count);
        pem.remove_prefix(count);
    }
}

// Botan borrows the callback data until the callback returns. Drain both queues
// in some-lang before reading the next TCP block or encrypting another record.
struct Queue {
    Botan::secure_vector<uint8_t> bytes;
    size_t offset = 0;

    void append(std::span<const uint8_t> data) {
        bytes.insert(bytes.end(), data.begin(), data.end());
    }

    size_t take(uint8_t* dst, size_t capacity) {
        const size_t n = std::min(bytes.size() - offset, capacity);
        if (n == 0) return 0;
        std::memcpy(dst, bytes.data() + offset, n);
        offset += n;
        if (offset == bytes.size()) {
            bytes.clear();
            offset = 0;
        }
        return n;
    }
};

struct Events final : TLS::Callbacks {
    explicit Events(Config options) : config(std::move(options)) {}

    Config config;
    std::string hostname;
    std::string protocol;
    std::string prior_protocol;
    bool resumed = false;
    Queue outgoing;
    Queue plaintext;
    bool fatal = false;
    bool eof = false;

    void tls_emit_data(std::span<const uint8_t> data) override { outgoing.append(data); }
    void tls_record_received(uint64_t, std::span<const uint8_t> data) override { plaintext.append(data); }
    void tls_alert(TLS::Alert alert) override { fatal = alert.is_fatal(); }

    std::string tls_server_choose_app_protocol(const std::vector<std::string>& offered) override {
        if (config->protocols.empty()) return {};
        for (const auto& preferred : config->protocols) {
            if (std::find(offered.begin(), offered.end(), preferred) != offered.end()) return preferred;
        }
        throw TLS::TLS_Exception(TLS::Alert::NoApplicationProtocol);
    }

    void tls_examine_extensions(const TLS::Extensions& extensions, TLS::Connection_Side,
                                TLS::Handshake_Type message) override {
        using ALPN = TLS::Application_Layer_Protocol_Notification;
        if (message == TLS::Handshake_Type::ClientHello) {
            // Bind server-side lookups before Botan selects a ticket.
            const auto* sni = extensions.get<TLS::Server_Name_Indicator>();
            hostname = sni ? sni->host_name() : "";
            const auto* names = extensions.get<ALPN>();
            protocol = names ? tls_server_choose_app_protocol(names->protocols()) : "";
        } else if (message == TLS::Handshake_Type::EncryptedExtensions) {
            const auto* name = extensions.get<ALPN>();
            protocol = name ? name->single_protocol() : "";
        }
    }

    void tls_session_established(const TLS::Session_Summary& session) override {
        resumed = session.was_resumption();
        if (resumed && protocol != prior_protocol) {
            throw TLS::TLS_Exception(TLS::Alert::NoApplicationProtocol);
        }
    }

    bool tls_peer_closed_connection() override {
        eof = true;
        return false; // TLS 1.3 permits a reply after the peer finishes writing.
    }
};

// Botan generates ticket identities, checks expiry and verifies PSK binders.
// Each channel uses a separate view of a bounded per-configuration store.
// Server lookups also need the listener port and the selected ALPN protocol.
class Sessions final : public TLS::Session_Manager {
    std::shared_ptr<Events> events;
    uint16_t port;

    template<typename Match>
    std::optional<TLS::Session_with_Handle> take(Match match) {
        auto& config = *events->config;
        std::lock_guard lock(config.cache);
        auto it = std::find_if(config.tickets.begin(), config.tickets.end(), match);
        if (it == config.tickets.end()) return {};
        events->prior_protocol = std::move(it->protocol);
        auto saved = std::move(it->saved);
        config.tickets.erase(it);
        return saved;
    }

    std::vector<TLS::Session_with_Handle> find_some(const TLS::Server_Information& info, size_t) override {
        auto saved = take([&](const Ticket& ticket) {
            return ticket.saved.session.server_info() == info;
        });
        if (!saved) return {};
        return {std::move(*saved)};
    }

    std::optional<TLS::Session> retrieve_one(const TLS::Session_Handle& handle) override {
        const auto id = handle.id();
        if (!id) return {};
        auto saved = take([&](const Ticket& ticket) {
            return ticket.port == port && ticket.protocol == events->protocol &&
                   ticket.saved.session.server_info().hostname() == events->hostname &&
                   ticket.saved.handle.id() == id;
        });
        if (!saved) return {};
        return std::move(saved->session);
    }

    void store(const TLS::Session& session, const TLS::Session_Handle& handle) override {
        auto& config = *events->config;
        std::lock_guard lock(config.cache);
        config.tickets.push_front({{session, handle}, port, events->protocol});
        if (config.tickets.size() > config.capacity) config.tickets.pop_back();
    }

    size_t remove(const TLS::Session_Handle& handle) override {
        auto& config = *events->config;
        std::lock_guard lock(config.cache);
        const auto id = handle.opaque_handle();
        return config.tickets.remove_if([&](const Ticket& ticket) {
            return ticket.saved.handle.opaque_handle() == id;
        });
    }

    size_t remove_all() override {
        auto& config = *events->config;
        std::lock_guard lock(config.cache);
        const auto n = config.tickets.size();
        config.tickets.clear();
        return n;
    }

public:
    Sessions(const std::shared_ptr<Botan::RandomNumberGenerator>& rng,
             std::shared_ptr<Events> callbacks, uint16_t listener_port)
        : Session_Manager(rng), events(std::move(callbacks)), port(listener_port) {}
};

struct Connection {
    Config config;
    std::shared_ptr<Events> events;
    std::unique_ptr<TLS::Channel> channel;

    Connection(const Config& credentials, const TLS::Server_Information& server)
        : config(credentials), events(std::make_shared<Events>(config)) {
        auto rng = std::make_shared<Botan::System_RNG>();
        auto policy = std::make_shared<Policy>(config->capacity > 0);
        std::shared_ptr<TLS::Session_Manager> sessions;
        if (config->capacity) sessions = std::make_shared<Sessions>(rng, events, server.port());
        else sessions = std::make_shared<TLS::Session_Manager_Noop>();
        std::lock_guard lock(config->handshake);
        if (config->roots) {
            channel = std::make_unique<TLS::Client>(events, sessions, config, policy, rng, server,
                TLS::Protocol_Version::TLS_V13, config->protocols);
        } else {
            channel = std::make_unique<TLS::Server>(events, sessions, config, policy, rng);
        }
    }
};

constexpr int32_t protocol_error = -1;
constexpr int32_t certificate_error = -2;
} // namespace

extern "C" void* some_tls_system_client(const uint8_t* names, size_t size, size_t capacity) {
    try {
        auto config = std::make_shared<Credentials>(names, size, capacity);
        config->roots = std::make_unique<Botan::System_Certificate_Store>();
        return new Config(std::move(config));
    } catch (...) { return nullptr; }
}

extern "C" void* some_tls_client(const uint8_t* ca, size_t n, const uint8_t* names, size_t size, size_t capacity) {
    try {
        const auto chain = certificates(text(ca, n));
        if (chain.empty()) return nullptr;
        auto roots = std::make_unique<Botan::Certificate_Store_In_Memory>();
        for (const auto& cert : chain) roots->add_certificate(cert);
        auto config = std::make_shared<Credentials>(names, size, capacity);
        config->roots = std::move(roots);
        return new Config(std::move(config));
    } catch (...) { return nullptr; }
}

extern "C" void* some_tls_server(const uint8_t* certs, size_t cert_len,
                                  const uint8_t* key, size_t key_len,
                                  const uint8_t* names, size_t size, size_t capacity) {
    try {
        auto config = std::make_shared<Credentials>(names, size, capacity);
        config->chain = certificates(text(certs, cert_len));
        if (config->chain.empty() || key_len == 0) return nullptr;
        Botan::DataSource_Memory input(key, key_len);
        config->key = Botan::PKCS8::load_key(input);
        if (config->key->subject_public_key() != config->chain.front().subject_public_key_info()) {
            return nullptr;
        }
        return new Config(std::move(config));
    } catch (...) { return nullptr; }
}

extern "C" void some_tls_release(void* config) { delete static_cast<Config*>(config); }

extern "C" void* some_tls_start(void* raw, const uint8_t* name, size_t n, uint16_t port) {
    try {
        const auto& config = *static_cast<Config*>(raw);
        if (!config->roots) return new Connection(config, TLS::Server_Information("", port));
        const auto host = Botan::DNSName::from_string(text(name, n));
        if (!host) return nullptr;
        return new Connection(config, TLS::Server_Information(host->name(), port));
    } catch (...) { return nullptr; }
}

extern "C" void some_tls_destroy(void* handle) { delete static_cast<Connection*>(handle); }

extern "C" bool some_tls_resumed(void* handle) {
    return static_cast<Connection*>(handle)->events->resumed;
}

extern "C" size_t some_tls_alpn_size(void* handle) {
    return static_cast<Connection*>(handle)->events->protocol.size();
}

extern "C" void some_tls_alpn(void* handle, uint8_t* dst, size_t capacity) {
    const auto& protocol = static_cast<Connection*>(handle)->events->protocol;
    if (capacity == protocol.size() && capacity != 0) std::memcpy(dst, protocol.data(), capacity);
}

extern "C" int32_t some_tls_feed(void* handle, const uint8_t* data, size_t n) {
    try {
        auto& conn = *static_cast<Connection*>(handle);
        auto& channel = *conn.channel;
        std::unique_lock lock(conn.config->handshake, std::defer_lock);
        if (!channel.is_handshake_complete()) lock.lock();
        channel.received_data(data, n);
        if (conn.events->fatal) return protocol_error;
        // A server can be active before it authenticates the client's Finished.
        if (channel.is_handshake_complete()) return 1;
        return conn.events->eof ? protocol_error : 0;
    } catch (const TLS::TLS_Exception& e) {
        return e.type() == TLS::Alert::BadCertificate ? certificate_error : protocol_error;
    } catch (...) { return protocol_error; }
}

extern "C" int32_t some_tls_send(void* handle, const uint8_t* data, size_t n) {
    try {
        static_cast<Connection*>(handle)->channel->send(data, n);
        return 0;
    } catch (...) { return protocol_error; }
}

extern "C" int32_t some_tls_shutdown(void* handle) {
    try {
        auto& conn = *static_cast<Connection*>(handle);
        conn.channel->close();
        return conn.events->outgoing.bytes.empty() ? protocol_error : 0;
    } catch (...) { return protocol_error; }
}

extern "C" size_t some_tls_outgoing(void* handle, uint8_t* dst, size_t n) {
    return static_cast<Connection*>(handle)->events->outgoing.take(dst, n);
}

extern "C" int64_t some_tls_plaintext(void* handle, uint8_t* dst, size_t n) {
    auto& events = *static_cast<Connection*>(handle)->events;
    const size_t count = events.plaintext.take(dst, n);
    if (count == 0 && !events.eof) return -1;
    return static_cast<int64_t>(count);
}
