#include <botan/hash.h>
#include <botan/kdf.h>
#include <botan/mac.h>
#include <botan/system_rng.h>
#include <string>

using Computation = Botan::Buffered_Computation;

static std::string sha2(uint32_t bits) {
    return "SHA-" + std::to_string(bits);
}

// Both constructors return a pointer to the common base subobject.
extern "C" void *some_crypto_hash(uint32_t bits) try {
    return static_cast<Computation *>(Botan::HashFunction::create_or_throw(sha2(bits)).release());
} catch (...) {
    return nullptr;
}

extern "C" void *some_crypto_hmac(uint32_t bits, const uint8_t *key, size_t size) try {
    auto mac = Botan::MAC::create_or_throw("HMAC(" + sha2(bits) + ")");
    mac->set_key(key, size);
    return static_cast<Computation *>(mac.release());
} catch (...) {
    return nullptr;
}

extern "C" void some_crypto_free(void *state) {
    delete static_cast<Computation *>(state);
}

extern "C" bool some_crypto_update(void *state, const uint8_t *data, size_t size) try {
    static_cast<Computation *>(state)->update(data, size);
    return true;
} catch (...) {
    return false;
}

extern "C" bool some_crypto_finish(void *state, uint8_t *dst, size_t size) try {
    static_cast<Computation *>(state)->final(std::span{dst, size});
    return true;
} catch (...) {
    return false;
}

extern "C" int32_t some_crypto_verify(void *state, const uint8_t *tag, size_t size) try {
    // Only Hmac owns a MAC and the language API requires that type for verify.
    auto *mac = static_cast<Botan::MAC *>(static_cast<Computation *>(state));
    return mac->verify_mac(tag, size) ? 1 : 0;
} catch (...) {
    return -1;
}

extern "C" bool some_crypto_hkdf(uint32_t bits, const uint8_t *secret, size_t secret_size,
                                 const uint8_t *salt, size_t salt_size,
                                 const uint8_t *info, size_t info_size,
                                 uint8_t *dst, size_t size) try {
    auto kdf = Botan::KDF::create_or_throw("HKDF(" + sha2(bits) + ")");
    kdf->derive_key(std::span{dst, size}, std::span{secret, secret_size},
                    std::span{salt, salt_size}, std::span{info, info_size});
    return true;
} catch (...) {
    return false;
}

extern "C" bool some_crypto_random(uint8_t *dst, size_t size) try {
    Botan::system_rng().randomize(dst, size);
    return true;
} catch (...) {
    return false;
}
