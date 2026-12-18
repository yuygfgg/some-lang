# Hashing and message authentication with `/crypto`

Use `import /crypto as c;` to call `c::hash` and the other functions by
name. Use `import /crypto;` for the method forms below. All sizes count
bytes. Input slices can contain zero bytes. The functions return raw bytes
and run synchronously on the current worker.

## Quick lookup

| Task | Reference |
| --- | --- |
| [Choose an algorithm](#algorithms-and-errors) | [`Hash`](#hash-enum) · [`digest_size`](#digest_size) · [`Error`](#error-enum) |
| [Process a complete message](#complete-messages) | [`hash`](#hash) · [`hmac`](#hmac) · [`verify_hmac`](#verify_hmac) |
| [Start a computation](#incremental-computations) | [`Hasher`](#hasher-struct) · [`new_hash`](#new_hash) · [`Hmac`](#hmac-struct) · [`new_hmac`](#new_hmac) |
| Add chunks and consume the state | [`update`](#update) · [`finish`](#finish) · [`verify`](#verify) |
| [Derive keys and generate bytes](#key-derivation-and-random-bytes) | [`hkdf`](#hkdf) · [`random_bytes`](#random_bytes) · [`fill_random`](#fill_random) |

[Botan setup](../../docs/cli.md#botan-for-crypto-and-tls) · [HTTPS example](../../examples/https_digest.lang) · [Standard library](../README.md)

The C++20 bindings require Botan 3.13 or later in the 3.x series with
`sha2_32`, `sha2_64`, `hmac`, `hkdf` and `system_rng`.
[`/tls`](../tls/README.md) uses the same installation. The runtime can
copy byte slices and does not guarantee that it erases secrets from memory.

## Algorithms and errors

### `Hash` enum

Select the SHA-2 algorithm for a digest, an HMAC tag or HKDF. Use the same
variant on both sides of a protocol.

**Variants**

| Variant | Algorithm | Digest or full tag in bytes | Maximum HKDF output in bytes |
| --- | --- | ---: | ---: |
| `Hash::Sha256` | SHA-256 | 32 | 8160 |
| `Hash::Sha384` | SHA-384 | 48 | 12240 |
| `Hash::Sha512` | SHA-512 | 64 | 16320 |

### `digest_size`

Get the output length for a [`Hash`](#hash-enum) variant.

`fn digest_size(algorithm: Hash) -> usize = .digest_size`

**Method** — `algorithm.digest_size()`.

**Args**
- `algorithm` — The SHA-2 algorithm to query.

**Returns** — The digest length in bytes. HMAC uses the same length for a
full tag. Multiply this value by 255 to get the [HKDF](#hkdf) output limit.

### `Error` enum

Identifies a failed computation. A tag mismatch has a separate result,
`Ok(false)`, so callers can distinguish it from a failed verification call.

**Variants**
- `Error::InvalidKeyLength` — An HMAC key has zero bytes or more than
  8192 bytes, or an HKDF salt has more than 8192 bytes.
- `Error::InvalidOutputLength` — The requested HKDF output exceeds the
  limit for the selected algorithm.
- `Error::Backend` — A native operation failed, or an earlier update failed
  on the same computation. Discard the failed state.

## Complete messages

### `hash`

Calculate the SHA-2 digest of a complete message.

`fn hash(algorithm: Hash, data: &[u8]) -> Result<Array<u8>, Error>`

**Args**
- `algorithm` — The [SHA-2 variant](#hash-enum) to use.
- `data` — The entire message. An empty slice is valid.

**Returns** — `Ok(digest)` with an owned array of `digest_size(algorithm)`
bytes. For authentication with a shared secret, use [`hmac`](#hmac).

**Errors** — `Backend` if the digest computation fails.

**Example — get the byte length of a SHA-256 digest**

```some-lang
import /crypto as c;
import /fmt as fmt;
import /unwrap;

fn main() -> void {
    let digest = c::hash(c::Hash::Sha256, "abc").unwrap();
    @(fmt::println) { len(&digest[..]) };
}
```

```output
32
```

### `hmac`

Compute a message authentication code with a shared secret.

`fn hmac(algorithm: Hash, key: &[u8], data: &[u8]) -> Result<Array<u8>, Error>`

**Args**
- `algorithm` — The hash function for HMAC.
- `key` — A secret of 1 to 8192 bytes. For a new key, generate
  `digest_size(algorithm)` [random bytes](#random_bytes).
  See [RFC 2104, section 3](https://www.rfc-editor.org/rfc/rfc2104.html#section-3).
- `data` — All bytes to authenticate, in order. The message can be empty.

**Returns** — `Ok(tag)` with the full `digest_size(algorithm)`-byte tag in a
new array. Keep the key private.

**Errors** — `InvalidKeyLength` for a key outside the accepted range.
`Backend` if HMAC initialization or computation fails.

### `verify_hmac`

Check a complete message against a received HMAC tag.

`fn verify_hmac(algorithm: Hash, key: &[u8], data: &[u8], tag: &[u8]) -> Result<bool, Error>`

**Args**
- `algorithm` — The hash function the sender used.
- `key` — The shared secret, from 1 to 8192 bytes.
- `data` — The complete message as the sender authenticated it.
- `tag` — The full tag in raw bytes. Decode hexadecimal or Base64 text first.

**Returns** — `Ok(true)` if the tag matches. A mismatch or a tag of the
wrong length gives `Ok(false)`. [Botan's MAC verifier](https://botan.randombit.net/handbook/api_ref/message_auth_codes.html)
compares equal-length tags in constant time.

**Errors** — `InvalidKeyLength` for an invalid key size. `Backend` if the
verification operation fails. Accept the message only on `Ok(true)`.

**Example — authenticate and verify one message**

```some-lang
import /crypto;
import /fmt as fmt;
import /unwrap;

fn authenticate() -> Result<bool, Error> {
    let algorithm = Hash::Sha256;
    let key = random_bytes(algorithm.digest_size())?;
    let tag = hmac(algorithm, &key[..], "note 42")?;
    verify_hmac(algorithm, &key[..], "note 42", &tag[..])
}

fn main() -> void {
    if (authenticate().unwrap()) { @(fmt::println) { "verified" }; }
}
```

```output
verified
```

## Incremental computations

### `Hasher` struct

Owns a digest computation for one message. [`new_hash`](#new_hash)
selects the algorithm. The fields are private.

**Implementations** — [`update`](#update) appends bytes.
[`finish`](#finish) consumes the state and returns the digest.

**Lifetime** — Keep the state in the task that created it. Its destructor
releases the native computation on scope exit, including early returns.

### `new_hash`

Start a digest with no message bytes.

`fn new_hash(algorithm: Hash) -> Result<Hasher, Error>`

**Args**
- `algorithm` — The SHA-2 variant to use for every chunk.

**Returns** — `Ok(state)` with a new [`Hasher`](#hasher-struct). Bind the
state with `let @state` to update it. Finishing immediately gives the
digest of the empty message.

**Errors** — `Backend` if Botan cannot initialize the digest.

### `Hmac` struct

Owns a keyed computation for one message. [`new_hmac`](#new_hmac)
initializes it from a secret key. The fields are private.

**Implementations** — [`update`](#update) appends bytes. Choose
[`finish`](#finish) to produce a tag or [`verify`](#verify) to check one.
Each consumes the state.

**Lifetime** — Keep the state in the task that created it. Dropping the
state releases its native computation. The state retains no borrow of the
caller's key.

### `new_hmac`

Start an HMAC computation for a message that arrives in chunks.

`fn new_hmac(algorithm: Hash, key: &[u8]) -> Result<Hmac, Error>`

**Args**
- `algorithm` — The hash function to use for all chunks.
- `key` — The secret key, from 1 to 8192 bytes. The function reads the
  key during initialization.

**Returns** — `Ok(state)` with a new [`Hmac`](#hmac-struct). You can
finish or verify an empty message without calling `update`.

**Errors** — `InvalidKeyLength` for an invalid key size. `Backend` if
Botan cannot initialize HMAC.

### `update`

Append one chunk to the computation. Chunk boundaries have no effect on
the result. Supply chunks in message order.

`interface<T> fn update(state: &mut T, data: &[u8]) -> Result<void, Error> = .update`

**Method** — `state.update(data)`.

**Args**
- `state` — An exclusive borrow of a `Hasher` or `Hmac`.
- `data` — The next bytes. An empty slice has no effect. The state
  retains no borrow of the slice after the call.

**Implementations**

| Signature | Effect |
| --- | --- |
| `impl update(state: &mut Hasher, data: &[u8]) -> Result<void, Error>` | Include the bytes in the SHA-2 digest. |
| `impl update(state: &mut Hmac, data: &[u8]) -> Result<void, Error>` | Authenticate the bytes with the key from `new_hmac`. |

**Returns** — `Ok(())` after the state processes the entire chunk.

**Errors** — `Backend` if this update or a previous update failed. Discard
the failed state. Later calls to `update`, `finish` or `verify` on that
state also return `Backend`.

### `finish`

Compute the final digest or tag and release the native state.

`interface<T> fn finish(state: T) -> Result<Array<u8>, Error> = .finish`

**Method** — `(move state).finish()`.

**Args**
- `state` — A `Hasher` or `Hmac` to consume. The call consumes it even
  on failure.

**Implementations**

| Signature | Result on success |
| --- | --- |
| `impl finish(state: Hasher) -> Result<Array<u8>, Error>` | The SHA-2 digest of the concatenated chunks. |
| `impl finish(state: Hmac) -> Result<Array<u8>, Error>` | The full HMAC tag for the concatenated chunks. |

**Returns** — `Ok(bytes)` with an owned array. Its length equals
[`digest_size`](#digest_size) for the algorithm selected at creation.

**Errors** — `Backend` if a previous update failed or Botan cannot
finish the computation.

### `verify`

Verify the tag for a message received in chunks.

`fn verify(state: Hmac, tag: &[u8]) -> Result<bool, Error> = .verify`

**Method** — `(move state).verify(tag)`.

**Args**
- `state` — The keyed computation to consume, even on failure.
- `tag` — The full tag in raw bytes, as for [`verify_hmac`](#verify_hmac).

**Returns** — `Ok(true)` for a valid tag. A mismatch or a tag of the wrong
length gives `Ok(false)`.

**Errors** — `Backend` if a previous update failed or verification could
not complete.

**Example — authenticate the same bytes with different chunk boundaries**

```some-lang
import /crypto;
import /fmt as fmt;
import /unwrap;

fn check_chunks() -> Result<bool, Error> {
    let algorithm = Hash::Sha384;
    let key = random_bytes(algorithm.digest_size())?;
    let @sender = new_hmac(algorithm, &key[..])?;
    sender.update("ab")?;
    sender.update("c")?;
    let tag = (move sender).finish()?;

    let @receiver = new_hmac(algorithm, &key[..])?;
    receiver.update("a")?;
    receiver.update("bc")?;
    (move receiver).verify(&tag[..])
}

fn main() -> void {
    if (check_chunks().unwrap()) { @(fmt::println) { "verified" }; }
}
```

```output
verified
```

## Key derivation and random bytes

### `hkdf`

Derive key material with the extract and expand steps in
[RFC 5869](https://www.rfc-editor.org/rfc/rfc5869.html).

`fn hkdf(algorithm: Hash, secret: &[u8], salt: &[u8], info: &[u8], size: usize) -> Result<Array<u8>, Error>`

**Args**
- `algorithm` — The SHA-2 variant for both HMAC steps.
- `secret` — Input key material. Use a high-entropy secret. HKDF does
  not provide password hashing.
- `salt` — Optional salt of up to 8192 bytes. Pass `""` to use the
  default salt of `digest_size(algorithm)` zero bytes.
- `info` — Application context. Use distinct labels for distinct purposes.
  Pass `""` when the protocol specifies an empty context.
- `size` — Number of output bytes, from zero to
  `255 * digest_size(algorithm)`, inclusive.

**Returns** — `Ok(key)` with exactly `size` bytes in a new array.
A size of zero produces an empty array.

**Errors**
- `InvalidKeyLength` if the salt exceeds 8192 bytes.
- `InvalidOutputLength` if `size` exceeds the [algorithm limit](#hash-enum).
- `Backend` if Botan cannot derive the key.

**Example — derive an upload key with a purpose-specific label**

```some-lang
import /crypto;
import /fmt as fmt;
import /unwrap;

fn main() -> void {
    let secret = random_bytes(32).unwrap();
    let salt = random_bytes(32).unwrap();
    let key = hkdf(Hash::Sha256, &secret[..], &salt[..], "notes v1 upload", 32).unwrap();
    @(fmt::println) { len(&key[..]) };
}
```

```output
32
```

### `random_bytes`

Allocate an array and fill it with bytes from
[Botan's system random number generator](https://botan.randombit.net/handbook/api_ref/rng.html).

`fn random_bytes(size: usize) -> Result<Array<u8>, Error>`

**Args**
- `size` — Number of bytes to generate. Zero is valid.

**Returns** — `Ok(bytes)` with a new array of length `size`.

**Errors** — `Backend` if the random number generator fails.

### `fill_random`

Fill a caller-supplied buffer from the same system random number
generator as [`random_bytes`](#random_bytes).

`fn fill_random(dst: &mut [u8]) -> Result<void, Error>`

**Args**
- `dst` — Exclusive access to the byte range to fill. An empty slice is valid.

**Returns** — `Ok(())` after filling the entire slice. Bytes outside the
slice remain unchanged.

**Errors** — `Backend` if generation fails. The call can modify part of
`dst` before it fails. Discard the contents of the entire slice.
