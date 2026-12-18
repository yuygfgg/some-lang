# Public TLS test credentials

These fixtures work only for local tests. Never trust this root outside
the tests. All keys use public, predictable P-256 scalars.

| File | Contents |
| --- | --- |
| `ca.pem` | Self-signed test root with scalar 1. |
| `server.pem` | Server certificate with scalar 3 and DNS SAN `localhost`, followed by its intermediate issuer with scalar 2. |
| `server.key` | Public test key for the server, encoded as unencrypted PKCS #8. |
| `expired.pem` | The same server identity with a leaf that expired on 1 January 2021, followed by the intermediate. |
| `other.pem` | Unrelated test root with scalar 4. |

The other certificates cover 1 January 2020 through 1 January 2120.
The tests use the real clock. They do not modify system trust or contact
an external service.
