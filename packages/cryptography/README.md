# Cryptography

Declare a path dependency on this package. The [signing and hashing](../../source-rust/application/tests/fixtures/library/run/crypto_vectors/build.omg) and [post-quantum](../../source-rust/application/tests/fixtures/library/run/pqc_vectors/build.omg) fixtures show both uses.

## Signing

Import `{cryptography}/ed25519.omg` for signing.

`ed25519_pubkey` and `ed25519_sign` accept a 32-byte seed. Pure Ed25519 signing accepts messages up to 1 MiB and writes 64 bytes. For repeated signing, initialize an `Ed25519Keypair` with `ed25519_init_lazy` or `ed25519_expand_seed`, then call `ed25519_sign_expanded`. Keep expanded secret material private and preserve the derived public key. `ed25519.omg` is legacy/interop-only (256-bit ECC) and is not recommended for new long-term signing; prefer `ml_dsa.omg`. The implementation has no verification API or independent side-channel or memory erasure audit. The field operations in `{cryptography}/field25519.omg` require bounded limbs. The precomputed table is an implementation detail.

## Post-quantum cryptography

Import each module explicitly from `{cryptography}/`:

```omega
use {cryptography}/sha3.omg as sha3;
use {cryptography}/ml_kem.omg as mlkem;
use {cryptography}/ml_dsa.omg as mldsa;
```

- `{cryptography}/sha3.omg` implements FIPS 202 (`keccak_f1600`, streaming `Sponge` absorb/squeeze, and one-shot `sha3_256`, `sha3_512`, `shake128`, `shake256`).
- `{cryptography}/ml_kem.omg` implements FIPS 203 ML-KEM-768 (`keygen_internal`, `encaps_internal`, `decaps`) with encapsulation-key modulus validation, decapsulation-key hash validation, and implicit rejection.
- `{cryptography}/ml_dsa.omg` implements FIPS 204 ML-DSA-65 (`keygen_internal`, `sign`, `verify`, `sign_internal`, `verify_internal`) with strict hint-unpack validation and context-bound Pure ML-DSA signing.

Callers must supply cryptographically secure random bytes from an OS CSPRNG for key-generation seeds, encapsulation randomness, and hedged signing randomness. These implementations have not undergone an independent side-channel or memory-erasure audit.

`{cryptography}/sha512.omg` provides `digest` for up to 1 MiB and writes 64 bytes. The three-slice helper returns eight words.
