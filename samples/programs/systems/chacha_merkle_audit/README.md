# ChaCha20 Merkle audit

The audit encrypts the first 64 bytes of the RFC 8439 section 2.4.2
plaintext, checks every ciphertext word and decrypts with a fresh copy
of the initial state. The fixed key, nonce and counter are test data only.

Four consecutive 16-byte ciphertext records form the leaves. Hash each
as SHA-256(0x00 || record) and each ordered pair as SHA-256(0x01 || left ||
right). An independent OpenSSL calculation gives the root
`3f7e2aac93e36b26d15d7cda92541a16ac4da1d914d6a1a41565c44d46f8b1d5`.

The verifier needs a trusted root. A Merkle proof alone cannot authenticate
the sender. Use authenticated encryption for actual messages.

Run `./target/release/xtask sample-gate --filter samples/programs/systems/chacha_merkle_audit --no-cache` from the repository root.
