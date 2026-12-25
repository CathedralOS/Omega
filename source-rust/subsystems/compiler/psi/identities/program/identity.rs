#![deny(clippy::wildcard_enum_match_arm)]
// We define the two program-level identity markers stamped onto every portable
// Psi artifact: `VocabularyMarker` (a zero-sized witness whose numeric tag
// must match `CURRENT` on decode) and `SemanticFingerprint` (a 32-byte digest
// rendered as 64 lowercase hex digits). Together they form
// `TerminalPsiIdentity`, which lets consumers reject artifacts produced under
// an incompatible Psi vocabulary or a different semantic program before
// inspecting any rows.
//
// This crate is intentionally tiny and leaf-level (`#![forbid(unsafe_code)]`):
// it defines only the identity types and their `Record` encodings, never
// computing the digest itself.

//! The portable Psi vocabulary and fingerprint of one semantic program.
#![forbid(unsafe_code)]

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub struct VocabularyMarker;

impl VocabularyMarker {
    pub const CURRENT: Self = Self;

    pub const fn new(raw: u16) -> Option<Self> {
        if raw == Self::CURRENT.get() {
            Some(Self::CURRENT)
        } else {
            None
        }
    }

    // @Volatile: bump whenever portable Psi semantics or wire vocabulary changes
    // incompatibly so older artifacts are refused by `VocabularyMarker::new`.
    pub const fn get(self) -> u16 {
        // Logical proof parameters retain implications without executable selections.
        143
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub struct SemanticFingerprint([u8; 32]);

impl SemanticFingerprint {
    pub const fn from_bytes(bytes: [u8; 32]) -> Self {
        Self(bytes)
    }

    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

impl std::fmt::Debug for SemanticFingerprint {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Display::fmt(self, formatter)
    }
}

impl std::fmt::Display for SemanticFingerprint {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        const HEX: &[u8; 16] = b"0123456789abcdef";
        let mut hex_buffer = [0u8; 64];
        for (byte_index, &byte) in self.0.iter().enumerate() {
            hex_buffer[byte_index * 2] = HEX[(byte >> 4) as usize];
            hex_buffer[byte_index * 2 + 1] = HEX[(byte & 0x0f) as usize];
        }
        // SAFETY: `HEX` contains only ASCII bytes.
        formatter.write_str(std::str::from_utf8(&hex_buffer).expect("ASCII hex digits"))
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, record_storage::Record)]
pub struct TerminalPsiIdentity {
    pub vocabulary_marker: VocabularyMarker,
    pub program_fingerprint: SemanticFingerprint,
}
