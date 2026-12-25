#![deny(clippy::wildcard_enum_match_arm)]
// We identify a native callback thunk by its published `TerminalPsiIdentity` (vocabulary
// marker plus 32-byte semantic program fingerprint) and its `placement_index`.
//
// Its fixed 42-byte little-endian encoding packs the fields in order:
//   [0..2]   vocabulary marker (`u16` LE)
//   [2..34]  program fingerprint (`[u8; 32]`)
//   [34..42] placement index (`u64` LE)
// An all-zero 32-byte program fingerprint is the sentinel for absence: `Default` produces this
// invalid sentinel, `callback_thunk` and `from_bytes` reject it, and
// `callback_thunk_placement_index` returns `None` when it is present.
#![forbid(unsafe_code)]

use terminal_psi::{SemanticFingerprint, TerminalPsiIdentity, VocabularyMarker};

pub const ENCODED_LEN: usize = 42; // 2-byte vocabulary marker + 32-byte fingerprint + 8-byte placement index.

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct MachineFunctionIdentity {
    caller: TerminalPsiIdentity, // All-zero `program_fingerprint` marks an absent/invalid identity.
    placement_index: usize,
}

impl MachineFunctionIdentity {
    pub const fn callback_thunk(
        caller: TerminalPsiIdentity,
        placement_index: usize,
    ) -> Option<Self> {
        let identity = Self {
            caller,
            placement_index,
        };
        if identity.is_valid() {
            Some(identity)
        } else {
            None
        }
    }

    pub const fn caller(self) -> TerminalPsiIdentity {
        self.caller
    }

    pub const fn callback_thunk_placement_index(self) -> Option<usize> {
        if self.is_valid() {
            Some(self.placement_index)
        } else {
            None
        }
    }

    pub const fn is_valid(self) -> bool {
        let bytes = self.caller.program_fingerprint.as_bytes();
        let mut byte_index = 0;
        while byte_index < 32 {
            if bytes[byte_index] != 0 {
                return true;
            }
            byte_index += 1;
        }
        false
    }

    pub const fn to_bytes(self) -> [u8; ENCODED_LEN] {
        let mut bytes = [0u8; ENCODED_LEN];
        let vocab = self.caller.vocabulary_marker.get().to_le_bytes();
        bytes[0] = vocab[0];
        bytes[1] = vocab[1];
        let fp = self.caller.program_fingerprint.as_bytes();
        let mut fingerprint_index = 0;
        while fingerprint_index < 32 {
            bytes[2 + fingerprint_index] = fp[fingerprint_index];
            fingerprint_index += 1;
        }
        let placement = (self.placement_index as u64).to_le_bytes();
        let mut placement_byte_index = 0;
        while placement_byte_index < 8 {
            bytes[34 + placement_byte_index] = placement[placement_byte_index];
            placement_byte_index += 1;
        }
        bytes
    }

    pub fn from_bytes(bytes: [u8; ENCODED_LEN]) -> Option<Self> {
        let vocabulary_marker = VocabularyMarker::new(u16::from_le_bytes([bytes[0], bytes[1]]))?;
        let mut fingerprint = [0; 32];
        fingerprint.copy_from_slice(&bytes[2..34]);
        let mut placement = [0; 8];
        placement.copy_from_slice(&bytes[34..]);
        Self::callback_thunk(
            TerminalPsiIdentity {
                vocabulary_marker,
                program_fingerprint: SemanticFingerprint::from_bytes(fingerprint),
            },
            usize::try_from(u64::from_le_bytes(placement)).ok()?,
        )
    }
}

impl Default for MachineFunctionIdentity {
    fn default() -> Self {
        Self {
            caller: TerminalPsiIdentity {
                vocabulary_marker: VocabularyMarker::CURRENT,
                program_fingerprint: SemanticFingerprint::from_bytes([0; 32]),
            },
            placement_index: 0,
        }
    }
}

#[cfg(test)]
mod tests;
