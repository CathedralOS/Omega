//! A native callback is identified by its published Psi program and placement.
//! Its 42-byte encoding carries the vocabulary marker, program fingerprint and
//! placement index in that order. A zero program fingerprint marks absence.

#![forbid(unsafe_code)]

use terminal_psi::{SemanticFingerprint, TerminalPsiIdentity, VocabularyMarker};

pub const ENCODED_LEN: usize = 42;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct MachineFunctionIdentity {
    caller: TerminalPsiIdentity,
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
        let mut idx = 0;
        while idx < 32 {
            if bytes[idx] != 0 {
                return true;
            }
            idx += 1;
        }
        false
    }

    pub const fn to_bytes(self) -> [u8; ENCODED_LEN] {
        let mut bytes = [0u8; ENCODED_LEN];
        let vocab = self.caller.vocabulary_marker.get().to_le_bytes();
        bytes[0] = vocab[0];
        bytes[1] = vocab[1];
        let fp = self.caller.program_fingerprint.as_bytes();
        let mut i = 0;
        while i < 32 {
            bytes[2 + i] = fp[i];
            i += 1;
        }
        let placement = (self.placement_index as u64).to_le_bytes();
        let mut j = 0;
        while j < 8 {
            bytes[34 + j] = placement[j];
            j += 1;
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
