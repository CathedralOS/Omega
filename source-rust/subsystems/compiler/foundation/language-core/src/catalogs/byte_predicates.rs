// We define the closed set of byte-sequence observations (`ByteSequencePredicate`)
// shared between `core/collections/byte_observation.omg` and compiled
// operations, together with runtime evaluation (`holds_for`), subslice
// preservation, implication (`AsciiOnly` -> `ValidUtf8`), and 4-bit mask
// encoding. The compiler checks each declaration against its fixed Core catalog
// before attaching one of these observations to a call.

// Scope boundary: this module owns only the predicate vocabulary and its
// algebraic/runtime properties; fact tracking and call checking live in the
// source-to-psi checker.

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum ByteSequencePredicate {
    ValidUtf8,
    NoNul,
    AsciiOnly,
    NonEmpty,
}

impl ByteSequencePredicate {
    pub const ALL: [Self; 4] = [
        Self::ValidUtf8,
        Self::NoNul,
        Self::AsciiOnly,
        Self::NonEmpty,
    ];

    pub fn holds_for(self, bytes: &[u8]) -> bool {
        match self {
            Self::ValidUtf8 => std::str::from_utf8(bytes).is_ok(),
            Self::NoNul => !bytes.contains(&0),
            Self::AsciiOnly => bytes.iter().all(|byte| *byte < 128),
            Self::NonEmpty => !bytes.is_empty(),
        }
    }

    // Slicing a valid UTF-8 sequence can split a multi-byte scalar value, and
    // slicing a non-empty sequence can produce an empty slice; `NoNul` and
    // `AsciiOnly` are per-byte properties, so every subslice inherits them.
    pub fn is_subslice_preserving(self) -> bool {
        match self {
            Self::NoNul | Self::AsciiOnly => true,
            Self::ValidUtf8 | Self::NonEmpty => false,
        }
    }

    pub fn implies(self, other: Self) -> bool {
        self == other || (self == Self::AsciiOnly && other == Self::ValidUtf8)
    }

    pub fn mask_bit(self) -> u8 {
        match self {
            Self::ValidUtf8 => 1 << 0,
            Self::NoNul => 1 << 1,
            Self::AsciiOnly => 1 << 2,
            Self::NonEmpty => 1 << 3,
        }
    }

    pub fn in_mask(mask: u8) -> impl Iterator<Item = Self> {
        Self::ALL
            .into_iter()
            .filter(move |predicate| mask & predicate.mask_bit() != 0)
    }
}
