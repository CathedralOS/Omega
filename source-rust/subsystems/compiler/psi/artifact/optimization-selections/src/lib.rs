//! Canonical target-neutral optimization request records, tags and identity encoding.
#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

// Mechanism:
// `PsiOptimizationSelections` stores a subset of the closed 9-pass
// `PsiOptimization` vocabulary in two synchronized forms: a `u16` bitmask for
// O(1) membership and equality checks, and a fixed inline array populated in
// strictly ascending tag order so `as_slice()` needs no heap allocation or
// sorting. Canonical wire encoding writes the 16-byte header (`PSIOPT\0\0`,
// little-endian version `1`, little-endian count) followed by the ascending
// 1-byte tags, and `identity()` hashes that exact byte buffer under the
// `psi.optimization-selections.v1\0` domain separator.

// Scope boundary:
// This crate only records, validates, serializes, and hashes requested
// optimization sets. Pass scheduling, legality checks, and IR rewrites live in
// the Psi optimizer.

// Provenance:
// Tag stability, canonical round-trip, and rejection tests live in the inline
// `optimization_selections::tests` module below.

pub mod optimization_selections {
    use std::fmt;

    const ENCODING_MAGIC: &[u8; 8] = b"PSIOPT\0\0";
    const ENCODING_VERSION: u32 = 1;
    const IDENTITY_DOMAIN: &[u8] = b"psi.optimization-selections.v1\0";

    macro_rules! psi_optimization_vocabulary {
        ($count:literal; $( $(#[$attribute:meta])* $variant:ident = $tag:literal ),+ $(,)?) => {
            #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
            #[repr(u8)]
            pub enum PsiOptimization {
                $( $(#[$attribute])* $variant = $tag ),+
            }

            impl PsiOptimization {
                pub const ALL: [Self; $count] = [$(Self::$variant),+];

                pub const fn name(self) -> &'static str {
                    match self {
                        $(Self::$variant => stringify!($variant)),+
                    }
                }

                #[inline]
                pub const fn bit(self) -> u16 {
                    1u16 << (self as u8)
                }

                #[inline]
                fn from_tag(tag: u8) -> Result<Self, PsiOptimizationSelectionDecodeError> {
                    match tag {
                        $($tag => Ok(Self::$variant),)+
                        _ => Err(PsiOptimizationSelectionDecodeError::UnknownTag(tag)),
                    }
                }
            }
        };
    }

    psi_optimization_vocabulary! {
        9;
        ControlFlowCleanup = 1,
        SparseConditionalConstantPropagation = 2,
        CopyPropagation = 3,
        GlobalValueNumbering = 4,
        DeadPureScalarElimination = 5,
        ProofCheckElision = 6,
        StateSpecialization = 7,
        RepresentationSpecialization = 8,
        LoopInvariantScalarMotion = 9,
    }

    #[derive(Debug, Clone, Eq)]
    pub struct PsiOptimizationSelections {
        mask: u16, // Bit `1 << (opt as u8)` for each selected optimization.
        len: u8,   // Active prefix length in `selected` (`0..=PsiOptimization::ALL.len()`).
        selected: [PsiOptimization; PsiOptimization::ALL.len()], // Canonical ascending-tag duplicate-free selections.
    }

    impl Default for PsiOptimizationSelections {
        #[inline]
        fn default() -> Self {
            Self {
                mask: 0,
                len: 0,
                selected: [PsiOptimization::ControlFlowCleanup; PsiOptimization::ALL.len()],
            }
        }
    }

    impl PartialEq for PsiOptimizationSelections {
        #[inline]
        fn eq(&self, other: &Self) -> bool {
            self.mask == other.mask
        }
    }

    impl PsiOptimizationSelections {
        fn from_mask(mask: u16) -> Self {
            let mut result = Self {
                mask,
                ..Self::default()
            };
            let mut bits = mask;
            let mut count = 0usize;
            while bits != 0 {
                // Extracting the lowest set bit visits tags in ascending order,
                // keeping `selected` canonical without a separate sort.
                let tag = bits.trailing_zeros() as u8;
                result.selected[count] = PsiOptimization::from_tag(tag)
                    .expect("set bits in PsiOptimizationSelections mask are valid tags");
                count += 1;
                bits &= bits - 1;
            }
            result.len = count as u8;
            result
        }

        pub fn new(
            selected: impl IntoIterator<Item = PsiOptimization>,
        ) -> Result<Self, DuplicatePsiOptimization> {
            let mut mask = 0u16;
            let mut duplicates = 0u16;
            for optimization in selected {
                let bit = optimization.bit();
                if (mask & bit) != 0 {
                    duplicates |= bit;
                }
                mask |= bit;
            }
            if duplicates != 0 {
                let tag = duplicates.trailing_zeros() as u8;
                return Err(DuplicatePsiOptimization(
                    PsiOptimization::from_tag(tag)
                        .expect("duplicate bits in PsiOptimizationSelections are valid tags"),
                ));
            }
            Ok(Self::from_mask(mask))
        }

        #[inline]
        pub fn as_slice(&self) -> &[PsiOptimization] {
            &self.selected[..usize::from(self.len)]
        }

        #[inline]
        pub fn is_empty(&self) -> bool {
            self.mask == 0
        }

        #[inline]
        pub fn contains(&self, optimization: PsiOptimization) -> bool {
            (self.mask & optimization.bit()) != 0
        }

        #[inline]
        fn encode_inline(&self) -> ([u8; 16 + PsiOptimization::ALL.len()], usize) {
            let slice = self.as_slice();
            let mut encoded = [0u8; 16 + PsiOptimization::ALL.len()];
            let len = 16 + slice.len();
            encoded[..8].copy_from_slice(ENCODING_MAGIC);
            encoded[8..12].copy_from_slice(&ENCODING_VERSION.to_le_bytes());
            let count = u32::try_from(slice.len())
                .expect("the closed Psi optimization vocabulary fits in u32");
            encoded[12..16].copy_from_slice(&count.to_le_bytes());
            for (slot, optimization) in encoded[16..len].iter_mut().zip(slice.iter()) {
                *slot = *optimization as u8;
            }
            (encoded, len)
        }

        pub fn encode(&self) -> Vec<u8> {
            let (encoded, len) = self.encode_inline();
            encoded[..len].to_vec()
        }

        pub fn decode(encoded: &[u8]) -> Result<Self, PsiOptimizationSelectionDecodeError> {
            if encoded.len() < 16 {
                return Err(PsiOptimizationSelectionDecodeError::Truncated);
            }
            if &encoded[..8] != ENCODING_MAGIC {
                return Err(PsiOptimizationSelectionDecodeError::WrongMagic);
            }
            let version =
                u32::from_le_bytes(encoded[8..12].try_into().expect("fixed version width"));
            if version != ENCODING_VERSION {
                return Err(PsiOptimizationSelectionDecodeError::UnsupportedVersion(
                    version,
                ));
            }
            let count = u32::from_le_bytes(encoded[12..16].try_into().expect("fixed count width"));
            let count = usize::try_from(count)
                .map_err(|_| PsiOptimizationSelectionDecodeError::Truncated)?;
            let expected = 16usize
                .checked_add(count)
                .ok_or(PsiOptimizationSelectionDecodeError::Truncated)?;
            if encoded.len() < expected {
                return Err(PsiOptimizationSelectionDecodeError::Truncated);
            }
            if encoded.len() > expected {
                return Err(PsiOptimizationSelectionDecodeError::TrailingBytes);
            }

            let mut previous_tag = 0u8;
            let mut result = Self::default();
            for (selection_index, &tag) in encoded[16..].iter().enumerate() {
                let optimization = PsiOptimization::from_tag(tag)?;
                if tag == previous_tag {
                    return Err(PsiOptimizationSelectionDecodeError::Duplicate(optimization));
                }
                if tag < previous_tag {
                    return Err(PsiOptimizationSelectionDecodeError::NonCanonicalOrder);
                }
                previous_tag = tag;
                result.mask |= optimization.bit();
                result.selected[selection_index] = optimization;
            }
            result.len = count as u8;
            Ok(result)
        }

        pub fn identity(&self) -> PsiOptimizationSelectionIdentity {
            let (encoded, len) = self.encode_inline();
            let mut digest = ::wire::digest_encoder::DomainDigestEncoder::new(IDENTITY_DOMAIN);
            digest.bytes(&encoded[..len]);
            PsiOptimizationSelectionIdentity(digest.finish())
        }
    }

    #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub struct PsiOptimizationSelectionIdentity([u8; 32]);

    impl PsiOptimizationSelectionIdentity {
        pub const fn from_bytes(bytes: [u8; 32]) -> Self {
            Self(bytes)
        }

        pub const fn bytes(self) -> [u8; 32] {
            self.0
        }
    }

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub struct DuplicatePsiOptimization(pub PsiOptimization);

    impl fmt::Display for DuplicatePsiOptimization {
        fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(formatter, "duplicate Psi optimization `{}`", self.0.name())
        }
    }

    impl std::error::Error for DuplicatePsiOptimization {}

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub enum PsiOptimizationSelectionDecodeError {
        Truncated,
        WrongMagic,
        UnsupportedVersion(u32),
        UnknownTag(u8),
        Duplicate(PsiOptimization),
        NonCanonicalOrder,
        TrailingBytes,
    }

    impl fmt::Display for PsiOptimizationSelectionDecodeError {
        fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(formatter, "invalid Psi optimization selection: {self:?}")
        }
    }

    impl std::error::Error for PsiOptimizationSelectionDecodeError {}

    #[cfg(test)]
    mod tests {
        use super::{
            DuplicatePsiOptimization, PsiOptimization, PsiOptimizationSelectionDecodeError,
            PsiOptimizationSelections,
        };

        #[test]
        fn vocabulary_declares_stable_contiguous_tags() {
            for (index, optimization) in PsiOptimization::ALL.into_iter().enumerate() {
                assert_eq!(usize::from(optimization as u8), index + 1);
            }
        }

        #[test]
        fn selections_round_trip_and_empty_is_canonical() {
            for selections in [
                PsiOptimizationSelections::default(),
                PsiOptimizationSelections::new([
                    PsiOptimization::ProofCheckElision,
                    PsiOptimization::ControlFlowCleanup,
                ])
                .unwrap(),
            ] {
                let encoded = selections.encode();
                assert_eq!(
                    PsiOptimizationSelections::decode(&encoded).unwrap(),
                    selections
                );
                assert_eq!(
                    PsiOptimizationSelections::decode(&encoded)
                        .unwrap()
                        .identity(),
                    selections.identity()
                );
            }
        }

        #[test]
        fn duplicate_noncanonical_unknown_and_trailing_inputs_reject() {
            assert_eq!(
                PsiOptimizationSelections::new([
                    PsiOptimization::CopyPropagation,
                    PsiOptimization::CopyPropagation,
                ]),
                Err(DuplicatePsiOptimization(PsiOptimization::CopyPropagation))
            );

            let mut reversed = PsiOptimizationSelections::new([
                PsiOptimization::ControlFlowCleanup,
                PsiOptimization::CopyPropagation,
            ])
            .unwrap()
            .encode();
            reversed[16..].reverse();
            assert_eq!(
                PsiOptimizationSelections::decode(&reversed),
                Err(PsiOptimizationSelectionDecodeError::NonCanonicalOrder)
            );

            let mut unknown = PsiOptimizationSelections::default().encode();
            unknown[12..16].copy_from_slice(&1_u32.to_le_bytes());
            unknown.push(255);
            assert_eq!(
                PsiOptimizationSelections::decode(&unknown),
                Err(PsiOptimizationSelectionDecodeError::UnknownTag(255))
            );

            let mut trailing = PsiOptimizationSelections::default().encode();
            trailing.push(0);
            assert_eq!(
                PsiOptimizationSelections::decode(&trailing),
                Err(PsiOptimizationSelectionDecodeError::TrailingBytes)
            );

            let all = PsiOptimizationSelections::new(PsiOptimization::ALL).unwrap();
            let mut ten_tags = all.encode();
            ten_tags[12..16].copy_from_slice(&10_u32.to_le_bytes());
            ten_tags.push(PsiOptimization::LoopInvariantScalarMotion as u8);
            assert_eq!(
                PsiOptimizationSelections::decode(&ten_tags),
                Err(PsiOptimizationSelectionDecodeError::Duplicate(
                    PsiOptimization::LoopInvariantScalarMotion
                ))
            );
        }
    }
}

pub use optimization_selections::{
    DuplicatePsiOptimization, PsiOptimization, PsiOptimizationSelectionDecodeError,
    PsiOptimizationSelectionIdentity, PsiOptimizationSelections,
};
