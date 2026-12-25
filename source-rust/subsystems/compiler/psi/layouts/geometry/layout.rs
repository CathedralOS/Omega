#![deny(clippy::wildcard_enum_match_arm)]
// We define the target-neutral storage geometry records, layout-plan reports,
// bit-level materialization validators, and precomputed layout property flags shared
// across source checking, Psi publication, and native planning:
// - `geometry`: `StorageGeometry`, `ConventionalSumGeometry`, discriminant encodings,
//   and endian-aware tag image read/write helpers.
// - `packing`: offset and extent packing for conventional records, tagged sums, and
//   zero-sentinel two-case sums.
// - `tagged`: validation and projection of authored tagged-sum layouts where cases
//   carry arbitrary wire tags and share payload bytes only across exclusive cases.
// - `overlay`: physical half-open bit-interval overlap checks for explicit overlay groups.
// - `properties`: `LayoutPropertyFlags` (`TYF_NO_PADDING`, `TYF_ALL_BITS_VALID`,
//   `TYF_HAS_BORROWED_STORAGE`) and `LayoutSummary` combinators for O(1) byte-view
//   and recast admission.
// - `layout_reports`: normalized plan reports, deterministic placement sort keys,
//   replay-equivalence predicates, and FNV-1a fingerprints.
// - `materialization_records`: field-identity indexing (`field_identities`), scalar
//   and aggregate field schemas/values (`field_values`), and bit-fragment window
//   validation (`scalar_fragments`).
// - `private_callback_placements` and `target_facts` (inline below): whole-pointer
//   and split-bit private callback slot validation/composition and target profile facts.
//
// We intentionally stop at geometry math, bit-window validation, and report
// fingerprinting over caller-supplied sizes, alignments, and target facts. Resolving
// Omega type declarations, evaluating layout policies, and emitting machine code
// belong to downstream stages.
#![forbid(unsafe_code)]

macro_rules! numbered_constructor {
    ($(#[$attribute:meta])* $name:ident(field $(, $argument:ident : $type:ty)* $(,)?) -> $base:ident) => {
        $(#[$attribute])*
        pub fn $name(
            field: impl Into<std::sync::Arc<str>>,
            member_identity: u64,
            $($argument: $type),*
        ) -> Result<Self, MaterializationDiagnostic> {
            let mut value = Self::$base(field, $($argument),*)?;
            value.member_identity = Some(member_identity);
            Ok(value)
        }
    };
}

mod geometry;
pub mod overlay;
pub mod packing;
pub mod properties;
pub mod tagged;
pub use properties::{
    LayoutPropertyFlags, LayoutSummary, TYF_ALL_BITS_VALID, TYF_HAS_BORROWED_STORAGE,
    TYF_NO_PADDING,
};

mod layout_reports;
mod materialization_records;

/// The byte order the materializer uses when it reads or writes a field.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ByteOrder {
    LittleEndian,
    BigEndian,
}

mod private_callback_placements {
    use crate::{LayoutPlacementReport, validate_fragment};

    /// One pointer fragment written by a callback or post-handoff helper.
    pub fn private_address_fragment(
        placement: LayoutPlacementReport,
        materialization_len: usize,
    ) -> Option<crate::ScalarFragment> {
        let (container_byte_offset, container, destination, source, width) = match placement {
            LayoutPlacementReport::At { offset } => (offset, 64, 0, 0, 64),
            LayoutPlacementReport::Bits {
                container,
                container_width,
                destination_lsb,
                source_lsb,
                width,
            } => (
                container,
                container_width,
                destination_lsb,
                source_lsb,
                width,
            ),
        };
        let fragment = crate::ScalarFragment {
            container_byte_offset,
            container_width_bits: u16::try_from(container).ok()?,
            destination_lsb: u16::try_from(destination).ok()?,
            source_lsb: u16::try_from(source).ok()?,
            width: u16::try_from(width).ok()?,
        };
        validate_fragment(
            materialization_len,
            "private address",
            container_byte_offset,
            fragment.container_width_bits,
            fragment.destination_lsb,
            fragment.source_lsb,
            fragment.width,
        )
        .ok()?;
        Some(fragment)
    }

    pub fn validate_private_callback_placements(
        placements: &[LayoutPlacementReport],
        pointer_size: u64,
        pointer_alignment: u64,
        storage_size: u64,
        storage_alignment: u64,
    ) -> Result<Vec<(u64, u64)>, String> {
        if pointer_size == 0
            || pointer_size > 8
            || !pointer_alignment.is_power_of_two()
            || !pointer_size.is_multiple_of(pointer_alignment)
        {
            return Err("private callback source has invalid target pointer geometry".into());
        }
        if !storage_alignment.is_power_of_two() {
            return Err("private callback storage alignment is not a power of two".into());
        }
        let source_bits = pointer_size * 8;
        if let [LayoutPlacementReport::At { offset }] = placements {
            if storage_alignment < pointer_alignment || !offset.is_multiple_of(pointer_alignment) {
                return Err("private callback whole-pointer placement is not aligned".into());
            }
            let end = offset
                .checked_add(pointer_size)
                .filter(|end| *end <= storage_size)
                .ok_or("private callback whole-pointer placement exceeds its storage")?;
            return Ok(vec![(
                offset
                    .checked_mul(8)
                    .ok_or("private callback bit offset overflows")?,
                end.checked_mul(8)
                    .ok_or("private callback bit extent overflows")?,
            )]);
        }
        if placements.is_empty() {
            return Err("private callback slot has no placement".into());
        }
        let storage_size = usize::try_from(storage_size)
            .map_err(|_| "private callback storage exceeds host range")?;
        let mut destinations = Vec::with_capacity(placements.len());
        // Fast path: most split-pointer descriptors list source bits contiguously
        // from 0..source_bits, so we only allocate and sort `sources` if out of order.
        let mut contiguous_covered = 0u64;
        let mut sources_contiguous = true;
        for placement in placements {
            let LayoutPlacementReport::Bits {
                container,
                container_width,
                destination_lsb,
                source_lsb,
                width,
            } = *placement
            else {
                return Err("private callback slots require one whole pointer or a complete set of Bits fragments".into());
            };
            let narrow = |value| {
                u16::try_from(value)
                    .map_err(|_| "private callback fragment exceeds the supported scalar width")
            };
            validate_fragment(
                storage_size,
                "private callback",
                container,
                narrow(container_width)?,
                narrow(destination_lsb)?,
                narrow(source_lsb)?,
                narrow(width)?,
            )
            .map_err(|error| error.to_string())?;
            let source_end = source_lsb
                .checked_add(width)
                .filter(|end| *end <= source_bits)
                .ok_or("private callback fragment exceeds its target pointer width")?;
            let destination_start = container
                .checked_mul(8)
                .and_then(|base| base.checked_add(destination_lsb))
                .ok_or("private callback fragment destination overflows")?;
            let destination_end = destination_start
                .checked_add(width)
                .ok_or("private callback fragment destination overflows")?;
            if sources_contiguous && source_lsb == contiguous_covered {
                contiguous_covered = source_end;
            } else {
                sources_contiguous = false;
            }
            destinations.push((destination_start, destination_end));
        }
        if sources_contiguous {
            if contiguous_covered != source_bits {
                return Err(
                    "private callback fragments do not cover the complete target pointer".into(),
                );
            }
        } else {
            let mut sources = Vec::with_capacity(placements.len());
            for placement in placements {
                if let LayoutPlacementReport::Bits {
                    source_lsb, width, ..
                } = *placement
                {
                    sources.push((source_lsb, source_lsb + width));
                }
            }
            sources.sort_unstable();
            let mut covered = 0;
            for (start, end) in sources {
                if start != covered {
                    return Err(
                        "private callback fragments have missing or overlapping source bits".into(),
                    );
                }
                covered = end;
            }
            if covered != source_bits {
                return Err(
                    "private callback fragments do not cover the complete target pointer".into(),
                );
            }
        }
        if !destinations.is_sorted() {
            destinations.sort_unstable();
        }
        if destinations.windows(2).any(|pair| pair[0].1 > pair[1].0) {
            return Err("private callback fragments overlap in destination storage".into());
        }
        Ok(destinations)
    }

    pub fn compose_private_callback_placements(
        placements: &[LayoutPlacementReport],
        base: u64,
    ) -> Result<Vec<LayoutPlacementReport>, String> {
        placements
            .iter()
            .copied()
            .map(|mut placement| {
                let offset = match &mut placement {
                    LayoutPlacementReport::At { offset } => offset,
                    LayoutPlacementReport::Bits { container, .. } => container,
                };
                *offset = offset
                    .checked_add(base)
                    .ok_or("private callback composed offset overflows")?;
                Ok(placement)
            })
            .collect()
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        fn fragment(
            container: u64,
            container_width: u64,
            source_lsb: u64,
            width: u64,
        ) -> LayoutPlacementReport {
            LayoutPlacementReport::Bits {
                container,
                container_width,
                destination_lsb: 0,
                source_lsb,
                width,
            }
        }

        fn split_gate() -> [LayoutPlacementReport; 3] {
            [
                fragment(0, 16, 0, 16),
                fragment(6, 16, 16, 16),
                fragment(8, 32, 32, 32),
            ]
        }

        #[test]
        fn split_address_leaves_descriptor_fields_outside_changed_ranges() {
            let ranges = validate_private_callback_placements(&split_gate(), 8, 8, 16, 8).unwrap();
            assert_eq!(ranges, [(0, 16), (48, 64), (64, 96)]);
            for (start, end) in [(16, 32), (32, 40), (40, 48), (96, 128)] {
                assert!(
                    ranges
                        .iter()
                        .all(|(written_start, written_end)| *written_end <= start
                            || end <= *written_start)
                );
            }
            let nested = compose_private_callback_placements(&split_gate(), 24).unwrap();
            assert_eq!(
                validate_private_callback_placements(&nested, 8, 8, 40, 8).unwrap(),
                [(192, 208), (240, 256), (256, 288)]
            );
        }

        #[test]
        fn source_coverage_rejects_missing_repeated_and_target_excess_bits() {
            let mut placements = split_gate();
            placements[1] = fragment(6, 16, 17, 15);
            assert!(
                validate_private_callback_placements(&placements, 8, 8, 16, 8)
                    .unwrap_err()
                    .contains("missing or overlapping")
            );
            placements[1] = fragment(6, 16, 0, 16);
            assert!(
                validate_private_callback_placements(&placements, 8, 8, 16, 8)
                    .unwrap_err()
                    .contains("missing or overlapping")
            );
            assert!(
                validate_private_callback_placements(&split_gate(), 4, 4, 16, 8)
                    .unwrap_err()
                    .contains("target pointer width")
            );
        }

        #[test]
        fn container_bounds_and_changed_bit_overlap_are_separate_obligations() {
            let disjoint = [
                LayoutPlacementReport::Bits {
                    container: 0,
                    container_width: 64,
                    destination_lsb: 0,
                    source_lsb: 0,
                    width: 32,
                },
                LayoutPlacementReport::Bits {
                    container: 0,
                    container_width: 64,
                    destination_lsb: 32,
                    source_lsb: 32,
                    width: 32,
                },
            ];
            assert_eq!(
                validate_private_callback_placements(&disjoint, 8, 8, 8, 1).unwrap(),
                [(0, 32), (32, 64)]
            );
            let mut overlap = disjoint;
            overlap[1] = fragment(0, 64, 32, 32);
            assert!(
                validate_private_callback_placements(&overlap, 8, 8, 8, 8)
                    .unwrap_err()
                    .contains("overlap in destination")
            );
            let oversized = [fragment(0, 64, 0, 32)];
            assert!(validate_private_callback_placements(&oversized, 4, 4, 4, 4).is_err());
            assert!(compose_private_callback_placements(&split_gate(), u64::MAX).is_err());
        }

        #[test]
        fn whole_pointer_still_requires_alignment_and_full_extent() {
            assert!(
                validate_private_callback_placements(
                    &[LayoutPlacementReport::At { offset: 6 }],
                    8,
                    8,
                    16,
                    8
                )
                .is_err()
            );
            assert!(
                validate_private_callback_placements(
                    &[LayoutPlacementReport::At { offset: 8 }],
                    8,
                    8,
                    12,
                    8
                )
                .is_err()
            );
            assert!(
                validate_private_callback_placements(
                    &[LayoutPlacementReport::At { offset: 0 }],
                    8,
                    8,
                    8,
                    1
                )
                .is_err()
            );
            assert!(validate_private_callback_placements(&[], 8, 8, 16, 8).is_err());
            assert!(
                validate_private_callback_placements(
                    &[LayoutPlacementReport::At { offset: 0 }],
                    8,
                    8,
                    16,
                    12
                )
                .is_err()
            );
            assert!(validate_private_callback_placements(&split_gate(), 8, 8, 16, 0).is_err());
            assert!(validate_private_callback_placements(&split_gate(), 8, 8, 16, 6).is_err());
            assert!(
                validate_private_callback_placements(
                    &[LayoutPlacementReport::At { offset: 0 }],
                    6,
                    4,
                    16,
                    8
                )
                .is_err()
            );
        }
    }
}
pub use geometry::{
    AggregateGeometryError, ConventionalSumGeometry, StorageGeometry, SumDiscriminantEncoding,
    TagImageError,
};
pub use layout_reports::{
    CONVENTIONAL_RECORD_PATH_DEPTH_LIMIT, ConventionalSumCaseLayoutReport,
    ConventionalSumLayoutReport, ConventionalSumPayloadFieldLayoutReport, LayoutFieldEntryReport,
    LayoutPlacementReport, LayoutPlanReport, NativeLayoutPlanReport,
    PrivateCallbackLayoutDemandReport, conventional_sum_layout_reports_match_for_replay,
    layout_placement_sort_key, layout_plan_reports_match_for_replay,
    normalized_conventional_sum_layout_report_fingerprint,
    normalized_layout_plan_report_fingerprint, normalized_native_layout_plan_report_fingerprint,
};
pub use materialization_records::MaterializationDiagnostic;
pub use materialization_records::field_values::{
    AggregateFieldSchema, AggregateFieldValue, ScalarFieldSchema, ScalarFieldValue,
};
pub use materialization_records::scalar_fragments::{ScalarFragment, validate_fragment};

#[cfg(any(test, feature = "test-support"))]
pub mod test_support {
    use crate::{LayoutFieldEntryReport, LayoutPlacementReport, LayoutPlanReport};

    pub fn layout_field_entry(
        field: &str,
        placement: LayoutPlacementReport,
    ) -> LayoutFieldEntryReport {
        LayoutFieldEntryReport {
            field: field.into(),
            member_identity: None,
            placement,
        }
    }

    pub fn numbered_layout_field_entry(
        field: &str,
        member_identity: u64,
        placement: LayoutPlacementReport,
    ) -> LayoutFieldEntryReport {
        LayoutFieldEntryReport {
            field: field.into(),
            member_identity: Some(member_identity),
            placement,
        }
    }

    pub fn layout_report(
        entries: Vec<LayoutFieldEntryReport>,
        offsets: Option<Vec<u64>>,
        size: Option<u64>,
        align: u64,
    ) -> LayoutPlanReport {
        LayoutPlanReport {
            schema_report_fingerprint: 1,
            entries,
            offsets,
            size,
            align,
        }
    }

    pub fn split_layout() -> LayoutPlanReport {
        LayoutPlanReport {
            schema_report_fingerprint: 1,
            entries: vec![
                layout_field_entry(
                    "address",
                    LayoutPlacementReport::Bits {
                        container: 0,
                        container_width: 16,
                        destination_lsb: 0,
                        source_lsb: 0,
                        width: 16,
                    },
                ),
                layout_field_entry(
                    "address",
                    LayoutPlacementReport::Bits {
                        container: 2,
                        container_width: 16,
                        destination_lsb: 0,
                        source_lsb: 16,
                        width: 16,
                    },
                ),
                layout_field_entry(
                    "address",
                    LayoutPlacementReport::Bits {
                        container: 8,
                        container_width: 64,
                        destination_lsb: 0,
                        source_lsb: 32,
                        width: 32,
                    },
                ),
            ],
            offsets: None,
            size: Some(16),
            align: 1,
        }
    }
}

mod target_facts {
    #[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
    pub struct LayoutTargetFacts {
        pub profile: std::sync::Arc<str>, // Non-empty target profile identifier.
        pub pointer_size: u64,            // Nonzero multiple of `pointer_alignment`.
        pub pointer_alignment: u64,       // Power of two.
        pub case_tag_size: u64,           // Nonzero multiple of `case_tag_alignment`.
        pub case_tag_alignment: u64,      // Power of two.
        pub little_endian: bool,
    }
    impl LayoutTargetFacts {
        pub fn validate(&self) -> Result<(), &'static str> {
            if self.profile.is_empty()
                || self.pointer_size == 0
                || !self.pointer_alignment.is_power_of_two()
                || !self.pointer_size.is_multiple_of(self.pointer_alignment)
                || self.case_tag_size == 0
                || !self.case_tag_alignment.is_power_of_two()
                || !self.case_tag_size.is_multiple_of(self.case_tag_alignment)
            {
                return Err(
                    "layout target facts have no complete immutable representation profile",
                );
            }
            Ok(())
        }
    }
}
pub use target_facts::LayoutTargetFacts;

pub use private_callback_placements::{
    compose_private_callback_placements, private_address_fragment,
    validate_private_callback_placements,
};

pub use materialization_records::{field_identities, field_values, scalar_fragments};
