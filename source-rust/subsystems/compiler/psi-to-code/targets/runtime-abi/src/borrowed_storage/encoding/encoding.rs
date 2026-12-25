// We seal a roster of `NativeBorrowedStorageLayout`s into an immutable,
// `Arc`-shared `NativeBorrowedStorageLayouts` paired with its canonical
// little-endian wire bytes and a 32-byte BLAKE3 identity digest.
//
// When every discriminator in the roster uses a 4-byte tag we emit the `v1`
// domain header (`ORDINARY`) and omit per-discriminator widths; if any
// discriminator has `tag_byte_size != 4` we switch to `v2`
// (`EXPLICIT_TAG_WIDTHS`) and write each width explicitly. Equality compares
// `Arc` pointers first, then the precomputed digest and canonical bytes.

// Sealing binds geometry only: it grants neither access nor ownership of the
// underlying storage, and it refuses unreadable arena spans, missing rows,
// duplicate paths/tags, unclosed scalar types, or out-of-bounds extents rather
// than silently omitting them. Wire decoding lives in `decoding.rs`.

use super::*;
use semantic_vocabulary::{
    identity_encoding::{encode_integer_type, encode_scalar_type},
    structural_path_encoding::encode_canonical_structural_path_segment,
};
use std::cmp::Ordering;
use std::sync::{Arc, OnceLock};

mod decoding;

const ORDINARY: &[u8; 33] = b"omega.native-borrowed-storage.v1\0";
const EXPLICIT_TAG_WIDTHS: &[u8; 33] = b"omega.native-borrowed-storage.v2\0";

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BorrowedStorageEncodingError {
    pub layout: usize, // Zero-based index of the offending layout in the roster (0 for roster-level errors).
    pub reason: &'static str, // Static diagnostic describing the violated invariant.
}

impl core::fmt::Display for BorrowedStorageEncodingError {
    fn fmt(&self, formatter: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(
            formatter,
            "borrowed storage layout {}: {}",
            self.layout, self.reason
        )
    }
}

impl std::error::Error for BorrowedStorageEncodingError {}

/// A checked, immutable roster, shared by current native forms. Its encoding
/// binds geometry only: it grants neither access nor ownership of the storage.
#[derive(Debug, Clone)]
pub struct NativeBorrowedStorageLayouts(Arc<SealedLayouts>);

#[derive(Debug)]
struct SealedLayouts {
    layouts: Vec<NativeBorrowedStorageLayout>,
    canonical: Vec<u8>, // Domain-separated canonical little-endian encoding of `layouts`.
    identity: [u8; 32], // BLAKE3 digest of `canonical`.
}

impl NativeBorrowedStorageLayouts {
    /// Refuses unreadable arena coordinates and missing discriminator rows
    /// instead of encoding them as an absent field or case.
    pub fn seal(
        layouts: Vec<NativeBorrowedStorageLayout>,
    ) -> Result<Self, BorrowedStorageEncodingError> {
        // Fast path: if layouts arrive in strictly increasing `structural_type`
        // order, they are guaranteed unique without allocating a sort buffer.
        if layouts.len() > 1
            && !layouts
                .windows(2)
                .all(|pair| pair[0].structural_type < pair[1].structural_type)
        {
            let mut identities: Vec<_> = layouts
                .iter()
                .enumerate()
                .map(|(layout_index, layout)| (layout.structural_type, layout_index))
                .collect();
            identities.sort_unstable();
            if let Some(duplicate) = identities.windows(2).find(|pair| pair[0].0 == pair[1].0) {
                return Err(BorrowedStorageEncodingError {
                    layout: duplicate[1].1,
                    reason: "duplicate structural type",
                });
            }
        }
        let explicit_widths = layouts
            .iter()
            .flat_map(|layout| layout.discriminators())
            .any(|row| row.tag_byte_size != 4);
        let mut canonical =
            Vec::with_capacity(ORDINARY.len() + 8 + layouts.len().saturating_mul(38));
        canonical.extend_from_slice(if explicit_widths {
            EXPLICIT_TAG_WIDTHS
        } else {
            ORDINARY
        });
        count(&mut canonical, layouts.len());
        for (layout_index, layout) in layouts.iter().enumerate() {
            encode_layout(&mut canonical, layout, explicit_widths).map_err(|reason| {
                BorrowedStorageEncodingError {
                    layout: layout_index,
                    reason,
                }
            })?;
        }
        let identity = wire::crypto::blake3::hash(&canonical).into();
        Ok(Self(Arc::new(SealedLayouts {
            layouts,
            canonical,
            identity,
        })))
    }

    pub fn layouts(&self) -> &[NativeBorrowedStorageLayout] {
        &self.0.layouts
    }

    pub fn canonical_bytes(&self) -> &[u8] {
        &self.0.canonical
    }

    /// Computed once from the complete, domain-separated canonical roster.
    pub fn identity_bytes(&self) -> [u8; 32] {
        self.0.identity
    }

    /// Decodes a foreign roster and checks its complete canonical encoding.
    pub fn decode(bytes: &[u8]) -> Result<Self, BorrowedStorageEncodingError> {
        decoding::decode(bytes)
    }
}

impl Default for NativeBorrowedStorageLayouts {
    fn default() -> Self {
        static EMPTY: OnceLock<Arc<SealedLayouts>> = OnceLock::new();
        let sealed = EMPTY.get_or_init(|| {
            Self::seal(Vec::new())
                .expect("the empty layout roster is readable")
                .0
        });
        Self(Arc::clone(sealed))
    }
}

impl PartialEq for NativeBorrowedStorageLayouts {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
            || (self.0.identity == other.0.identity
                && self.canonical_bytes() == other.canonical_bytes())
    }
}

impl Eq for NativeBorrowedStorageLayouts {}

impl core::ops::Deref for NativeBorrowedStorageLayouts {
    type Target = [NativeBorrowedStorageLayout];

    fn deref(&self) -> &Self::Target {
        self.layouts()
    }
}

fn count(bytes: &mut Vec<u8>, length: usize) {
    // Rust's supported address spaces fit the wire's unsigned 64-bit length.
    bytes.extend_from_slice(&(length as u64).to_le_bytes());
}

fn rows<T: Default>(arena: &Arena<T>, span: HandleSpan<T>) -> Result<&[T], &'static str> {
    arena.span(span).ok_or("unreadable arena span")
}

fn path(
    bytes: &mut Vec<u8>,
    layout: &NativeBorrowedStorageLayout,
    span: HandleSpan<NativeStoragePathStep>,
    repetitions: HandleSpan<NativeStorageRepetition>,
    byte_offset: u32,
    byte_size: u64,
) -> Result<(), &'static str> {
    let path = rows(&layout.paths, span)?;
    count(bytes, path.len());
    for step in path {
        encode_canonical_structural_path_segment(bytes, step.0);
    }
    let repetitions = rows(&layout.repetitions, repetitions)?;
    if repetitions
        .windows(2)
        .any(|pair| pair[0].path_position >= pair[1].path_position)
    {
        return Err("repeated or unordered array dimensions");
    }
    count(bytes, repetitions.len());
    for repetition in repetitions {
        if !matches!(
            path.get(repetition.path_position),
            Some(NativeStoragePathStep(
                CanonicalStructuralPathSegment::FixedIndex(_)
            ))
        ) {
            return Err("repetition does not name an array path segment");
        }
        count(bytes, repetition.path_position);
        bytes.extend_from_slice(&repetition.length.to_le_bytes());
        bytes.extend_from_slice(&repetition.byte_stride.to_le_bytes());
    }
    // An empty array dimension has no addressable element, even when its element
    // type describes fields at nonzero offsets.
    if repetitions.iter().all(|dimension| dimension.length != 0) {
        let end =
            repetitions
                .iter()
                .try_fold(u64::from(byte_offset) + byte_size, |end, dimension| {
                    let displacement =
                        (dimension.length - 1).checked_mul(u64::from(dimension.byte_stride))?;
                    end.checked_add(displacement)
                });
        if end.is_none_or(|end| end > u64::from(layout.byte_size)) {
            return Err("storage row exceeds the root layout extent");
        }
    }
    Ok(())
}

fn scalar(bytes: &mut Vec<u8>, scalar: ScalarType) -> Result<(), &'static str> {
    semantic_vocabulary::ClosedScalarType::try_from(scalar).map_err(|_| "unclosed scalar type")?;
    encode_scalar_type(bytes, scalar, Vec::push, encode_integer_type);
    Ok(())
}

fn stored_scalar_size(scalar: ScalarType) -> Result<u64, &'static str> {
    let closed = semantic_vocabulary::ClosedScalarType::try_from(scalar)
        .map_err(|_| "unclosed scalar type")?;
    if let semantic_vocabulary::ClosedScalarType::Integer(integer) = closed {
        return Ok(u64::from(integer.bits().div_ceil(8)));
    }
    crate::ScalarStorageCodec::from_closed_scalar(closed)
        .map(|codec| u64::from(codec.byte_size()))
        .ok_or("stored scalar has no native width")
}

// Verify all path spans are distinct: scan once in place when already sorted,
// falling back to allocating and sorting only if paths arrive out of order.
fn unique_paths(
    layout: &NativeBorrowedStorageLayout,
    spans: impl Iterator<Item = HandleSpan<NativeStoragePathStep>> + Clone,
) -> Result<(), &'static str> {
    let mut count = 0usize;
    let mut previous_path: Option<&[NativeStoragePathStep]> = None;
    let mut strictly_increasing = true;
    let mut has_adjacent_duplicate = false;
    for span in spans.clone() {
        let current_path = rows(&layout.paths, span)?;
        count += 1;
        if let Some(previous) = previous_path {
            match previous.cmp(current_path) {
                Ordering::Less => {}
                Ordering::Equal => {
                    has_adjacent_duplicate = true;
                    strictly_increasing = false;
                }
                Ordering::Greater => {
                    strictly_increasing = false;
                }
            }
        }
        previous_path = Some(current_path);
    }
    if count <= 1 || strictly_increasing {
        return Ok(());
    }
    if has_adjacent_duplicate {
        return Err("duplicate storage path");
    }
    let mut paths = Vec::with_capacity(count);
    for span in spans {
        paths.push(rows(&layout.paths, span)?);
    }
    paths.sort_unstable();
    if paths.windows(2).any(|pair| pair[0] == pair[1]) {
        return Err("duplicate storage path");
    }
    Ok(())
}

fn encode_layout(
    bytes: &mut Vec<u8>,
    layout: &NativeBorrowedStorageLayout,
    explicit_widths: bool,
) -> Result<(), &'static str> {
    if !layout.alignment.is_power_of_two() {
        return Err("storage layout alignment must be a positive power of two");
    }
    bytes.extend_from_slice(&layout.structural_type.get().to_le_bytes());
    bytes.extend_from_slice(&layout.byte_size.to_le_bytes());
    bytes.extend_from_slice(&layout.alignment.to_le_bytes());
    let fields = rows(&layout.storage, layout.fields)?;
    unique_paths(layout, fields.iter().map(|field| field.path))?;
    count(bytes, fields.len());
    for field in fields {
        path(
            bytes,
            layout,
            field.path,
            field.repetitions,
            field.byte_offset,
            stored_scalar_size(field.stored_scalar)?,
        )?;
        bytes.extend_from_slice(&field.byte_offset.to_le_bytes());
        scalar(bytes, field.logical_scalar)?;
        scalar(bytes, field.stored_scalar)?;
    }
    let discriminators = rows(&layout.discriminator_storage, layout.discriminators)?;
    count(bytes, discriminators.len());
    for slot in discriminators {
        let discriminator = slot.0.as_ref().ok_or("missing discriminator row")?;
        let width = usize::from(discriminator.tag_byte_size);
        if !(1..=8).contains(&width) {
            return Err("invalid discriminator width");
        }
        path(
            bytes,
            layout,
            discriminator.path,
            discriminator.repetitions,
            discriminator.byte_offset,
            u64::from(discriminator.tag_byte_size),
        )?;
        bytes.extend_from_slice(&discriminator.structural_type.get().to_le_bytes());
        bytes.extend_from_slice(&discriminator.byte_offset.to_le_bytes());
        if explicit_widths {
            bytes.push(discriminator.tag_byte_size);
        }
        let cases = rows(&layout.cases, discriminator.cases)?;
        if cases.len() > 1 {
            let mut previous_case: Option<StructuralCaseId> = None;
            let mut cases_strictly_increasing = true;
            let mut has_adjacent_duplicate_case = false;
            let mut previous_tag: Option<u64> = None;
            let mut tags_strictly_increasing = true;
            let mut has_adjacent_duplicate_tag = false;
            for case_slot in cases {
                let mapping = case_slot.0.ok_or("missing discriminator case row")?;
                if let Some(previous) = previous_case {
                    match previous.cmp(&mapping.case) {
                        Ordering::Less => {}
                        Ordering::Equal => {
                            has_adjacent_duplicate_case = true;
                            cases_strictly_increasing = false;
                        }
                        Ordering::Greater => {
                            cases_strictly_increasing = false;
                        }
                    }
                }
                previous_case = Some(mapping.case);
                if let Some(previous) = previous_tag {
                    match previous.cmp(&mapping.native_tag) {
                        Ordering::Less => {}
                        Ordering::Equal => {
                            has_adjacent_duplicate_tag = true;
                            tags_strictly_increasing = false;
                        }
                        Ordering::Greater => {
                            tags_strictly_increasing = false;
                        }
                    }
                }
                previous_tag = Some(mapping.native_tag);
            }
            if !cases_strictly_increasing {
                if has_adjacent_duplicate_case {
                    return Err("duplicate discriminator case");
                }
                let mut case_ids: Vec<StructuralCaseId> = cases
                    .iter()
                    .filter_map(|case_slot| case_slot.0.map(|mapping| mapping.case))
                    .collect();
                case_ids.sort_unstable();
                if case_ids.windows(2).any(|pair| pair[0] == pair[1]) {
                    return Err("duplicate discriminator case");
                }
            }
            if !tags_strictly_increasing {
                if has_adjacent_duplicate_tag {
                    return Err("duplicate native discriminator tag");
                }
                let mut native_tags: Vec<u64> = cases
                    .iter()
                    .filter_map(|case_slot| case_slot.0.map(|mapping| mapping.native_tag))
                    .collect();
                native_tags.sort_unstable();
                if native_tags.windows(2).any(|pair| pair[0] == pair[1]) {
                    return Err("duplicate native discriminator tag");
                }
            }
        }
        count(bytes, cases.len());
        for slot in cases {
            let case = slot.0.as_ref().ok_or("missing discriminator case row")?;
            bytes.extend_from_slice(&case.case.get().to_le_bytes());
            // Guard the shift because `u64 >> 64` overflows when `width == 8`.
            if width < 8 && case.native_tag >> (width * 8) != 0 {
                return Err("discriminator tag exceeds its storage width");
            }
            bytes.extend_from_slice(&case.native_tag.to_le_bytes()[..width]);
        }
    }
    if discriminators.len() > 1 {
        unique_paths(
            layout,
            discriminators
                .iter()
                .filter_map(|slot| slot.0.as_ref().map(|discriminator| discriminator.path)),
        )?;
    }
    let regions = rows(&layout.opaque_storage, layout.opaque_regions)?;
    unique_paths(layout, regions.iter().map(|region| region.path))?;
    count(bytes, regions.len());
    for region in regions {
        path(
            bytes,
            layout,
            region.path,
            region.repetitions,
            region.byte_offset,
            u64::from(region.byte_size),
        )?;
        bytes.extend_from_slice(&region.byte_offset.to_le_bytes());
        bytes.extend_from_slice(&region.byte_size.to_le_bytes());
    }
    Ok(())
}

#[cfg(test)]
mod tests;
