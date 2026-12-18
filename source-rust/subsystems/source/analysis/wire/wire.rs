// Versioned binary codec (`OMANALY\0`, v1) for analysis reports, independent of Psi serialization.
// Each encoded report consists of a magic/version header, two sorted and
// deduplicated interning tables (UTF-8 strings and `(kind, id, name)`
// identities referenced by `u32` ordinals), the report's target, `Config`, and
// summary counts, and a sequence of length-prefixed finding frames in display
// order. Both `encode` and `decode` share the enum tag tables and `validate`
// checks below so malformed configs, zero IDs, impossible allocation states,
// and overlapping padding fields are rejected symmetrically.

// Scope boundary: we deliberately refuse unknown wire versions, unknown rule
// tags, unsorted or duplicate intern tables, and trailing bytes rather than
// skipping over them. String expansion into the owned `Report` is capped by
// `TEXT_LIMIT` so a small payload cannot amplify a single interned string into
// gigabytes of memory.

// Provenance: the byte-level wire specification lives in `wire.md`; round-trip,
// layout pinning, truncation, and negative-validation tests live in
// `wire/tests.rs`.

use super::model::*;

mod decode;
mod encode;
#[cfg(test)]
mod tests;

pub use decode::decode;
pub use encode::encode;

// @Volatile: magic, version, subject kind tags, and `tags!` values below must
// stay in sync with `wire.md`, `encode.rs`, and `decode.rs`.
const MAGIC: &[u8; 8] = b"OMANALY\0";
const VERSION: u32 = 1;
const RECORD: u8 = 1;
const MACHINE: u8 = 2;

// :WireTextLimit — cap total text copied from interned strings into the owned
// `Report`. Without this bound, a small input can repeat one long string index
// billions of times. Both `encode` and `decode` enforce the same ceiling.
const TEXT_LIMIT: usize = 64 * 1024 * 1024;
type Identity<'a> = (u8, u64, &'a str);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WireError {
    WrongMagic,
    UnsupportedVersion(u32),
    Truncated,
    LengthOverflow,
    InvalidTable,
    InvalidReference,
    InvalidTag(u8),
    UnknownRule(u8),
    InvalidLength,
    InvalidConfig,
    InvalidEvidence,
}
::wire::invalid_error_display!(WireError, "analysis report");
::wire::truncated_from_adapter!(WireError);
::wire::take_error_from_adapter!(WireError);

macro_rules! tags {
    ($name:ident, $($variant:ident = $tag:literal),+) => {
        impl $name {
            fn tag(self) -> u8 {
                match self { $(Self::$variant => $tag,)+ }
            }

            fn from_tag(tag: u8) -> Result<Self, WireError> {
                match tag {
                    $($tag => Ok(Self::$variant),)+
                    _ => Err(WireError::InvalidTag(tag)),
                }
            }
        }
    };
}
tags!(Confidence, Established = 1, Opportunity = 2, Heuristic = 3);
tags!(Rule, Padding = 1, Sparse = 2, Allocation = 3);
impl Rule {
    fn subject_kind(self) -> u8 {
        match self {
            Self::Padding => RECORD,
            Self::Sparse | Self::Allocation => MACHINE,
        }
    }
}
tags!(
    Lifetime,
    Call = 1,
    Activation = 2,
    Unknown = 3,
    Iteration = 4,
    Carried = 5
);
tags!(
    AllocationKind,
    Activation = 1,
    Bump = 2,
    CollectionGrowth = 3,
    VirtualMemory = 4
);

fn validate(finding: &Finding, config: &Config) -> Result<(), WireError> {
    if !finding.rule().selected(config) {
        return Err(WireError::InvalidConfig);
    }
    let valid = match &finding.evidence {
        Evidence::Padding(padding) => valid_padding(padding),
        Evidence::Sparse(sparse) => {
            sparse.cycle != 0
                && sparse.element != 0
                && !sparse.fields.is_empty()
                && (1..sparse.element_size).contains(&sparse.accessed_bytes)
        }
        Evidence::Allocation(allocation) => valid_allocation(allocation),
    };
    if !valid
        || finding.subject_id == 0
        || finding
            .location
            .as_ref()
            .is_some_and(|location| location.line == 0 || location.column == 0)
    {
        return Err(WireError::InvalidEvidence);
    }
    Ok(())
}

// Cross-field invariants for `Allocation`:
// - Library allocations (`!= Activation`) have no static `bound`, always name
//   the library callee in `via`, and only carry `Unknown` or `Carried` lifetime.
// - `Activation` claims always have a non-zero `bound >= requested`; `Call`
//   requires `via` (the callee), `Activation`/`Iteration` are direct so `via`
//   must be `None`, and `Carried` is impossible for stack activations.
fn valid_allocation(row: &Allocation) -> bool {
    if row.cycle == 0
        || row.block == 0
        || row.operation == 0
        || row.requested == Some(0)
        || row.max_visits == Some(0)
    {
        return false;
    }
    if row.kind != AllocationKind::Activation {
        return row.bound.is_none()
            && row.via.is_some()
            && matches!(row.lifetime, Lifetime::Unknown | Lifetime::Carried);
    }
    let Some(bound) = row.bound else { return false };
    bound != 0
        && row.requested.is_none_or(|size| size <= bound)
        && match row.lifetime {
            Lifetime::Call => row.via.is_some(),
            Lifetime::Activation | Lifetime::Iteration => row.via.is_none(),
            Lifetime::Unknown => true,
            Lifetime::Carried => false,
        }
}

fn valid_padding(padding: &Padding) -> bool {
    let mut seen = vec![false; padding.fields.len()];
    let mut end = 0;
    let mut storage = 0;
    for field in &padding.fields {
        let Some(next) = field.offset.checked_add(field.size) else {
            return false;
        };
        if field.alignment == 0 || field.offset < end || next > padding.size {
            return false;
        }
        storage += field.size; // Nonoverlapping fields fit in the record.
        end = next;
    }
    for &index in &padding.order {
        let Some(slot) = seen.get_mut(index as usize) else {
            return false;
        };
        if *slot {
            return false;
        }
        *slot = true;
    }
    padding.alignment != 0
        && (storage..padding.size).contains(&padding.alternative)
        && padding.storage == storage
        && padding.interior == end - storage
        && padding.trailing == padding.size - end
        && padding.fields.len() == padding.order.len()
}
