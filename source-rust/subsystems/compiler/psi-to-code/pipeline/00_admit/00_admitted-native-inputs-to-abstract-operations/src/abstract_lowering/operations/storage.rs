// Mechanism:
// This module groups the structural, primitive-place, borrowed-window, and
// atomic storage lowerers that turn Terminal Psi storage `OperationKind`s into
// `AbstractOperation` rows: atomic memory events and coherence edges
// (`atomic_events`), borrowed-window field moves and stores
// (`borrowed_windows`), primitive path leaf-type queries
// (`primitive_projection`), primitive local storage (`primitive_storage`),
// record/case/array/literal establishments (`structural_establishment`), leaf
// copies (`structural_leaf_copy`), and scalar field reads/stores
// (`structural_scalar_fields`). We also share `unique_row` here so submodules
// fail closed whenever a lookup finds zero or multiple matching declarations.

use super::{LoweredAffineLocal, StructuralLiteral, structural_result};

fn unique_row<T>(
    rows: impl IntoIterator<Item = T>,
    mut accepts: impl FnMut(&T) -> bool,
) -> Option<T> {
    let mut matches = rows.into_iter().filter(|row| accepts(row));
    let row = matches.next()?;
    matches.next().is_none().then_some(row)
}
pub(crate) mod atomic_events;

pub(crate) mod borrowed_windows;

pub(crate) mod primitive_projection;

pub(crate) mod primitive_storage;

pub(crate) mod structural_establishment;

pub(crate) mod structural_leaf_copy;

pub(crate) mod structural_scalar_fields;
