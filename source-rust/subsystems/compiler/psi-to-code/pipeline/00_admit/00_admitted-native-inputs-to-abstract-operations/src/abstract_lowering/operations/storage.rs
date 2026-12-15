/*
  Structural, primitive-place, borrowed-window, and atomic operation lowering
  from Terminal Psi into `AbstractOperation` rows.

  Lowers record, case, and scalar-array establishments, structural scalar field
  reads and stores, leaf copies, primitive local storage and projections,
  borrowed byte/element window slices, and sequentially consistent atomic memory
  operations.
*/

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
