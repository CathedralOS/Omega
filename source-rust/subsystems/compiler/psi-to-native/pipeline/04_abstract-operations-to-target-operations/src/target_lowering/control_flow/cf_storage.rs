/*
  Aggregate record/result homes (`aggregate_results`, `records`), primitive
  local storage (`primitive_storage`), field/index observations (`observations`),
  byte/element writes (`byte_write`, `element_view_write`), borrowed windows
  (`borrowed_windows`), access lifecycles (`access_lifecycles`), and atomic
  accesses (`atomic_access`) inside the common target control-flow graph.

  Tracks dominating structural homes, scalar field projections, mutable slice
  writes, and affine/linear lifecycle transitions across basic blocks.
*/

use super::*;
pub(crate) mod access_lifecycles;

pub(crate) mod aggregate_borrows;

pub(crate) mod aggregate_results;

pub(crate) mod atomic_access;

pub(crate) mod borrowed_windows;

pub(crate) mod byte_concatenation;

pub(crate) mod byte_write;

pub(crate) mod element_view_write;

pub(crate) mod leaf_copy;

pub(crate) mod observations;

pub(crate) mod primitive_storage;

pub(crate) mod records;
