// This module lowers storage-touching abstract operations inside the target
// control-flow graph into `TargetUnitOperation` rows while keeping each basic
// block's `LiveDefinitions<'_>` synchronized with storage homes, view descriptors,
// observed lengths, and reference custody. Every submodule validates its input
// places against `PreparedFunctionSignature`, `StructuralTypeLookup`, and live
// ownership state before emitting a target operation and recording Psi
// provenance.
//
// Responsibilities are split by storage kind: `records`, `aggregate_results`,
// and `primitive_storage` establish and read structural and primitive homes;
// `borrowed_windows` and `leaf_copy` move, store, and copy through borrowed
// projections while relocating reference leaves; `byte_write`,
// `byte_concatenation`, and `element_view_write` handle sequence and view
// mutations; `observations` lowers scalar arithmetic, comparisons, and sequence
// reads/subslice views; `atomic_access` lowers atomic cells and fences; and
// `access_lifecycles` and `aggregate_borrows` track affine/linear transitions
// and borrow edges.

// This module stops at target-unit operation selection and live-state tracking.
// It consumes already-resolved structural layouts and ABI signatures, and does
// not assign stack slots, registers, or machine instructions; those belong to
// downstream frame layout and instruction emission.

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
