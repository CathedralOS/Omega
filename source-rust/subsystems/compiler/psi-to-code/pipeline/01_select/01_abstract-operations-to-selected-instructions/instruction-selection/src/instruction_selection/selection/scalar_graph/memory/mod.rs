// We select scalar instructions that touch hardware registers, atomic cells,
// accessor-governed memory locations, and hosted byte output boundaries.
//
// Each submodule owns one instruction family (`accessor_scalar_access`,
// `atomic_access` + `atomic_form`, `byte_output`, `register_access`) and
// returns `Ok(false)` when the legalized row does not belong to it so the
// main loop in `scalar_graph.rs` can dispatch sequentially. Address-bearing
// accesses reuse `structural::runtime_address` for pointer-slot chasing and
// runtime index scaling, then emit target-constrained `SelectedInstructionKind`
// nodes along with memory-access footprints or boundary settlements.

// Ordinary structural field reads/writes, array indexing, and byte-view
// operations live under `selection::structural/`, not here. We only keep
// operations whose lowering requires hardware-level access forms, atomic
// ordering/width validation, or boundary settlement slots.

pub(crate) mod accessor_scalar_access;
pub(crate) mod atomic_access;
pub(crate) mod atomic_form;
pub(crate) mod byte_output;
pub(crate) mod register_access;
