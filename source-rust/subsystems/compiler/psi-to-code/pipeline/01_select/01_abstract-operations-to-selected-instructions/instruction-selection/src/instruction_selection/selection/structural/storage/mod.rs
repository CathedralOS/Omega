//! Activation claims, local storage slots, run partitions, and native code layouts.

// This module lowers operations that allocate, address, or partition function-local
// storage homes during structural instruction selection. Each submodule owns one
// storage family:
//   - `local_storage`: reserves `Boundary` scratch slots, materializes 8/16-byte
//     call-argument descriptors, and emits frame-slot stores and addresses while
//     recording memory-access provenance against the originating place.
//   - `structural_local`: establishes aggregate locals, deferring allocation or
//     skipping zero-fill when `place_aliasing` proves the home is overwritten
//     before any read.
//   - `primitive_locals`: establishes, writes, and reads primitive locals and
//     projected fields (including register-held fragments, scaled indexed loads,
//     address/alignment queries, and GDT/FXSAVE register-state accesses).
//   - `activation_storage`: lays out and splits/merges stack-backed activation
//     claims whose payload lives immediately after the sum header in one local slot.
//   - `run_partition`: lowers branchless `SplitRun`, `MergeRun`, `InitializeByteRun`,
//     and `EstablishRunSlice` descriptor updates.
//   - `native_code_layout`: copies a 24-byte `NativeCodeLayout` descriptor from its
//     read-only image address into a local slot.

// Scope boundary: this module only allocates and manipulates local storage homes
// and their descriptors. Cross-block transport, byte-view/subslice copies, and
// aggregate record/sum construction live in sibling modules under `structural/`.

pub(crate) mod activation_storage;
pub(crate) mod core_resident;
pub(crate) mod local_storage;
pub(crate) mod native_code_layout;
pub(crate) mod primitive_locals;
pub(crate) mod run_partition;
pub(crate) mod structural_local;
