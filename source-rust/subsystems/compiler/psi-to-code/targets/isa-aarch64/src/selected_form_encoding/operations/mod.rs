// Core AArch64 non-FP, non-SIMD selected-form encoders: LL/SC atomics, bulk
// byte-sequence loops and scalar codecs, frame/pointer/indexed/packed memory
// accesses, system-register/fence instructions, and trapping integer ops.
//
// Each submodule owns both instruction-word emission and the matching
// footprint/effect metadata (register reads/writes, NZCV clobbers, memory
// effects, and trap behavior) so the verifier and emitter share one source of
// truth.
//
// Scope boundary: scalar floating-point forms live in `float_forms`, 128-bit
// NEON vector forms in `packed_neon`, and hosted syscalls in `hosted`.

pub(crate) mod atomic;
pub(crate) mod byte_sequences;
pub(crate) mod fixed_length;
pub(crate) mod memory;
pub(crate) mod register_access;
pub(crate) mod trapping_forms;
