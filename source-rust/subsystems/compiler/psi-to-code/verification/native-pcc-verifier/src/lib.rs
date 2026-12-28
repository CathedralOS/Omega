//! Independent `O(instructions)` native Proof-Carrying Code (PCC) verifier.
//!
//! Trusted Computing Base (TCB #2): consumes ONLY
//!   1. A checked `.psi` artifact (`CanonicalTerminalArtifact` / Section 6 `PSIALN\0\0` / `PSIOEVD\0`),
//!   2. Emitted native machine bytes (`.text`), and
//!   3. The compact flat POD `PSINWIT\0` lowering witness (`OpSpan`, `HomeEntry`, `ObligationEntry`).
//!
//! This crate has zero dependencies on `psi-to-code` lowering, instruction selection,
//! optimizations, register allocation, frame planning, or target encoders. It verifies
//! fail-closed in a single linear pass per function:
//!   - `PSINWIT\0` envelope integrity, `.psi` identity binding, and `.text` digest binding,
//!   - Exact single-pass `x86_64` / `aarch64` instruction decoding & span coverage
//!     (zero unknown opcodes, zero unmapped/stray bytes, zero non-NOP inter-function gaps),
//!   - ABI frame invariants (prologue/epilogue stack-pointer balance, callee-saved register
//!     save/restore completeness, unsaved callee-saved clobber prevention, stack probe
//!     presence, red-zone discipline, and exact branch target boundaries),
//!   - Abstract register/stack `HomeMap` agreement with checked `.psi` operations, and
//!   - Safety obligation backing against verified `.psi` Section 6 / `PSIOEVD\0`
//!     certificates or exact hardware trap instructions (`ud2` / `brk`).

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

pub mod aarch64_decode;
pub mod psi_extract;
pub mod verify;
pub mod x86_64_decode;

pub use native_pcc_witness::{
    FunctionWitnessDescriptor, FunctionWitnessHeader, HomeEntry, HomeKind, ObligationEntry,
    ObligationKind, OpSpan, ParallelExecutor, SerialExecutor, WitnessAbi, WitnessArchitecture,
    WitnessBuilder, WitnessCodecError, WitnessHeader, WitnessView, compute_text_digest,
    recompute_witness_outer_hashes,
};
pub use psi_extract::PsiVerificationIndex;
pub use verify::{
    NativePccError, VerificationReport, verify_native_body, verify_native_body_from_psi_bytes,
    verify_native_body_with_index, verify_native_body_with_index_with,
};
