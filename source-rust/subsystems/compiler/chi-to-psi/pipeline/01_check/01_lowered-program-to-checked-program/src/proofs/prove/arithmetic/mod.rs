// Integer arithmetic proof strategies for `Prover`:
// - `bounds`: memoized per-value literal lower/upper bound search (`Slot::Unknown`,
//   `InProgress`, `Done`) with iterative bottom-up prewarming for deep acyclic
//   SSA chains so long expression chains do not overflow the thread stack.
// - `arithmetic_images` and `mathematical_bounds`: arbitrary-precision
//   `IntegerMathTerm` interval and correlated affine/relation images, plus
//   endpoint normalization and progress checks to prevent search cycles.
// - `ranges`: one-step `IntegerAffineBound` and `IntegerCastBound` range
//   propagation for wrapping, saturating, and exact arithmetic, shifts, bitwise
//   masks, remainders, quotients, and guarded saturating cancellations.
// - `linear`: pre-reduced unimodular integer row-echelon basis over mathematical
//   and scalar equations, emitting order chains via `IntegerMathOrderTranslation`
//   and antisymmetry.
// - `quotient_remainder`: scalar-to-math lifting/lowering and dividend-bounded
//   quotient/remainder order rules.
// - `widths`: symbolic power-of-two carrier bounds (`2^N - 1`, `±2^(N-1)`) for
//   parameter-width and >128-bit integers.

// Scope boundary: every submodule here only constructs `ProofNode` derivations
// using existing `proof_admission` rules; no arithmetic bound is trusted
// without kernel verification.

pub(super) mod arithmetic_images;
pub(super) mod bounds;
pub(super) mod linear;
pub(super) mod mathematical_bounds;
pub(super) mod quotient_remainder;
pub(super) mod ranges;
pub(super) mod widths;
