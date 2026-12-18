// Validation admission boundary for `dataflow::liveness`, sealing a computed
// `LivenessPlan` into a `ValidatedLiveness` with its identity receipt.

mod receipt;
pub(crate) use receipt::admit_validated_liveness;
