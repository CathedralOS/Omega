// Call-site metadata and borrowed invocation views over Psi operations,
// terminators, and edge cleanup actions. Rather than forcing every pass to
// match all six `OperationKind` call variants plus `InvokeNoNormal`,
// `ExternalCompletion`, and `InvokeOwned` cleanup actions separately, we expose
// normalized projections here: `invocations` enumerates module, boundary, and
// computed-callable sites (plus a single `ExternalReach` classifier),
// `direct_calls` extracts direct-call operand slices, `call_contexts` tracks
// source-level waiting acknowledgements and tail-call formation facts, and
// `generic_calls` carries adjunct open-nominal call-type correspondence rows
// used during source checking.

//! Direct, generic, context, and module/boundary call invocations.

pub(crate) mod call_contexts;
pub mod direct_calls;
pub mod generic_calls;
pub(crate) mod invocations;
