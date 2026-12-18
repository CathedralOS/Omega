// Call lowering inside the common target control-flow graph: turns direct
// machine calls, indirect callable calls, no-normal calls, cleanup calls, and
// selected boundary calls into `TargetUnitOperation::Call`,
// `TargetUnitOperation::CleanupCall`, or
// `TargetControlTerminator::InvokeNoNormal`.
//
// Each call resolves its callee ABI contract (`call_signature`), lowers scalar
// and structural arguments according to their custody and carrier shape
// (`calls`, `borrowed_calls`, `owned_arguments`, `byte_arguments`), stages and
// commits reference-descriptor moves and stored-reference side effects, and
// lands scalar or structural result homes. `selected_boundary_calls` rewrites
// boundary calls that have an installed provider selection into ordinary calls
// and stamps the provider's `NativeCallOrigin` back onto the emitted call.
//
// Scope boundary: this module computes target-neutral call plans and argument
// sources; it does not assign physical registers or emit call/return prologues,
// which belong to downstream ABI realization and instruction selection.

use super::*;
pub(crate) mod borrowed_calls;

pub(crate) mod byte_arguments;

pub(crate) mod call_signature;

pub(crate) mod calls;

pub(crate) mod owned_arguments;

pub(crate) mod selected_boundary_calls;
