/*
  Direct, borrowed, owned-argument, byte-argument, and selected-boundary call
  lowering inside the common target control-flow graph (`calls`,
  `borrowed_calls`, `owned_arguments`, `byte_arguments`, `call_signature`,
  `selected_boundary_calls`).

  Resolves callee ABI contracts, argument storage backings, descriptor
  relocations, and scalar or structural result homes for `TargetUnitOperation::Call`.
*/

use super::*;
pub(crate) mod borrowed_calls;

pub(crate) mod byte_arguments;

pub(crate) mod call_signature;

pub(crate) mod calls;

pub(crate) mod owned_arguments;

pub(crate) mod selected_boundary_calls;
