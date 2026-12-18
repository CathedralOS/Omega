// Support module projecting direct `OperationKind` call variants into uniform operand slices.

use crate::{OperationKind, OutcomeSpecificCallEvidence, StructuralArgument};
use semantic_vocabulary::{MachineId, ValueId};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DirectCallRole {
    Unit,
    Scalar,
    Structural,
    NoNormal,
}

#[derive(Clone, Copy, Debug)]
pub struct DirectCallParts<'a> {
    pub callee: MachineId,
    pub role: DirectCallRole,
    pub arguments: &'a [ValueId], // Empty for structural-only calls (`CallStructural`).
    pub structural_arguments: &'a [StructuralArgument], // Empty for scalar-only calls (`Call`).
    pub selected_evidence: &'a [OutcomeSpecificCallEvidence], // Non-empty only for structural-returning calls carrying outcome evidence.
}

/// Read a direct call through the operands its invocation declares, adding
/// only the call's result role and its outcome-specific evidence.
pub fn direct_call_parts(kind: &OperationKind) -> Option<DirectCallParts<'_>> {
    match kind {
        OperationKind::Call {
            callee, arguments, ..
        } => Some(DirectCallParts {
            callee: *callee,
            role: DirectCallRole::Scalar,
            arguments,
            structural_arguments: &[],
            selected_evidence: &[],
        }),
        OperationKind::CallStructuralScalar {
            callee,
            arguments,
            structural_arguments,
            ..
        } => Some(DirectCallParts {
            callee: *callee,
            role: DirectCallRole::Scalar,
            arguments,
            structural_arguments,
            selected_evidence: &[],
        }),
        OperationKind::CallUnit {
            callee,
            arguments,
            structural_arguments,
            ..
        } => Some(DirectCallParts {
            callee: *callee,
            role: DirectCallRole::Unit,
            arguments,
            structural_arguments,
            selected_evidence: &[],
        }),
        OperationKind::CallStructural {
            callee,
            structural_arguments,
            selected_evidence,
            ..
        } => Some(DirectCallParts {
            callee: *callee,
            role: DirectCallRole::Structural,
            arguments: &[],
            structural_arguments,
            selected_evidence,
        }),
        OperationKind::CallStructuralWithScalarArguments {
            callee,
            arguments,
            structural_arguments,
            selected_evidence,
            ..
        } => Some(DirectCallParts {
            callee: *callee,
            role: DirectCallRole::Structural,
            arguments,
            structural_arguments,
            selected_evidence,
        }),
        _ => None,
    }
}

pub fn call_structural_arguments(kind: &OperationKind) -> &[StructuralArgument] {
    match kind {
        OperationKind::BoundaryCall {
            structural_arguments,
            ..
        }
        | OperationKind::CallMachine {
            structural_arguments,
            ..
        }
        | OperationKind::CallUnit {
            structural_arguments,
            ..
        }
        | OperationKind::CallStructuralScalar {
            structural_arguments,
            ..
        }
        | OperationKind::CallStructural {
            structural_arguments,
            ..
        }
        | OperationKind::CallStructuralWithScalarArguments {
            structural_arguments,
            ..
        } => structural_arguments,
        _ => &[],
    }
}
