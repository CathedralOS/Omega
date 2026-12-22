// Unit tests verifying `encode_boundary_execution_identity` distinguishes boundaries, lifecycle
// operations, and builtin variants.

use super::{
    BoundaryExecutionBinding, CompilerBuiltinExecution, encode_boundary_execution_identity,
};
use semantic_vocabulary::BoundaryMachineId;
use terminal_psi::TerminalAccessLifecycleOperation;

#[test]
fn lifecycle_execution_identity_binds_boundary_and_operation() {
    let encode = |boundary, operation| {
        let mut bytes = Vec::new();
        encode_boundary_execution_identity(
            &mut bytes,
            BoundaryExecutionBinding::CompilerBuiltin(CompilerBuiltinExecution::AccessLifecycle {
                boundary: BoundaryMachineId::new(boundary).expect("boundary"),
                operation,
            }),
        );
        bytes
    };
    let view = encode(1, TerminalAccessLifecycleOperation::View);
    assert_eq!(view, encode(1, TerminalAccessLifecycleOperation::View));
    assert_ne!(view, encode(2, TerminalAccessLifecycleOperation::View));
    let mut hosted = Vec::new();
    encode_boundary_execution_identity(
        &mut hosted,
        BoundaryExecutionBinding::CompilerBuiltin(CompilerBuiltinExecution::HostedWriteByteI32),
    );
    assert_ne!(view, hosted);
}
