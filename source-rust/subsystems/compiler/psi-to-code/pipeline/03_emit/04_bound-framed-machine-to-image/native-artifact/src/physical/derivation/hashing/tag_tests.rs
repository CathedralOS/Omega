// Unit tests verifying that distinct compiler builtin executions and boundary realizations keep collision-free leading digest tags.

use super::*;
use language_core::static_interrupts::StaticInterruptOperation;
use semantic_vocabulary::BoundaryMachineId;

// A static interrupt and an empty-run release are different settlements.
// Each needs its own leading tag, or the interrupt's trailing fields can
// be read as the release followed by the next record field.
#[test]
fn static_interrupt_and_empty_run_release_keep_distinct_tags() {
    let boundary = BoundaryMachineId::new(9).expect("boundary");
    let operation = StaticInterruptOperation::Install;

    assert_ne!(
        compiler_builtin_execution_tag(CompilerBuiltinExecution::StaticInterrupt {
            boundary,
            operation,
        }),
        compiler_builtin_execution_tag(CompilerBuiltinExecution::EmptyRunRelease)
    );

    let mut interrupt = crate::digest_encoder::DomainDigestEncoder::new(b"realization-tag-test");
    hash_boundary_realization(
        &mut interrupt,
        &BoundaryRealization::StaticInterrupt {
            boundary,
            operation,
        },
    );
    let mut release_then_fields =
        crate::digest_encoder::DomainDigestEncoder::new(b"realization-tag-test");
    hash_boundary_realization(
        &mut release_then_fields,
        &BoundaryRealization::EmptyRunRelease,
    );
    release_then_fields.raw(&boundary.get().to_le_bytes());
    release_then_fields.byte(operation.code());
    assert_ne!(interrupt.finish(), release_then_fields.finish());
}
