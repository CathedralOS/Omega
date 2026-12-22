// Unit tests verifying that distinct compiler builtin executions and boundary realizations keep collision-free leading digest tags.

use super::*;
use language_core::static_interrupts::StaticInterruptOperation;
use semantic_vocabulary::BoundaryMachineId;

// A static interrupt and a fixed-image suffix query are different settlements.
// Each needs its own leading tag, or the interrupt's trailing fields can
// be read as the query followed by the next record field.
#[test]
fn static_interrupt_and_retained_suffix_keep_distinct_tags() {
    let boundary = BoundaryMachineId::new(9).expect("boundary");
    let operation = StaticInterruptOperation::Install;

    assert_ne!(
        compiler_builtin_execution_tag(CompilerBuiltinExecution::StaticInterrupt {
            boundary,
            operation,
        }),
        compiler_builtin_execution_tag(CompilerBuiltinExecution::ProgramImageRetainedSuffixStart)
    );

    let mut interrupt = crate::digest_encoder::DomainDigestEncoder::new(b"realization-tag-test");
    hash_boundary_realization(
        &mut interrupt,
        &BoundaryRealization::StaticInterrupt {
            boundary,
            operation,
        },
    );
    let mut suffix_then_fields =
        crate::digest_encoder::DomainDigestEncoder::new(b"realization-tag-test");
    hash_boundary_realization(
        &mut suffix_then_fields,
        &BoundaryRealization::ProgramImageRetainedSuffixStart,
    );
    suffix_then_fields.raw(&boundary.get().to_le_bytes());
    suffix_then_fields.byte(operation.code());
    assert_ne!(interrupt.finish(), suffix_then_fields.finish());
}
