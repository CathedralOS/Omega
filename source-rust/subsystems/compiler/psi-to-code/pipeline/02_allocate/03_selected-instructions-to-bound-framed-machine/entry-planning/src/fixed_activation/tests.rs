// Unit tests for `FixedActivationLayout::pack` offset alignment, overflow rejection, and `fits` bounds checks.
use super::*;

#[test]
fn retained_control_and_payloads_end_before_the_aligned_worker_stack() {
    let layout = FixedActivationLayout::pack(
        physical_recipes::fixed_activation::CONTROL_BYTES,
        Some(ValueShape::integer_aggregate(24, 16)),
        Some(ValueShape::integer(8, 8)),
        113,
        16,
    )
    .unwrap();
    assert_eq!(
        (
            layout.argument_offset,
            layout.result_offset,
            layout.stack_bottom,
            layout.stack_top
        ),
        (208, 232, 240, 368)
    );
    assert!(layout.fits(0x1000, 368));
    assert!(!layout.fits(0x1000, 367));
    assert!(!layout.fits(0x1008, 368));
    assert!(!layout.fits(u64::MAX - 15, 368));
    assert!(layout.fits(0x1008, 376));
    assert!(!layout.fits(0x1000, u64::MAX));
    assert!(
        FixedActivationLayout::pack(
            physical_recipes::fixed_activation::CONTROL_BYTES,
            Some(ValueShape::integer(1, 1)),
            None,
            u64::MAX,
            16
        )
        .is_err()
    );
}

#[test]
fn split_demand_reuses_the_worker_graph_without_losing_suspending_callers() {
    use machine_code::physical_stack::{
        LocalStackExtent, PhysicalStackCall, PhysicalStackFunction, PhysicalStackProgram,
    };
    use semantic_vocabulary::{MachineId, OperationId};
    use terminal_psi::{SemanticFingerprint, TerminalPsiIdentity, VocabularyMarker};
    let machine = |raw| MachineId::new(raw).unwrap();
    let function = |raw, local, calls: &[u64]| PhysicalStackFunction {
        machine: machine(raw),
        local: LocalStackExtent::Finite(local),
        calls: calls
            .iter()
            .enumerate()
            .map(|(slot, &callee)| PhysicalStackCall {
                target: machine(callee),
                owner: target_vocabulary::CallSiteOwner::Operation(
                    OperationId::new(slot as u64 + 1).unwrap(),
                ),
                caller_live_bytes: 16,
            })
            .collect(),
        foreign_calls: vec![],
    };
    let mut program = PhysicalStackProgram {
        psi: TerminalPsiIdentity {
            vocabulary_marker: VocabularyMarker::CURRENT,
            program_fingerprint: SemanticFingerprint::from_bytes([5; 32]),
        },
        target: target::NativeTarget::linux_x64(),
        entry: machine(1),
        functions: vec![
            function(2, 32, &[3]),
            function(1, 16, &[4, 2, 3, 4]),
            function(3, 64, &[4]),
            function(4, 128, &[]),
        ],
    };
    let mut suspending = arena::IdSet::default();
    suspending.insert(machine(1));
    suspending.insert(machine(2));
    let root = StackEntry::Cohort {
        primary: machine(1),
        member: machine(3),
    };
    let execution = derive_physical_stack_demand(&program, root, vec![]).unwrap();
    assert_eq!(execution.ceiling_bytes(), Some(144));
    let primary = StackEntry::Primary(program.entry);
    let full = derive_physical_stack_demand(&program, primary, vec![]).unwrap();
    let callers: Vec<_> = full
        .contributing_machines()
        .iter()
        .copied()
        .filter(|&id| suspending.contains(id))
        .collect();
    retain_suspending_calls(&mut program, &suspending);
    let retained = derive_physical_stack_demand(&program, primary, vec![]).unwrap();
    assert_eq!(retained.contributing_machines(), callers);
    assert_eq!(callers, [machine(1), machine(2)]);
    assert_eq!(retained.ceiling_bytes(), Some(48));
    assert_eq!(
        execution,
        derive_physical_stack_demand(&program, root, vec![]).unwrap()
    );
}
