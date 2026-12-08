//! A `ModuleAnalyses` bundle shares borrowed-storage replay summaries only
//! between analyses over rows its own borrowed-storage family shares. The
//! module has two top machines that each call a middle machine, which calls a
//! leaf.

use super::*;
use crate::descriptors::descriptor_results::{DescriptorAnalysis, GenericCallInputs};
use crate::module_analyses::{DescriptorRows, ModuleAnalyses};
use semantic_vocabulary::{BlockId, ContractId, EdgeId, OperationId};
use terminal_psi::{
    Block, MachineContract, Operation, OperationKind, OperationResult, RegisterTargetApplicability,
    TerminalMachine, TerminalMachineResult, Terminator,
};

const TOP: u64 = 1;
const MIDDLE: u64 = 2;
const LEAF: u64 = 3;
const OTHER_TOP: u64 = 4;

fn id(number: u64) -> MachineId {
    MachineId::new(number).unwrap()
}

fn machine(identity: u64, operations: Vec<Operation>) -> TerminalMachine {
    let entry = BlockId::new(1).unwrap();
    let mut block = Block::plain(
        entry,
        Vec::new(),
        Terminator::ReturnUnit {
            edge: EdgeId::new(1).unwrap(),
            cleanup_actions: Vec::new(),
        },
    );
    block.operations = operations;
    TerminalMachine {
        assembly_target_requirement: RegisterTargetApplicability::Any,
        id: id(identity),
        attachment: None,
        ranked_scc: None,
        structural_places: Vec::new(),
        block_entry_claims: Vec::new(),
        call_formations: Vec::new(),
        loan_completions: Vec::new(),
        content_identity_reshuffles: Vec::new(),
        content_partition_compositions: Vec::new(),
        entry,
        blocks: vec![block],
        contract: MachineContract {
            result: TerminalMachineResult::Unit,
            ..MachineContract::empty(ContractId::new(1).unwrap())
        },
    }
}

fn call(operation: u64, callee: u64) -> Operation {
    Operation::unsuspended(
        OperationId::new(operation).unwrap(),
        OperationResult::Unit,
        OperationKind::CallUnit {
            callee: id(callee),
            arguments: Vec::new(),
            erased_arguments: Vec::new(),
            erased_proof_arguments: Vec::new(),
            structural_arguments: Vec::new(),
            claim_transfers: Vec::new(),
            requirement_obligations: Vec::new(),
            crash_continuations: Vec::new(),
        },
    )
}

fn module() -> TerminalModule {
    let mut module = TerminalModule::for_entry(id(TOP));
    module.machines = vec![
        machine(LEAF, Vec::new()),
        machine(TOP, vec![call(4, MIDDLE)]),
        machine(MIDDLE, vec![call(1, LEAF)]),
        machine(OTHER_TOP, vec![call(5, MIDDLE)]),
    ];
    module
}

fn summary(analysis: &mut DescriptorAnalysis<'_>, machine: u64) -> Arc<Summary> {
    analysis
        .replay
        .summary(id(machine), 0)
        .expect("the machine has a borrowed-storage summary")
}

#[test]
fn bundle_analyses_over_its_borrowed_storage_family_share_one_summary() {
    let module = module();
    let bundle = ModuleAnalyses::new(&module).unwrap();
    let kind = DescriptorSlotKind::BorrowedStorage;
    let top = bundle.descriptor_closure(kind, [id(TOP)]).unwrap();
    let other_top = bundle.descriptor_closure(kind, [id(OTHER_TOP)]).unwrap();
    assert!(matches!(top, DescriptorRows::Shared { .. }));
    assert!(matches!(other_top, DescriptorRows::Shared { .. }));

    let mut first = bundle.analysis(kind, &top);
    assert!(first.replay.shared.is_some());
    let middle = summary(&mut first, MIDDLE);
    let leaf = summary(&mut first, LEAF);

    // Another closure of the same family adopts the summaries the first
    // analysis published: the same summaries, not copies.
    let mut second = bundle.analysis(kind, &other_top);
    assert!(second.replay.shared.is_some());
    assert!(Arc::ptr_eq(&middle, &summary(&mut second, MIDDLE)));
    assert!(Arc::ptr_eq(&leaf, &summary(&mut second, LEAF)));
    // A repeated hit in one analysis hands out the same summary again.
    assert!(Arc::ptr_eq(&middle, &summary(&mut second, MIDDLE)));
}

#[test]
fn bundle_analyses_share_nothing_with_rows_from_elsewhere_or_other_slot_kinds() {
    let module = module();
    let bundle = ModuleAnalyses::new(&module).unwrap();
    let kind = DescriptorSlotKind::BorrowedStorage;
    let top = bundle.descriptor_closure(kind, [id(TOP)]).unwrap();
    let mut first = bundle.analysis(kind, &top);
    summary(&mut first, MIDDLE);

    // Rows another bundle shares, even over the same module.
    let other_bundle = ModuleAnalyses::new(&module).unwrap();
    let foreign = other_bundle.descriptor_closure(kind, [id(TOP)]).unwrap();
    assert!(bundle.analysis(kind, &foreign).replay.shared.is_none());

    // Rows a caller built, with the same contents.
    let built = bundle
        .closure_rows(kind, [id(TOP)], &[], GenericCallInputs::default())
        .into_iter()
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    let owned = DescriptorRows::Owned(built);
    assert!(bundle.analysis(kind, &owned).replay.shared.is_none());

    // Another slot kind.
    let views = bundle
        .descriptor_closure(DescriptorSlotKind::Views, [id(TOP)])
        .unwrap();
    assert!(
        bundle
            .analysis(DescriptorSlotKind::Views, &views)
            .replay
            .shared
            .is_none()
    );
}

#[test]
fn bundle_precise_write_frames_share_and_clear_on_mutation() {
    let module = module();
    let bundle = ModuleAnalyses::new(&module).unwrap();
    let kind = DescriptorSlotKind::BorrowedStorage;
    let top = bundle.descriptor_closure(kind, [id(TOP)]).unwrap();
    let other_top = bundle.descriptor_closure(kind, [id(OTHER_TOP)]).unwrap();

    let mut first = bundle.analysis(kind, &top);
    let first_frame = first
        .precise_write_frame(id(MIDDLE))
        .expect("first precise write frame")
        .expect("middle frame populated");

    let mut second = bundle.analysis(kind, &other_top);
    let second_frame = second
        .precise_write_frame(id(MIDDLE))
        .expect("second precise write frame")
        .expect("middle frame reused");
    assert!(Arc::ptr_eq(&first_frame, &second_frame));

    // Rebinding with no mutated slots keeps cached precise write frames;
    // rebinding after a mutated slot drops them.
    let family = top.view().family().expect("shared row family");
    let cached = ModuleSummaries::borrowed_storage(&module, &[]);
    cached.publish_precise_write_frame(id(MIDDLE), Arc::clone(&first_frame));
    let kept = ModuleSummaries::from_reusable(&module, family, cached.into_reusable(), &[]);
    assert!(
        kept.precise_write_frame(id(MIDDLE))
            .is_some_and(|frame| Arc::ptr_eq(&frame, &first_frame))
    );
    let cleared = ModuleSummaries::from_reusable(&module, family, kept.into_reusable(), &[0]);
    assert!(cleared.precise_write_frame(id(MIDDLE)).is_none());
}
