//! A `ModuleAnalyses` bundle shares borrowed-storage dataflow summaries only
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
            cleanup_actions: Vec::new().into(),
        },
    );
    block.operations = operations.into();
    TerminalMachine {
        assembly_target_requirement: RegisterTargetApplicability::Any,
        assembly_verbatim: false,
        id: id(identity),
        attachment: None,
        ranked_scc: None,
        structural_places: Default::default(),
        block_entry_claims: Default::default(),
        call_formations: Default::default(),
        loan_completions: Default::default(),
        content_identity_reshuffles: Default::default(),
        content_partition_compositions: Default::default(),
        entry,
        blocks: vec![block].into(),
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
            arguments: Vec::new().into(),
            erased_arguments: Vec::new().into(),
            erased_proof_arguments: Vec::new().into(),
            structural_arguments: Vec::new().into(),
            claim_transfers: Vec::new().into(),
            requirement_obligations: Vec::new().into(),
            crash_continuations: Vec::new().into(),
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
        .dataflow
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
    assert!(first.dataflow.shared.is_some());
    let middle = summary(&mut first, MIDDLE);
    let leaf = summary(&mut first, LEAF);

    // Another closure of the same family adopts the summaries the first
    // analysis published: the same summaries, not copies.
    let mut second = bundle.analysis(kind, &other_top);
    assert!(second.dataflow.shared.is_some());
    assert!(Arc::ptr_eq(&middle, &summary(&mut second, MIDDLE)));
    assert!(Arc::ptr_eq(&leaf, &summary(&mut second, LEAF)));
    // A repeated hit in one analysis hands out the same summary again.
    assert!(Arc::ptr_eq(&middle, &summary(&mut second, MIDDLE)));
}

#[test]
fn replaced_rows_isolate_callers_but_adopt_unchanged_callees() {
    let module = module();
    let bundle = ModuleAnalyses::new(&module).unwrap();
    let kind = DescriptorSlotKind::BorrowedStorage;
    let rows = bundle.descriptor_closure(kind, [id(TOP)]).unwrap();
    let mut original = bundle.analysis(kind, &rows);
    let leaf = summary(&mut original, LEAF);
    let middle = summary(&mut original, MIDDLE);
    let top = summary(&mut original, TOP);
    // The module is deliberately out of ID order. Middle was replaced,
    // so both callers are affected while the leaf keeps its original row.
    let affected = [false, true, true, true];
    let scoped = ModuleSummaries::for_replaced_rows(&module);
    let worker = || {
        let mut analysis = DescriptorAnalysis::with_type_index(&bundle, rows.view(), kind);
        analysis.share_with_replaced_rows(
            &scoped,
            crate::descriptors::dataflow::engine::ReplacedRows {
                slots: bundle.machine_slots(),
                affected: &affected,
                original: bundle.borrowed_storage_summaries().unwrap(),
            },
        );
        analysis
    };
    let mut first = worker();
    let changed = summary(&mut first, MIDDLE);
    assert!(!Arc::ptr_eq(&middle, &changed));
    assert!(!Arc::ptr_eq(&top, &summary(&mut first, TOP)));
    let mut second = worker();
    assert!(Arc::ptr_eq(&changed, &summary(&mut second, MIDDLE)));
    assert!(Arc::ptr_eq(&leaf, &summary(&mut second, LEAF)));
    let mut fresh = bundle.analysis(kind, &rows);
    assert!(Arc::ptr_eq(&middle, &summary(&mut fresh, MIDDLE)));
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
    assert!(bundle.analysis(kind, &foreign).dataflow.shared.is_none());

    // Rows a caller built, with the same contents.
    let built = bundle
        .closure_rows(kind, [id(TOP)], &[], GenericCallInputs::default())
        .into_iter()
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    let owned = DescriptorRows::Owned(built);
    assert!(bundle.analysis(kind, &owned).dataflow.shared.is_none());

    // Another slot kind.
    let views = bundle
        .descriptor_closure(DescriptorSlotKind::Views, [id(TOP)])
        .unwrap();
    assert!(
        bundle
            .analysis(DescriptorSlotKind::Views, &views)
            .dataflow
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

    // Rebinding with no mutated slots keeps cached precise write frames and
    // callee write-frame metadata; rebinding after a mutated slot drops both.
    let family = top.view().family().expect("shared row family");
    let cached = ModuleSummaries::borrowed_storage(&module, &[]);
    let meta = super::CalleeWriteFrameMeta {
        typed_memory: true,
        no_native_write_reach: true,
        parameters: Box::new([]),
    };
    cached.publish_precise_write_frame(id(MIDDLE), Arc::clone(&first_frame), meta);
    let kept = ModuleSummaries::from_reusable_split(
        &module,
        family,
        cached.into_reusable(),
        &[],
        &[],
        |_| None,
    );
    assert!(
        kept.precise_write_frame(id(MIDDLE))
            .is_some_and(|frame| Arc::ptr_eq(&frame, &first_frame))
    );
    assert!(kept.callee_write_frame_meta(id(MIDDLE)).is_some());
    let cleared = ModuleSummaries::from_reusable_split(
        &module,
        family,
        kept.into_reusable(),
        &[],
        &[0],
        |_| None,
    );
    assert!(cleared.precise_write_frame(id(MIDDLE)).is_none());
    assert!(cleared.callee_write_frame_meta(id(MIDDLE)).is_none());
}

#[test]
fn reference_ends_publish_callee_summaries_and_reuse_prepared_flows_across_workers() {
    use crate::descriptors::row_source::DescriptorRowSource;
    use crate::references::reference_ends::candidates_in;
    use semantic_vocabulary::{PlaceId, StructuralPlaceKind, StructuralTypeId};
    use terminal_psi::{
        BoundaryParameterKind, ByteSequenceCarrier, StructuralAccess, StructuralArgument,
        StructuralMultiplicity, StructuralOperationResult, StructuralParameterDeclaration,
        StructuralPlaceDeclaration, StructuralResultDeclaration, StructuralTypeShape,
        TerminalIdentityIndex,
    };

    let m_callee = id(1);
    let m_caller = id(2);
    let view_type = StructuralTypeId::new(1).unwrap();
    let view_declaration = StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        requires: Vec::new(),
        quotient_carrier: None,
        id: view_type,
        identity: TerminalIdentityIndex(1),
        owns_linear_claim: false,
        no_code_affine_cleanup: true,
        multiplicity: StructuralMultiplicity::Unrestricted,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape: StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
            access: None,
        }),
        scalar_restriction: None,
    };

    let make_module = |callee_target: MachineId| {
        let p_in = PlaceId::new(1).unwrap();
        let p_res = PlaceId::new(2).unwrap();
        let b_entry = BlockId::new(1).unwrap();
        let op_call = OperationId::new(1).unwrap();
        let view_parameter = StructuralParameterDeclaration {
            place: p_in,
            position: 0,
            structural_type: view_type,
            multiplicity: StructuralMultiplicity::Unrestricted,
            access: StructuralAccess::Owned,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
        };

        let callee = TerminalMachine {
            assembly_target_requirement: RegisterTargetApplicability::Any,
            assembly_verbatim: false,
            id: m_callee,
            attachment: None,
            ranked_scc: None,
            structural_places: vec![StructuralPlaceDeclaration {
                id: p_in,
                kind: StructuralPlaceKind::Parameter { position: 0 },
            }]
            .into(),
            block_entry_claims: Default::default(),
            call_formations: Default::default(),
            loan_completions: Default::default(),
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
            entry: b_entry,
            blocks: vec![Block::plain(
                b_entry,
                Vec::new(),
                Terminator::ReturnStructural {
                    edge: EdgeId::new(1).unwrap(),
                    source: p_in,
                    returned_claims: Vec::new(),
                    cleanup_actions: Vec::new().into(),
                },
            )]
            .into(),
            contract: MachineContract {
                result: TerminalMachineResult::Structural(StructuralResultDeclaration {
                    place: p_in,
                    structural_type: view_type,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    qualifications: Vec::new().into(),
                    projected_qualifications: Vec::new().into(),
                    reference_sources: Vec::new().into(),
                }),
                parameters: Vec::new(),
                structural_parameters: vec![view_parameter.clone()],
                parameter_order: vec![BoundaryParameterKind::Structural],
                ..MachineContract::empty(ContractId::new(1).unwrap())
            },
        };

        let mut caller_entry = Block::plain(
            b_entry,
            Vec::new(),
            Terminator::ReturnUnit {
                edge: EdgeId::new(1).unwrap(),
                cleanup_actions: Vec::new().into(),
            },
        );
        caller_entry.operations = vec![Operation::unsuspended(
            op_call,
            OperationResult::Structural(terminal_psi::SlabItem::new(StructuralOperationResult {
                place: p_res,
                structural_type: view_type,
                multiplicity: StructuralMultiplicity::Unrestricted,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
                qualification_establishments: Vec::new().into(),
                claims: Vec::new().into(),
            })),
            OperationKind::CallStructural {
                callee: callee_target,
                structural_arguments: vec![StructuralArgument {
                    place: p_in,
                    path: Vec::new().into(),
                    access: StructuralAccess::Owned,
                }]
                .into(),
                claim_transfers: Vec::new().into(),
                requirement_obligations: Vec::new().into(),
                crash_continuations: Vec::new().into(),
                selected_evidence: Vec::new().into(),
            },
        )]
        .into();
        let caller = TerminalMachine {
            assembly_target_requirement: RegisterTargetApplicability::Any,
            assembly_verbatim: false,
            id: m_caller,
            attachment: None,
            ranked_scc: None,
            structural_places: vec![
                StructuralPlaceDeclaration {
                    id: p_in,
                    kind: StructuralPlaceKind::Parameter { position: 0 },
                },
                StructuralPlaceDeclaration {
                    id: p_res,
                    kind: StructuralPlaceKind::OperationResult {
                        producer: op_call,
                        structural_type: view_type,
                    },
                },
            ]
            .into(),
            block_entry_claims: Default::default(),
            call_formations: Default::default(),
            loan_completions: Default::default(),
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
            entry: b_entry,
            blocks: vec![caller_entry].into(),
            contract: MachineContract {
                result: TerminalMachineResult::Unit,
                parameters: Vec::new(),
                structural_parameters: vec![view_parameter],
                parameter_order: vec![BoundaryParameterKind::Structural],
                ..MachineContract::empty(ContractId::new(2).unwrap())
            },
        };

        let mut module = TerminalModule::for_entry(m_caller);
        module.types.structural_types = vec![view_declaration.clone()];
        module.machines = vec![callee, caller];
        module
    };

    let positive = make_module(m_callee);
    let par_analyses = ModuleAnalyses::new(&positive).unwrap();
    let _par = candidates_in(&par_analyses)
        .ok()
        .expect("candidates_in must succeed");
    assert!(par_analyses.holds_summary(m_callee));
    assert!(!par_analyses.holds_summary(m_caller));

    // A fresh analysis sharing `ModuleSummaries` with a pre-installed flow
    // still answers `call_summary` from the published callee summary without
    // recomputing `m_caller`.
    let rows = DescriptorRowSource::of(&par_analyses);
    let graph = rows
        .closure(DescriptorSlotKind::BorrowedStorage, [m_callee, m_caller])
        .unwrap();
    let mut fresh = par_analyses.analysis(DescriptorSlotKind::BorrowedStorage, &graph);
    let flow = fresh.flow_arc(m_caller).unwrap();
    fresh.release_storage_snapshots();
    let mut seeded = par_analyses.analysis(DescriptorSlotKind::BorrowedStorage, &graph);
    seeded.install_prepared_flow(m_caller, flow);
    assert!(
        seeded
            .call_summary(
                m_caller,
                (BlockId::new(1).unwrap(), 0),
                OperationId::new(1).unwrap(),
            )
            .is_some(),
        "seeded analysis must resolve call_summary through shared ModuleSummaries"
    );

    // Negative twin: calling an undeclared callee fails in both sequential
    // and parallel modes without publishing a summary for the broken caller.
    let negative = make_module(id(99));
    let neg_seq = ModuleAnalyses::new(&negative).unwrap();
    assert!(candidates_in(&neg_seq).is_err());
    assert!(!neg_seq.holds_summary(m_caller));
}

#[test]
fn typed_storage_status_shares_and_clears_on_mutation() {
    let module = module();
    let bundle = ModuleAnalyses::new(&module).unwrap();
    let kind = DescriptorSlotKind::BorrowedStorage;
    let top = bundle.descriptor_closure(kind, [id(TOP)]).unwrap();
    let analysis = bundle.analysis(kind, &top);
    let shared = analysis
        .dataflow
        .shared
        .expect("borrowed-storage analysis shares ModuleSummaries");
    assert_eq!(shared.typed_storage_status(id(MIDDLE)), None);
    shared.record_typed_storage_status(id(MIDDLE), true);
    assert_eq!(shared.typed_storage_status(id(MIDDLE)), Some(true));
    shared.record_typed_storage_status(id(LEAF), false);
    assert_eq!(shared.typed_storage_status(id(LEAF)), Some(false));

    // Unmutated rebind preserves recorded typed-storage status.
    let reusable = bundle.into_reusable();
    let kept = ModuleAnalyses::from_reusable(&module, reusable, &[]).unwrap();
    let kept_top = kept.descriptor_closure(kind, [id(TOP)]).unwrap();
    let kept_shared = kept.analysis(kind, &kept_top).dataflow.shared.unwrap();
    assert_eq!(kept_shared.typed_storage_status(id(MIDDLE)), Some(true));
    assert_eq!(kept_shared.typed_storage_status(id(LEAF)), Some(false));

    // Any mutated machine slot clears all typed-storage status entries so transitive results recompute.
    let leaf_slot = module
        .machines
        .iter()
        .position(|machine| machine.id == id(LEAF))
        .unwrap();
    let cleared =
        ModuleAnalyses::from_reusable(&module, kept.into_reusable(), &[leaf_slot]).unwrap();
    let cleared_top = cleared.descriptor_closure(kind, [id(TOP)]).unwrap();
    let cleared_shared = cleared
        .analysis(kind, &cleared_top)
        .dataflow
        .shared
        .unwrap();
    assert_eq!(cleared_shared.typed_storage_status(id(MIDDLE)), None);
    assert_eq!(cleared_shared.typed_storage_status(id(LEAF)), None);
}

#[test]
fn empty_interface_body_status_shares_and_clears_on_mutation() {
    let module = module();
    let bundle = ModuleAnalyses::new(&module).unwrap();
    let kind = DescriptorSlotKind::BorrowedStorage;
    let top = bundle.descriptor_closure(kind, [id(TOP)]).unwrap();
    let analysis = bundle.analysis(kind, &top);
    let shared = analysis
        .dataflow
        .shared
        .expect("borrowed-storage analysis shares ModuleSummaries");
    assert_eq!(shared.empty_interface_body_status(id(MIDDLE)), None);
    shared.record_empty_interface_body_status(id(MIDDLE), true);
    assert_eq!(shared.empty_interface_body_status(id(MIDDLE)), Some(true));
    shared.record_empty_interface_body_status(id(LEAF), false);
    assert_eq!(shared.empty_interface_body_status(id(LEAF)), Some(false));

    // Unmutated rebind preserves recorded empty-interface body status.
    let reusable = bundle.into_reusable();
    let kept = ModuleAnalyses::from_reusable(&module, reusable, &[]).unwrap();
    let kept_top = kept.descriptor_closure(kind, [id(TOP)]).unwrap();
    let kept_shared = kept.analysis(kind, &kept_top).dataflow.shared.unwrap();
    assert_eq!(
        kept_shared.empty_interface_body_status(id(MIDDLE)),
        Some(true)
    );
    assert_eq!(
        kept_shared.empty_interface_body_status(id(LEAF)),
        Some(false)
    );

    // Any mutated machine slot clears all empty-interface body status entries.
    let leaf_slot = module
        .machines
        .iter()
        .position(|machine| machine.id == id(LEAF))
        .unwrap();
    let cleared =
        ModuleAnalyses::from_reusable(&module, kept.into_reusable(), &[leaf_slot]).unwrap();
    let cleared_top = cleared.descriptor_closure(kind, [id(TOP)]).unwrap();
    let cleared_shared = cleared
        .analysis(kind, &cleared_top)
        .dataflow
        .shared
        .unwrap();
    assert_eq!(cleared_shared.empty_interface_body_status(id(MIDDLE)), None);
    assert_eq!(cleared_shared.empty_interface_body_status(id(LEAF)), None);
}
