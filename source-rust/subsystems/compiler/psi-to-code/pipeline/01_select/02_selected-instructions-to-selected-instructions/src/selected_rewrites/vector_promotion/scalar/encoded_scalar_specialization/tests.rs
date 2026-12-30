// Unit tests for encoded-scalar specialization lattices and worklists.

use super::super::fixtures::*;
use super::{
    ConstLattice, DirectCallInfo, FlatMap, FlatSet, FuncAnalysis, LocalStorageSlotId,
    MAX_INTERPROCEDURAL_WORKLIST_POPS, ParamPtrNode, PtrOriginKind, QwordLattice, QwordSource,
    RegisterViewId, VirtualRegisterId, VregMap, propagate_interprocedural_const_lattices,
    propagate_param_mutated_worklist, record_local_store_into, resolve_ptr_deref8, resolve_qword,
    store_overlaps_entry_view_offset_8,
};
use semantic_vocabulary::PlaceId;

fn test_local_slot(id: u64) -> LocalStorageSlotId {
    LocalStorageSlotId::StructuralParameter {
        place: PlaceId::new(id).expect("non-zero place id"),
    }
}

fn empty_func_analysis() -> FuncAnalysis {
    FuncAnalysis {
        const_gpr: VregMap::new(),
        ptr_origin: VregMap::new(),
        vreg_qword: VregMap::new(),
        local_qwords: FlatMap::new(),
        local_passed_to_call: FlatMap::new(),
        local_escaped_mutably: FlatSet::new(),
        outgoing_qwords: FlatMap::new(),
        outgoing_ptrs: FlatMap::new(),
        param_mutated_at_8: FlatSet::new(),
        param_forwarded: FlatMap::new(),
        direct_calls: Vec::new(),
        untracked_direct_callees: Vec::new(),
        has_encoded_scalar: false,
    }
}

fn build_relay_chain_scenario(
    relay_count: usize,
    relay_codec: u64,
) -> (
    Vec<FuncAnalysis>,
    Vec<bool>,
    super::FunctionSetBuckets<LocalStorageSlotId>,
) {
    // Indices: 0 = leaf, 1..=relay_count = relays (reverse order so FIFO drains mid between
    // relays), relay_count + 1 = mid, relay_count + 2 = external entry.
    let leaf_index = 0usize;
    let mid_index = relay_count + 1;
    let entry_index = relay_count + 2;
    let n = entry_index + 1;

    let v0 = RegisterViewId(0);
    let v_tag = RegisterViewId(100);
    let argument_vreg = VirtualRegisterId(1);
    let tag_vreg = VirtualRegisterId(2);

    let mut analyses: Vec<FuncAnalysis> = (0..n).map(|_| empty_func_analysis()).collect();
    let mut externally_callable = vec![false; n];
    externally_callable[entry_index] = true;
    let local_safe = super::FunctionSetBuckets::new(n);

    // entry calls mid(v0 = Const(4)) and r_0(v_tag = Const(relay_codec)).
    analyses[entry_index]
        .vreg_qword
        .insert(argument_vreg, QwordSource::Const(4));
    analyses[entry_index]
        .vreg_qword
        .insert(tag_vreg, QwordSource::Const(relay_codec));
    analyses[entry_index].direct_calls.push(DirectCallInfo {
        callee_idx: mid_index,
        reg_args: vec![(v0, argument_vreg)],
        invocation_sites: Vec::new(),
    });
    analyses[entry_index].direct_calls.push(DirectCallInfo {
        callee_idx: relay_count,
        reg_args: vec![(v0, argument_vreg), (v_tag, tag_vreg)],
        invocation_sites: Vec::new(),
    });

    // mid forwards v0 to leaf.
    analyses[mid_index]
        .vreg_qword
        .insert(argument_vreg, QwordSource::EntryDirect(v0));
    analyses[mid_index].direct_calls.push(DirectCallInfo {
        callee_idx: leaf_index,
        reg_args: vec![(v0, argument_vreg)],
        invocation_sites: Vec::new(),
    });

    // Each intermediate relay r_k updates a distinct view on mid and forwards v_tag to r_{k+1}.
    // The final relay (index 1) passes v_tag into mid's v0, conflicting with Const(4) when
    // relay_codec != 4.
    for k in 0..relay_count {
        let idx = relay_count - k;
        analyses[idx]
            .vreg_qword
            .insert(argument_vreg, QwordSource::EntryDirect(v0));
        analyses[idx]
            .vreg_qword
            .insert(tag_vreg, QwordSource::EntryDirect(v_tag));
        if k + 1 < relay_count {
            let fresh_view = RegisterViewId((k + 1) as u16);
            analyses[idx].direct_calls.push(DirectCallInfo {
                callee_idx: mid_index,
                reg_args: vec![(v0, argument_vreg), (fresh_view, tag_vreg)],
                invocation_sites: Vec::new(),
            });
            analyses[idx].direct_calls.push(DirectCallInfo {
                callee_idx: idx - 1,
                reg_args: vec![(v0, argument_vreg), (v_tag, tag_vreg)],
                invocation_sites: Vec::new(),
            });
        } else {
            analyses[idx].direct_calls.push(DirectCallInfo {
                callee_idx: mid_index,
                reg_args: vec![(v0, tag_vreg)],
                invocation_sites: Vec::new(),
            });
        }
    }

    (analyses, externally_callable, local_safe)
}

#[test]
fn interprocedural_worklist_propagates_within_pop_cap_and_fails_closed_on_cap_overflow() {
    let leaf_index = 0usize;
    let v0 = RegisterViewId(0);

    // Positive twin: 6 relays keep mid within MAX_INTERPROCEDURAL_WORKLIST_POPS, so uniform
    // Const(4) propagates cleanly to leaf.
    let (analyses_ok, ext_ok, safe_ok) = build_relay_chain_scenario(6, 4);
    let no_mutated: super::FunctionSetBuckets<ParamPtrNode> = super::FunctionSetBuckets::new(0);
    let lattices_ok = propagate_interprocedural_const_lattices(
        &analyses_ok,
        &ext_ok,
        &safe_ok,
        &no_mutated,
        MAX_INTERPROCEDURAL_WORKLIST_POPS,
    );
    assert!(!lattices_ok.failed_closed);
    assert_eq!(
        resolve_qword(
            &analyses_ok,
            &ext_ok,
            &safe_ok,
            &no_mutated,
            &lattices_ok,
            leaf_index,
            QwordSource::EntryDirect(v0),
            4,
        ),
        ConstLattice::Const(4)
    );

    // Negative twin: 7 relays exhaust mid's pop cap right before the final relay widens
    // mid.v0 from Const(4) to Top. Failing closed must poison leaf.v0 to Top instead of
    // leaving the stale Const(4), while intraprocedural constants still resolve.
    let (analyses_cap, ext_cap, safe_cap) = build_relay_chain_scenario(7, 8);
    let lattices_cap = propagate_interprocedural_const_lattices(
        &analyses_cap,
        &ext_cap,
        &safe_cap,
        &no_mutated,
        MAX_INTERPROCEDURAL_WORKLIST_POPS,
    );
    assert!(lattices_cap.failed_closed);
    assert_eq!(
        lattices_cap.param_direct.get(leaf_index, v0),
        ConstLattice::Top
    );
    assert_eq!(
        resolve_qword(
            &analyses_cap,
            &ext_cap,
            &safe_cap,
            &no_mutated,
            &lattices_cap,
            leaf_index,
            QwordSource::EntryDirect(v0),
            4,
        ),
        ConstLattice::Top
    );
    assert_eq!(
        resolve_qword(
            &analyses_cap,
            &ext_cap,
            &safe_cap,
            &no_mutated,
            &lattices_cap,
            leaf_index,
            QwordSource::Const(4),
            4,
        ),
        ConstLattice::Const(4)
    );
}

#[test]
fn view_mutation_worklist_propagates_across_chains_and_cycles() {
    let v1 = ParamPtrNode::EntryView(RegisterViewId(1));
    let v2 = ParamPtrNode::IncomingDeref(2);
    let v3 = ParamPtrNode::EntryView(RegisterViewId(3));
    let v4 = ParamPtrNode::IncomingDirect(4);
    // fn0(v1) -> fn1(v2) -> fn2(v3); cycle fn1(v2) -> fn0(v1); unrelated fn0(v4) -> fn2(v4).
    let mut edges = vec![
        (0, v1, 1, v2),
        (1, v2, 2, v3),
        (1, v2, 0, v1),
        (0, v4, 2, v4),
    ];
    let mut mutated = super::FunctionSetBuckets::new(3);
    mutated.insert(2, v3);
    propagate_param_mutated_worklist(&mut edges, &mut mutated);
    assert!(mutated.contains(2, v3));
    assert!(mutated.contains(1, v2));
    assert!(mutated.contains(0, v1));
    assert!(!mutated.contains(0, v4));
    assert!(!mutated.contains(2, v4));
}

#[test]
fn resolve_qword_poisons_mutated_entry_view_and_incoming_params() {
    let v0 = RegisterViewId(0);
    let analyses = vec![empty_func_analysis()];
    let externally_callable = vec![false];
    let local_safe = super::FunctionSetBuckets::new(1);
    let mut lattices = super::InterproceduralCodecLattices::new(1, true);
    lattices.param_deref8.join(0, v0, ConstLattice::Const(4));
    lattices.incoming_direct8.join(0, 1, ConstLattice::Const(2));
    lattices.incoming_deref8.join(0, 2, ConstLattice::Const(8));

    let empty_mutated = super::FunctionSetBuckets::new(1);
    assert_eq!(
        resolve_qword(
            &analyses,
            &externally_callable,
            &local_safe,
            &empty_mutated,
            &lattices,
            0,
            QwordSource::EntryDeref8(v0),
            4,
        ),
        ConstLattice::Const(4)
    );
    assert_eq!(
        resolve_qword(
            &analyses,
            &externally_callable,
            &local_safe,
            &empty_mutated,
            &lattices,
            0,
            QwordSource::IncomingDirect8(1),
            4,
        ),
        ConstLattice::Const(2)
    );
    assert_eq!(
        resolve_qword(
            &analyses,
            &externally_callable,
            &local_safe,
            &empty_mutated,
            &lattices,
            0,
            QwordSource::IncomingDeref8(2),
            4,
        ),
        ConstLattice::Const(8)
    );

    let mut mutated = super::FunctionSetBuckets::new(1);
    mutated.insert(0, ParamPtrNode::EntryView(v0));
    mutated.insert(0, ParamPtrNode::IncomingDirect(1));
    mutated.insert(0, ParamPtrNode::IncomingDeref(2));
    assert_eq!(
        resolve_qword(
            &analyses,
            &externally_callable,
            &local_safe,
            &mutated,
            &lattices,
            0,
            QwordSource::EntryDeref8(v0),
            4,
        ),
        ConstLattice::Top
    );
    assert_eq!(
        resolve_qword(
            &analyses,
            &externally_callable,
            &local_safe,
            &mutated,
            &lattices,
            0,
            QwordSource::IncomingDirect8(1),
            4,
        ),
        ConstLattice::Top
    );
    assert_eq!(
        resolve_qword(
            &analyses,
            &externally_callable,
            &local_safe,
            &mutated,
            &lattices,
            0,
            QwordSource::IncomingDeref8(2),
            4,
        ),
        ConstLattice::Top
    );
}

#[test]
fn function_lattice_buckets_lazy_join_poison_and_fail_closed() {
    let mut buckets: super::FunctionLatticeBuckets<u32> = super::FunctionLatticeBuckets::new(3);
    assert!(buckets.heads.is_empty());
    assert_eq!(buckets.get(0, 7), ConstLattice::Bottom);
    assert!(!buckets.join(0, 7, ConstLattice::Bottom));
    assert!(!buckets.join(3, 7, ConstLattice::Const(4)));
    assert!(buckets.heads.is_empty());

    // Bottom -> Const(4) -> Const(4) (idempotent) -> Const(8) (widens to Top).
    assert!(buckets.join(1, 7, ConstLattice::Const(4)));
    assert!(!buckets.join(1, 7, ConstLattice::Const(4)));
    assert_eq!(buckets.get(1, 7), ConstLattice::Const(4));
    assert!(buckets.join(1, 9, ConstLattice::Const(2)));
    assert_eq!(buckets.get(1, 9), ConstLattice::Const(2));
    assert!(buckets.join(1, 7, ConstLattice::Const(8)));
    assert_eq!(buckets.get(1, 7), ConstLattice::Top);
    assert!(!buckets.join(1, 7, ConstLattice::Const(4)));

    // poison_all widens every populated node in one flat sweep.
    buckets.poison_all();
    assert_eq!(buckets.get(1, 9), ConstLattice::Top);
    assert_eq!(buckets.get(2, 9), ConstLattice::Bottom);
}

#[test]
fn function_set_buckets_lazy_insert_contains_and_fail_closed() {
    let mut sets: super::FunctionSetBuckets<u32> = super::FunctionSetBuckets::new(3);
    assert!(sets.heads.is_empty());
    assert!(!sets.contains(0, 5));
    assert!(!sets.insert(3, 5));
    assert!(sets.heads.is_empty());

    assert!(sets.insert(1, 5));
    assert!(!sets.insert(1, 5));
    assert!(sets.insert(1, 9));
    assert!(sets.contains(1, 5) && sets.contains(1, 9));
    assert!(!sets.contains(0, 5) && !sets.contains(2, 9));
    assert_eq!(sets.nodes.len(), 2);
}

#[test]
fn resolve_ptr_deref8_distinguishes_incoming_direct_from_incoming_deref() {
    let analyses = vec![empty_func_analysis()];
    let externally_callable = vec![false];
    let local_safe = super::FunctionSetBuckets::new(1);
    let mutated = super::FunctionSetBuckets::new(1);
    let mut lattices = super::InterproceduralCodecLattices::new(1, true);
    lattices.incoming_direct8.join(0, 0, ConstLattice::Const(2));
    lattices.incoming_deref8.join(0, 0, ConstLattice::Const(8));

    assert_eq!(
        resolve_ptr_deref8(
            &analyses,
            &externally_callable,
            &local_safe,
            &mutated,
            &lattices,
            0,
            PtrOriginKind::Incoming {
                parameter_index: 0,
                offset: 0,
            },
        ),
        ConstLattice::Const(2)
    );
    assert_eq!(
        resolve_ptr_deref8(
            &analyses,
            &externally_callable,
            &local_safe,
            &mutated,
            &lattices,
            0,
            PtrOriginKind::IncomingDeref {
                parameter_index: 0,
                offset: 0,
            },
        ),
        ConstLattice::Const(8)
    );
}

#[test]
fn analyze_function_tracks_outgoing_stack_ptr_escape_nonzero_offset_and_incoming_writes() {
    use register_model::RegisterOperandAccess;
    use selected_instructions::{
        FrameStorageSlotId, OutgoingArgumentSlotId, OutgoingArgumentSlotRole, SelectedBlock,
        SelectedBlockId, SelectedBlockOrigin, SelectedCallTarget, SelectedFunction,
        SelectedInstructionId, SelectedInstructionKind, SelectedInstructionProvenance,
        SelectedInstructionProvenanceData, SelectedOperand,
    };
    use semantic_vocabulary::{
        BlockId, IntegerSign, IntegerType, InvocationSite, MachineId, OperationId, ScalarType,
    };
    use target::NativeTarget;

    let env = register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
        .unwrap();
    let keys = env.selected_keys();
    let gpr_class = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let make_vreg = |id: u32| {
        plain_virtual_register(
            VirtualRegisterId(id),
            gpr_class,
            u64_ty,
            scratch_origin(id, 0),
        )
    };
    let make_inst = |id: u32,
                     kind: SelectedInstructionKind,
                     operands: Vec<SelectedOperand>,
                     prov: SelectedInstructionProvenance| {
        instruction_with_provenance(
            SelectedInstructionId(id),
            kind,
            keys.materialize_i64,
            operands.into(),
            prov,
        )
    };
    let def_op = |v: u32| {
        plain_register_operand(
            0,
            VirtualRegisterId(v),
            RegisterOperandAccess::Def,
            gpr_class,
        )
    };
    let use_op = |idx: u16, v: u32, fixed_view: Option<RegisterViewId>| SelectedOperand {
        operand: idx,
        virtual_register: VirtualRegisterId(v),
        class: gpr_class,
        access: RegisterOperandAccess::Use,
        fixed_view,
        tied_to: None,
        early_clobber: false,
    };

    let slot_ext_stack = test_local_slot(10);
    let slot_int_stack = test_local_slot(11);
    let slot_nonzero = test_local_slot(12);
    let ext_site = InvocationSite::Operation(OperationId::new(100).unwrap());
    let int_site = InvocationSite::Operation(OperationId::new(101).unwrap());
    let callee_machine = MachineId::new(2).unwrap();
    let view0 = RegisterViewId(0);

    let instructions = vec![
        // Local 10 passed on stack to an unmatched/external call -> must escape.
        make_inst(
            0,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_ext_stack).into(),
                byte_offset: 0,
            },
            vec![def_op(0)],
            SelectedInstructionProvenance::default(),
        ),
        make_inst(
            1,
            SelectedInstructionKind::Store64 {
                slot: FrameStorageSlotId::Outgoing(OutgoingArgumentSlotId {
                    invocation_site: ext_site,
                    argument_index: 0,
                    role: OutgoingArgumentSlotRole::Argument,
                })
                .into(),
                byte_offset: 0,
            },
            vec![use_op(0, 0, None)],
            SelectedInstructionProvenance::default(),
        ),
        // Local 11 passed on stack to matched internal callee -> recorded in local_passed_to_call.
        make_inst(
            2,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_int_stack).into(),
                byte_offset: 0,
            },
            vec![def_op(1)],
            SelectedInstructionProvenance::default(),
        ),
        make_inst(
            3,
            SelectedInstructionKind::Store64 {
                slot: FrameStorageSlotId::Outgoing(OutgoingArgumentSlotId {
                    invocation_site: int_site,
                    argument_index: 3,
                    role: OutgoingArgumentSlotRole::Argument,
                })
                .into(),
                byte_offset: 0,
            },
            vec![use_op(0, 1, None)],
            SelectedInstructionProvenance::default(),
        ),
        // Local 12 passed at nonzero offset (+8) in register to internal callee -> must escape.
        make_inst(
            4,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_nonzero).into(),
                byte_offset: 8,
            },
            vec![def_op(2)],
            SelectedInstructionProvenance::default(),
        ),
        make_inst(
            5,
            SelectedInstructionKind::CallUnit {
                target: SelectedCallTarget::Machine(callee_machine),
            },
            vec![use_op(0, 2, Some(view0))],
            SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                operations: vec![OperationId::new(101).unwrap()],
                ..SelectedInstructionProvenanceData::default()
            }),
        ),
        // Incoming parameter 4 written directly at offset 8 -> marks IncomingDirect(4) mutated.
        make_inst(
            6,
            SelectedInstructionKind::MaterializeI64 {
                value: selected_instructions::SelectedInt64Immediate::unsigned(8),
            },
            vec![def_op(3)],
            SelectedInstructionProvenance::default(),
        ),
        make_inst(
            7,
            SelectedInstructionKind::Store64 {
                slot: FrameStorageSlotId::Incoming {
                    parameter_index: 4,
                    abi_stack_byte_offset: 0,
                }
                .into(),
                byte_offset: 8,
            },
            vec![use_op(0, 3, None)],
            SelectedInstructionProvenance::default(),
        ),
        // Incoming parameter 5 dereferenced at offset 0 and written at offset 8 -> marks IncomingDeref(5) mutated.
        make_inst(
            8,
            SelectedInstructionKind::Load64Frame {
                slot: FrameStorageSlotId::Incoming {
                    parameter_index: 5,
                    abi_stack_byte_offset: 16,
                }
                .into(),
                byte_offset: 0,
            },
            vec![def_op(4)],
            SelectedInstructionProvenance::default(),
        ),
        make_inst(
            9,
            SelectedInstructionKind::Store {
                byte_offset: 8,
                byte_size: 8,
            },
            vec![use_op(0, 4, None), use_op(1, 3, None)],
            SelectedInstructionProvenance::default(),
        ),
    ];

    let entry_id = SelectedBlockId(0);
    let term = return_terminator(
        make_inst(
            10,
            SelectedInstructionKind::ReturnUnit,
            Vec::new(),
            SelectedInstructionProvenance::default(),
        ),
        1,
    );
    let function = SelectedFunction {
        contracts: std::sync::Arc::new(empty_contracts(
            MachineId::new(1).unwrap(),
            (0..5).map(make_vreg).collect(),
        )),
        entry_block: entry_id,
        blocks: selected_instructions::SelectedBlocks::from(vec![SelectedBlock {
            id: entry_id,
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions,
            terminator: term,
        }]),
    };

    let mut machine_to_index: FlatMap<MachineId, usize> = FlatMap::new();
    machine_to_index.insert(MachineId::new(1).unwrap(), 0);
    machine_to_index.insert(callee_machine, 1);

    let analysis = super::analyze_function(&function, &machine_to_index);
    assert!(analysis.local_escaped_mutably.contains(&slot_ext_stack));
    assert!(!analysis.local_escaped_mutably.contains(&slot_int_stack));
    assert_eq!(
        analysis.local_passed_to_call.get(&slot_int_stack),
        Some(&vec![(1usize, ParamPtrNode::IncomingDeref(3))])
    );
    assert!(analysis.local_escaped_mutably.contains(&slot_nonzero));
    assert!(
        analysis
            .param_mutated_at_8
            .contains(&ParamPtrNode::IncomingDirect(4))
    );
    assert!(
        analysis
            .param_mutated_at_8
            .contains(&ParamPtrNode::IncomingDeref(5))
    );
}

#[test]
fn unaligned_eight_byte_known_store_invalidates_overlapping_qword_and_escapes() {
    let slot = test_local_slot(1);
    let mut local_qwords: FlatMap<(LocalStorageSlotId, u32), QwordLattice> = FlatMap::new();
    let mut escaped: FlatSet<LocalStorageSlotId> = FlatSet::new();

    record_local_store_into(
        slot,
        8,
        8,
        Some(QwordSource::Const(4)),
        &mut local_qwords,
        &mut escaped,
    );
    assert_eq!(
        local_qwords.get(&(slot, 8)),
        Some(&QwordLattice::Known(QwordSource::Const(4)))
    );
    assert!(!escaped.contains(&slot));

    // Unaligned 8-byte known store at offset 4 overwrites bytes [8, 12): must poison (slot, 8) and escape.
    record_local_store_into(
        slot,
        4,
        8,
        Some(QwordSource::Const(0)),
        &mut local_qwords,
        &mut escaped,
    );
    assert_eq!(local_qwords.get(&(slot, 8)), Some(&QwordLattice::Top));
    assert!(escaped.contains(&slot));
}

#[test]
fn zero_overflowing_and_wide_local_stores_fail_closed_and_escape() {
    let slot_zero = test_local_slot(2);
    let slot_wide = test_local_slot(3);
    let slot_ovf = test_local_slot(4);
    let mut local_qwords: FlatMap<(LocalStorageSlotId, u32), QwordLattice> = FlatMap::new();
    let mut escaped: FlatSet<LocalStorageSlotId> = FlatSet::new();

    record_local_store_into(
        slot_zero,
        8,
        8,
        Some(QwordSource::Const(4)),
        &mut local_qwords,
        &mut escaped,
    );
    record_local_store_into(slot_zero, 8, 0, None, &mut local_qwords, &mut escaped);
    assert_eq!(local_qwords.get(&(slot_zero, 8)), Some(&QwordLattice::Top));
    assert!(escaped.contains(&slot_zero));

    // Wide store (> 256 bytes) caps aligned insertions and escapes the slot.
    record_local_store_into(slot_wide, 0, 512, None, &mut local_qwords, &mut escaped);
    assert!(escaped.contains(&slot_wide));

    // Overflowing offset + byte_size escapes the slot.
    record_local_store_into(
        slot_ovf,
        u32::MAX - 3,
        8,
        None,
        &mut local_qwords,
        &mut escaped,
    );
    assert!(escaped.contains(&slot_ovf));
}

#[test]
fn entry_view_offset_8_overlap_handles_exact_u64_and_zero_width() {
    assert!(store_overlaps_entry_view_offset_8(0, 8, 8));
    assert!(store_overlaps_entry_view_offset_8(4, 0, 8));
    assert!(!store_overlaps_entry_view_offset_8(0, 0, 8));
    assert!(!store_overlaps_entry_view_offset_8(0, 16, 8));
    assert!(store_overlaps_entry_view_offset_8(0, 0, 0));
    assert!(!store_overlaps_entry_view_offset_8(u32::MAX, 1, 8));
}

#[test]
fn edge_terminator_and_address_binding_escape_local_pointers() {
    use register_model::RegisterOperandAccess;
    use selected_instructions::{
        FrameStorageSlotId, SelectedAddressBase, SelectedBlockId, SelectedFunction,
        SelectedInstructionId, SelectedInstructionKind, SelectedOperand, SelectedStructuralBinding,
        SelectedStructuralTransport, SelectedSuccessor, SelectedTerminator, SelectedValueBinding,
        SelectedValueTransport,
    };
    use semantic_vocabulary::{MachineId, PlaceId, ScalarType, ValueId};

    let env = register_environment::baseline_target_register_environment(
        target::NativeTarget::linux_x64(),
    )
    .unwrap();
    let keys = env.selected_keys();
    let frame_key = keys.frame_address.unwrap();
    let gpr_class = env.constraint(frame_key).unwrap().operands[0].class;

    let slot_edge_argument = test_local_slot(20);
    let slot_addr_base = test_local_slot(21);
    let slot_addr_dest = test_local_slot(22);
    let slot_return_pointer = test_local_slot(23);
    let slot_clean = test_local_slot(24);

    let def_op = |vreg: u32| {
        plain_register_operand(
            0,
            VirtualRegisterId(vreg),
            RegisterOperandAccess::Def,
            gpr_class,
        )
    };
    let use_op = |vreg: u32| {
        plain_register_operand(
            0,
            VirtualRegisterId(vreg),
            RegisterOperandAccess::Use,
            gpr_class,
        )
    };
    let mk_inst = |id: u32, kind: SelectedInstructionKind, operands: Vec<SelectedOperand>| {
        plain_instruction(SelectedInstructionId(id), kind, frame_key, operands.into())
    };

    let b0 = block_from_raw_ids(
        0,
        1,
        vec![
            mk_inst(
                0,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot_edge_argument).into(),
                    byte_offset: 0,
                },
                vec![def_op(0)],
            ),
            mk_inst(
                1,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot_return_pointer).into(),
                    byte_offset: 0,
                },
                vec![def_op(1)],
            ),
            mk_inst(
                2,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot_clean).into(),
                    byte_offset: 0,
                },
                vec![def_op(2)],
            ),
        ],
        SelectedTerminator::Jump {
            instruction: mk_inst(3, SelectedInstructionKind::Jump, vec![]),
            successor: SelectedSuccessor {
                bindings: vec![SelectedValueBinding {
                    semantic: operation_operands::values::ValueBinding {
                        argument: ValueId::new(1).unwrap(),
                        parameter: ValueId::new(2).unwrap(),
                        scalar_type: ScalarType::Integer(
                            semantic_vocabulary::IntegerType::new(
                                semantic_vocabulary::IntegerSign::Unsigned,
                                64,
                            )
                            .unwrap(),
                        ),
                    },
                    transport: SelectedValueTransport::Registers {
                        argument: VirtualRegisterId(0),
                        parameter: VirtualRegisterId(3),
                    },
                }],
                structural_bindings: vec![SelectedStructuralBinding {
                    semantic: operation_operands::values::AbstractStructuralBinding {
                        parameter: PlaceId::new(22).unwrap(),
                        argument: terminal_psi::StructuralArgument::whole(
                            PlaceId::new(21).unwrap(),
                            terminal_psi::StructuralAccess::SharedBorrow,
                        ),
                    },
                    transport: SelectedStructuralTransport::Address {
                        base: SelectedAddressBase::Local(slot_addr_base),
                        byte_offset: 0,
                        byte_count: 16,
                        destination: slot_addr_dest,
                    },
                    source_indices: vec![],
                }],
                ..successor_from_raw_ids(1, 2, 1)
            },
        },
    );
    let b1 = block_from_raw_ids(
        1,
        2,
        vec![],
        return_terminator(
            mk_inst(4, SelectedInstructionKind::ReturnScalar, vec![use_op(1)]),
            2,
        ),
    );

    let function = SelectedFunction {
        contracts: std::sync::Arc::new(empty_contracts(MachineId::new(1).unwrap(), vec![])),
        entry_block: SelectedBlockId(0),
        blocks: vec![b0, b1].into(),
    };

    let analysis = super::analyze_function(&function, &FlatMap::new());
    assert!(
        analysis.local_escaped_mutably.contains(&slot_edge_argument),
        "pointer passed through successor Argument binding must escape"
    );
    assert!(
        analysis.local_escaped_mutably.contains(&slot_addr_base),
        "Local base published by Address structural binding must escape"
    );
    assert!(
        analysis.local_escaped_mutably.contains(&slot_addr_dest),
        "destination written by Address structural binding must escape"
    );
    assert!(
        analysis
            .local_escaped_mutably
            .contains(&slot_return_pointer),
        "pointer returned by ReturnScalar terminator must escape"
    );
    assert!(
        !analysis.local_escaped_mutably.contains(&slot_clean),
        "control local slot without escaping pointer stays unescaped"
    );
}

#[test]
fn analyze_function_counts_activation_owner_terminator_and_edge_parameter_defs() {
    use operation_evidence::provenance::ValueDefinitionSite;
    use register_environment::baseline_target_register_environment;
    use register_model::{RegisterConstraintKey, RegisterOperandAccess};
    use selected_instructions::{
        SelectedBlockId, SelectedCaseDispatchSource, SelectedCasePayloadBinding,
        SelectedCasePayloadTransport, SelectedFunction, SelectedInstructionId,
        SelectedInstructionKind, SelectedOperand, SelectedStructuralCaseEdge, SelectedSuccessor,
        SelectedTerminator, SelectedValueBinding, SelectedValueTransport, VirtualRegisterOrigin,
    };
    use semantic_vocabulary::{
        BlockId, ClosedScalarType, MachineId, PlaceId, ScalarType, StructuralCaseId,
        StructuralFieldId, ValueId,
    };
    use target::NativeTarget;
    use target_vocabulary::{LegalizedStructuralCasePayload, LegalizedValueDefinition};

    let env = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    let keys = env.selected_keys();
    let gpr_class = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
    let mat_key = keys.materialize_i64;
    let jump_key = keys.jump;

    let u64_ty = ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
            .unwrap(),
    );

    let def_op = |vreg: u32| {
        plain_register_operand(
            0,
            VirtualRegisterId(vreg),
            RegisterOperandAccess::Def,
            gpr_class,
        )
    };
    let mk_inst = |id: u32,
                   key: RegisterConstraintKey,
                   kind: SelectedInstructionKind,
                   operands: Vec<SelectedOperand>| {
        plain_instruction(SelectedInstructionId(id), kind, key, operands.into())
    };
    let mk_vreg = |id: u32, origin: VirtualRegisterOrigin| {
        plain_virtual_register(VirtualRegisterId(id), gpr_class, u64_ty, origin)
    };
    // v0: true single-def constant (positive twin)
    // v1: ActivationOwner also written by MaterializeI64 (negative twin)
    // v2: written by MaterializeI64 and also by terminator Def (negative twin)
    // v3: written by MaterializeI64 and also by successor edge Parameter (negative twin)
    // v4: written by MaterializeI64 and also by structural CaseParameter (negative twin)
    let b0 = block_from_raw_ids(
        0,
        1,
        vec![
            mk_inst(
                0,
                mat_key,
                SelectedInstructionKind::MaterializeI64 {
                    value: selected_instructions::SelectedInt64Immediate::unsigned(10),
                },
                vec![def_op(0)],
            ),
            mk_inst(
                1,
                mat_key,
                SelectedInstructionKind::MaterializeI64 {
                    value: selected_instructions::SelectedInt64Immediate::unsigned(11),
                },
                vec![def_op(1)],
            ),
            mk_inst(
                2,
                mat_key,
                SelectedInstructionKind::MaterializeI64 {
                    value: selected_instructions::SelectedInt64Immediate::unsigned(12),
                },
                vec![def_op(2)],
            ),
            mk_inst(
                3,
                mat_key,
                SelectedInstructionKind::MaterializeI64 {
                    value: selected_instructions::SelectedInt64Immediate::unsigned(13),
                },
                vec![def_op(3)],
            ),
            mk_inst(
                4,
                mat_key,
                SelectedInstructionKind::MaterializeI64 {
                    value: selected_instructions::SelectedInt64Immediate::unsigned(14),
                },
                vec![def_op(4)],
            ),
        ],
        SelectedTerminator::Jump {
            instruction: mk_inst(5, jump_key, SelectedInstructionKind::Jump, vec![def_op(2)]),
            successor: SelectedSuccessor {
                bindings: vec![SelectedValueBinding {
                    semantic: operation_operands::values::ValueBinding {
                        argument: ValueId::new(1).unwrap(),
                        parameter: ValueId::new(2).unwrap(),
                        scalar_type: u64_ty,
                    },
                    transport: SelectedValueTransport::Registers {
                        argument: VirtualRegisterId(0),
                        parameter: VirtualRegisterId(3),
                    },
                }],
                structural_case: Some(SelectedStructuralCaseEdge {
                    source: SelectedCaseDispatchSource::Borrowed {
                        place: PlaceId::new(1).unwrap(),
                        pointer: VirtualRegisterId(0),
                        byte_size: 8,
                    },
                    case: StructuralCaseId::new(1).unwrap(),
                    case_tag: 0,
                    payloads: vec![SelectedCasePayloadBinding {
                        semantic: LegalizedStructuralCasePayload {
                            field: StructuralFieldId::new(1).unwrap(),
                            field_byte_offset: 0,
                            parameter: LegalizedValueDefinition {
                                value: ValueId::new(3).unwrap(),
                                scalar_type: ClosedScalarType::BooleanBits(
                                    semantic_vocabulary::BooleanWidth::BYTE,
                                ),
                                definition_site: ValueDefinitionSite::BlockParameter {
                                    block: BlockId::new(2).unwrap(),
                                    position: 0,
                                },
                            },
                        },
                        transport: SelectedCasePayloadTransport::Registers {
                            argument: VirtualRegisterId(0),
                            parameter: VirtualRegisterId(4),
                        },
                    }],
                    cleanup_actions: vec![],
                }),
                ..successor_from_raw_ids(1, 2, 1)
            },
        },
    );
    let b1 = block_from_raw_ids(
        1,
        2,
        vec![],
        return_terminator(
            mk_inst(
                6,
                keys.return_unit,
                SelectedInstructionKind::ReturnUnit,
                vec![],
            ),
            2,
        ),
    );

    let function = SelectedFunction {
        contracts: std::sync::Arc::new(empty_contracts(
            MachineId::new(1).unwrap(),
            vec![
                mk_vreg(0, scratch_origin(0, 0)),
                mk_vreg(1, VirtualRegisterOrigin::ActivationOwner),
                mk_vreg(2, scratch_origin(2, 0)),
                mk_vreg(3, scratch_origin(3, 0)),
                mk_vreg(4, scratch_origin(4, 0)),
            ],
        )),
        entry_block: SelectedBlockId(0),
        blocks: vec![b0, b1].into(),
    };

    let analysis = super::analyze_function(&function, &FlatMap::new());
    assert_eq!(
        analysis.const_gpr.get(&VirtualRegisterId(0)).copied(),
        Some(10),
        "true single-def constant must remain available"
    );
    assert_eq!(
        analysis.const_gpr.get(&VirtualRegisterId(1)).copied(),
        None,
        "ActivationOwner redefined by an instruction must not be treated as SSA"
    );
    assert_eq!(
        analysis.const_gpr.get(&VirtualRegisterId(2)).copied(),
        None,
        "vreg redefined by terminator Def must not be treated as SSA"
    );
    assert_eq!(
        analysis.const_gpr.get(&VirtualRegisterId(3)).copied(),
        None,
        "vreg redefined by edge Parameter must not be treated as SSA"
    );
    assert_eq!(
        analysis.const_gpr.get(&VirtualRegisterId(4)).copied(),
        None,
        "vreg redefined by structural CaseParameter must not be treated as SSA"
    );
}

#[test]
fn analyze_function_handles_store_encoded_scalar_multi_hop_copies_non_ssa_copy_and_outgoing_addr() {
    use register_model::RegisterOperandAccess;
    use selected_instructions::{
        FrameStorageSlotId, OutgoingArgumentSlotId, OutgoingArgumentSlotRole, SelectedBlockId,
        SelectedFunction, SelectedInstructionId, SelectedInstructionKind, SelectedOperand,
        VirtualRegister,
    };
    use semantic_vocabulary::{
        IntegerSign, IntegerType, InvocationSite, MachineId, OperationId, ScalarType,
    };
    use target::NativeTarget;

    let env = register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
        .unwrap();
    let keys = env.selected_keys();
    let gpr_class = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    let make_vreg = |id: u32, entry_fixed_view: Option<RegisterViewId>| VirtualRegister {
        id: VirtualRegisterId(id),
        scalar_type: u64_ty,
        class: gpr_class,
        origin: scratch_origin(id, 0),
        definition_site: None,
        entry_fixed_view,
    };
    let make_inst = |id: u32, kind: SelectedInstructionKind, operands: Vec<SelectedOperand>| {
        plain_instruction(
            SelectedInstructionId(id),
            kind,
            keys.materialize_i64,
            operands.into(),
        )
    };
    let def_op = |idx: u16, v: u32| {
        plain_register_operand(
            idx,
            VirtualRegisterId(v),
            RegisterOperandAccess::Def,
            gpr_class,
        )
    };
    let use_op = |idx: u16, v: u32| {
        plain_register_operand(
            idx,
            VirtualRegisterId(v),
            RegisterOperandAccess::Use,
            gpr_class,
        )
    };

    let slot_store_enc_target = test_local_slot(30);
    let slot_store_enc_val = test_local_slot(31);
    let slot_multi_hop = test_local_slot(32);
    let slot_non_ssa_copy = test_local_slot(33);
    let entry_view = RegisterViewId(0);
    let out_site = InvocationSite::Operation(OperationId::new(200).unwrap());

    // v0: EntryView(0)
    // v1: FrameAddress(slot_store_enc_target)
    // v2: FrameAddress(slot_store_enc_val)
    // v3: FrameAddress(slot_multi_hop)
    // v4: CopyI64(v3) [placed AFTER v5 = CopyI64(v4) to test reverse multi-hop worklist]
    // v5: CopyI64(v4)
    // v6: FrameAddress(slot_non_ssa_copy)
    // v7: multi-def destination (defined twice)
    // v8: MaterializeI64(4)
    // v9: MaterializeI64(8)
    // v10: FrameAddress(Outgoing(out_site, 0))
    // v11, v12, v13: StoreEncodedScalar scratches
    let instructions = vec![
        make_inst(
            0,
            SelectedInstructionKind::MaterializeI64 {
                value: selected_instructions::SelectedInt64Immediate::unsigned(4),
            },
            vec![def_op(0, 8)],
        ),
        make_inst(
            1,
            SelectedInstructionKind::MaterializeI64 {
                value: selected_instructions::SelectedInt64Immediate::unsigned(8),
            },
            vec![def_op(0, 9)],
        ),
        make_inst(
            2,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_store_enc_target).into(),
                byte_offset: 0,
            },
            vec![def_op(0, 1)],
        ),
        make_inst(
            3,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_store_enc_val).into(),
                byte_offset: 0,
            },
            vec![def_op(0, 2)],
        ),
        // StoreEncodedScalar writing to `slot_store_enc_target` with value `slot_store_enc_val`:
        // must mark BOTH slots mutably escaped.
        make_inst(
            4,
            SelectedInstructionKind::StoreEncodedScalar,
            vec![
                use_op(0, 1),
                use_op(1, 8),
                use_op(2, 2),
                def_op(3, 11),
                def_op(4, 12),
                def_op(5, 13),
            ],
        ),
        // StoreEncodedScalar writing through EntryView(0): must mark EntryView(0) mutated at 8.
        make_inst(
            5,
            SelectedInstructionKind::StoreEncodedScalar,
            vec![
                use_op(0, 0),
                use_op(1, 8),
                use_op(2, 9),
                def_op(3, 11),
                def_op(4, 12),
                def_op(5, 13),
            ],
        ),
        // Reverse-ordered 2-hop chain v3 -> v4 -> v5 (+8) then Store(v5, 8) after Store(v3+8, 4):
        // must propagate v5 = Local(slot_multi_hop, 8) and widen (slot_multi_hop, 8) to Top.
        make_inst(
            6,
            SelectedInstructionKind::AddressOffset { byte_offset: 8 },
            vec![use_op(0, 4), def_op(1, 5)],
        ),
        make_inst(
            7,
            SelectedInstructionKind::CopyI64,
            vec![use_op(0, 3), def_op(1, 4)],
        ),
        make_inst(
            8,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_multi_hop).into(),
                byte_offset: 0,
            },
            vec![def_op(0, 3)],
        ),
        make_inst(
            9,
            SelectedInstructionKind::Store {
                byte_offset: 8,
                byte_size: 8,
            },
            vec![use_op(0, 3), use_op(1, 8)],
        ),
        make_inst(
            10,
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 8,
            },
            vec![use_op(0, 5), use_op(1, 9)],
        ),
        // CopyI64 of local pointer into a multi-def vreg (v7) must mark slot_non_ssa_copy escaped.
        make_inst(
            11,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_non_ssa_copy).into(),
                byte_offset: 0,
            },
            vec![def_op(0, 6)],
        ),
        make_inst(
            12,
            SelectedInstructionKind::CopyI64,
            vec![use_op(0, 6), def_op(1, 7)],
        ),
        make_inst(
            13,
            SelectedInstructionKind::CopyI64,
            vec![use_op(0, 8), def_op(1, 7)],
        ),
        // Store64(Outgoing(out_site, 0), +8, 4) followed by FrameAddress(Outgoing(out_site, 0)):
        // must poison outgoing_qwords[(out_site, 0, 8)] to Top.
        make_inst(
            14,
            SelectedInstructionKind::Store64 {
                slot: FrameStorageSlotId::Outgoing(OutgoingArgumentSlotId {
                    invocation_site: out_site,
                    argument_index: 0,
                    role: OutgoingArgumentSlotRole::Argument,
                })
                .into(),
                byte_offset: 8,
            },
            vec![use_op(0, 8)],
        ),
        make_inst(
            15,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Outgoing(OutgoingArgumentSlotId {
                    invocation_site: out_site,
                    argument_index: 0,
                    role: OutgoingArgumentSlotRole::Argument,
                })
                .into(),
                byte_offset: 0,
            },
            vec![def_op(0, 10)],
        ),
    ];

    let mut virtual_registers: Vec<VirtualRegister> =
        (0..14).map(|id| make_vreg(id, None)).collect();
    virtual_registers[0].entry_fixed_view = Some(entry_view);

    let function = SelectedFunction {
        contracts: std::sync::Arc::new(empty_contracts(
            MachineId::new(1).unwrap(),
            virtual_registers,
        )),
        entry_block: SelectedBlockId(0),
        blocks: selected_instructions::SelectedBlocks::from(vec![block_from_raw_ids(
            0,
            1,
            instructions,
            return_terminator(
                make_inst(16, SelectedInstructionKind::ReturnUnit, Vec::new()),
                1,
            ),
        )]),
    };

    let analysis = super::analyze_function(&function, &FlatMap::new());
    assert!(
        analysis
            .local_escaped_mutably
            .contains(&slot_store_enc_target),
        "StoreEncodedScalar target local slot must be marked escaped"
    );
    assert!(
        analysis.local_escaped_mutably.contains(&slot_store_enc_val),
        "local pointer stored by StoreEncodedScalar must be marked escaped"
    );
    assert!(
        analysis
            .param_mutated_at_8
            .contains(&ParamPtrNode::EntryView(entry_view)),
        "StoreEncodedScalar writing through EntryView must mark EntryView mutated"
    );
    assert_eq!(
        analysis.local_qwords.get(&(slot_multi_hop, 8)),
        Some(&QwordLattice::Top),
        "reverse multi-hop CopyI64/AddressOffset store must widen (slot_multi_hop, 8) to Top"
    );
    assert!(
        analysis.local_escaped_mutably.contains(&slot_non_ssa_copy),
        "CopyI64 of local pointer into multi-def register must escape slot"
    );
    assert_eq!(
        analysis.outgoing_qwords.get(&(out_site, 0, 8)),
        Some(&QwordLattice::Top),
        "FrameAddress(Outgoing) must poison outgoing_qwords to Top"
    );
}

#[test]
fn analyze_function_records_call_aggregate_and_tail_call_as_untracked_callees() {
    use selected_instructions::{
        SelectedBlockId, SelectedCallTarget, SelectedFunction, SelectedInstructionId,
        SelectedInstructionKind, SelectedTerminator,
    };
    use semantic_vocabulary::{EdgeId, MachineId};
    use target::NativeTarget;

    let env = register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
        .unwrap();
    let keys = env.selected_keys();
    let callee_agg = MachineId::new(2).unwrap();
    let callee_tail = MachineId::new(3).unwrap();
    let make_inst = |id: u32, kind: SelectedInstructionKind| {
        instruction_without_operands(SelectedInstructionId(id), kind, keys.return_unit)
    };

    let function = SelectedFunction {
        contracts: std::sync::Arc::new(empty_contracts(MachineId::new(1).unwrap(), Vec::new())),
        entry_block: SelectedBlockId(0),
        blocks: selected_instructions::SelectedBlocks::from(vec![block_from_raw_ids(
            0,
            1,
            vec![make_inst(
                0,
                SelectedInstructionKind::CallAggregate {
                    target: SelectedCallTarget::Machine(callee_agg),
                },
            )],
            SelectedTerminator::TailCall {
                instruction: make_inst(
                    1,
                    SelectedInstructionKind::TailCall {
                        target: SelectedCallTarget::Machine(callee_tail),
                    },
                ),
                psi_return_edge: EdgeId::new(1).unwrap(),
            },
        )]),
    };

    let mut machine_to_index: FlatMap<MachineId, usize> = FlatMap::new();
    machine_to_index.insert(MachineId::new(1).unwrap(), 0);
    machine_to_index.insert(callee_agg, 1);
    machine_to_index.insert(callee_tail, 2);

    let analysis = super::analyze_function(&function, &machine_to_index);
    assert!(
        analysis.untracked_direct_callees.contains(&1),
        "CallAggregate target must be recorded as an untracked direct callee"
    );
    assert!(
        analysis.untracked_direct_callees.contains(&2),
        "TailCall terminator target must be recorded as an untracked direct callee"
    );
}

#[test]
fn local_slot_passed_to_callee_protects_only_offset_8_not_other_offsets() {
    let slot_called = test_local_slot(1);
    let slot_uncalled = test_local_slot(2);
    let mut caller = empty_func_analysis();
    caller
        .local_qwords
        .insert((slot_called, 0), QwordLattice::Known(QwordSource::Const(4)));
    caller
        .local_qwords
        .insert((slot_called, 8), QwordLattice::Known(QwordSource::Const(8)));
    caller.local_passed_to_call.insert(
        slot_called,
        vec![(1, ParamPtrNode::EntryView(RegisterViewId(0)))],
    );
    caller.local_qwords.insert(
        (slot_uncalled, 0),
        QwordLattice::Known(QwordSource::Const(4)),
    );

    let callee = empty_func_analysis();
    let analyses = vec![caller, callee];
    let externally_callable = vec![true, false];
    let mut local_safe = super::FunctionSetBuckets::new(2);
    local_safe.insert(0, slot_called);
    local_safe.insert(0, slot_uncalled);
    let no_mutated: super::FunctionSetBuckets<ParamPtrNode> = super::FunctionSetBuckets::new(0);
    let lattices = super::InterproceduralCodecLattices::new(2, false);

    assert_eq!(
        resolve_qword(
            &analyses,
            &externally_callable,
            &local_safe,
            &no_mutated,
            &lattices,
            0,
            QwordSource::LocalSlot(slot_called, 8),
            4,
        ),
        ConstLattice::Const(8),
        "offset 8 of a local slot passed to a non-mutating callee remains provably constant"
    );
    assert_eq!(
        resolve_qword(
            &analyses,
            &externally_callable,
            &local_safe,
            &no_mutated,
            &lattices,
            0,
            QwordSource::LocalSlot(slot_called, 0),
            4,
        ),
        ConstLattice::Top,
        "non-offset-8 bytes of a local slot passed to a callee must fail closed to Top"
    );
    assert_eq!(
        resolve_qword(
            &analyses,
            &externally_callable,
            &local_safe,
            &no_mutated,
            &lattices,
            0,
            QwordSource::LocalSlot(slot_uncalled, 0),
            4,
        ),
        ConstLattice::Const(4),
        "non-offset-8 bytes of a local slot never passed to any call remain constant"
    );
}

#[test]
fn derived_pointer_through_pure_alu_escapes_local_slot_while_address_offset_does_not() {
    use selected_instructions::{
        FrameStorageSlotId, SelectedBlockId, SelectedFunction, SelectedFunctionContracts,
        SelectedInstructionId, SelectedInstructionKind, SelectedLocalStorageSlot,
    };
    use semantic_vocabulary::{IntegerSign, IntegerType, MachineId, ScalarType};
    use target::NativeTarget;

    let env = register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
        .unwrap();
    let keys = env.selected_keys();
    let fa_key = keys.frame_address.unwrap();
    let fa_row = env.constraint(fa_key).unwrap();
    let add_key = keys.add_i64;
    let add_row = env.constraint(add_key).unwrap();
    let off_key = keys.address_offset.unwrap();
    let off_row = env.constraint(off_key).unwrap();
    let ret_key = keys.return_unit;
    let gpr = fa_row.operands[0].class;
    let i64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap());
    let slot = test_local_slot(7);

    let build = |derive_ptr: bool| {
        let dyn_off = VirtualRegisterId(0);
        let p_slot = VirtualRegisterId(1);
        let p_derived = VirtualRegisterId(2);
        let mut instructions = vec![instruction_from_constraint_row(
            SelectedInstructionId(0),
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot).into(),
                byte_offset: 0,
            },
            fa_key,
            (super::make_operands(fa_row, &[p_slot])).into(),
            fa_row,
        )];
        if derive_ptr {
            instructions.push(instruction_from_constraint_row(
                SelectedInstructionId(1),
                SelectedInstructionKind::WrappingAddI64,
                add_key,
                (super::make_operands(add_row, &[p_slot, dyn_off, p_derived])).into(),
                add_row,
            ));
        } else {
            instructions.push(instruction_from_constraint_row(
                SelectedInstructionId(1),
                SelectedInstructionKind::AddressOffset { byte_offset: 8 },
                off_key,
                (super::make_operands(off_row, &[p_slot, p_derived])).into(),
                off_row,
            ));
        }
        let function = SelectedFunction {
            contracts: std::sync::Arc::new(SelectedFunctionContracts {
                local_storage_slots: vec![SelectedLocalStorageSlot {
                    id: slot,
                    byte_size: 16,
                    alignment: 8,
                    reason: selected_instructions::StackSlotReason::for_test_slot(slot),
                }],
                ..empty_contracts(
                    MachineId::new(1).unwrap(),
                    vec![
                        plain_virtual_register(dyn_off, gpr, i64_ty, entry_origin(0, 1)),
                        plain_virtual_register(p_slot, gpr, i64_ty, scratch_origin(0, 0)),
                        plain_virtual_register(p_derived, gpr, i64_ty, scratch_origin(1, 2)),
                    ],
                )
            }),
            entry_block: SelectedBlockId(0),
            blocks: selected_instructions::SelectedBlocks::from(vec![block_from_raw_ids(
                0,
                1,
                instructions,
                return_unit_terminator(2, ret_key, 1),
            )]),
        };
        let machine_to_index: FlatMap<MachineId, usize> = FlatMap::new();
        super::analyze_function(&function, &machine_to_index)
    };

    assert!(
        build(true).local_escaped_mutably.contains(&slot),
        "WrappingAddI64 deriving an untracked pointer from FrameAddress must mark the local slot escaped"
    );
    assert!(
        !build(false).local_escaped_mutably.contains(&slot),
        "tracked AddressOffset derives a known pointer origin and must not escape the slot"
    );
}

#[test]
fn unaligned_outgoing_store64_poisons_both_offset_0_and_offset_8() {
    use selected_instructions::{
        FrameStorageSlotId, OutgoingArgumentSlotId, OutgoingArgumentSlotRole, SelectedBlockId,
        SelectedFunction, SelectedFunctionContracts, SelectedInstructionId,
        SelectedInstructionKind, SelectedLocalStorageSlot,
    };
    use semantic_vocabulary::{
        IntegerSign, IntegerType, InvocationSite, MachineId, OperationId, ScalarType,
    };
    use target::NativeTarget;

    let env = register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
        .unwrap();
    let keys = env.selected_keys();
    let fa_key = keys.frame_address.unwrap();
    let fa_row = env.constraint(fa_key).unwrap();
    let mat_key = keys.materialize_i64;
    let mat_row = env.constraint(mat_key).unwrap();
    let st64_key = keys.store64.unwrap();
    let ret_key = keys.return_unit;
    let gpr = fa_row.operands[0].class;
    let i64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap());
    let use_op = |v: VirtualRegisterId| {
        plain_register_operand(0, v, register_model::RegisterOperandAccess::Use, gpr)
    };
    let slot = test_local_slot(9);
    let site = InvocationSite::Operation(OperationId::new(5).unwrap());
    let out_slot = OutgoingArgumentSlotId {
        invocation_site: site,
        argument_index: 0,
        role: OutgoingArgumentSlotRole::Argument,
    };

    let build = |with_unaligned_overlap: bool| {
        let dyn_v = VirtualRegisterId(0);
        let p_slot = VirtualRegisterId(1);
        let virtual_register_4 = VirtualRegisterId(2);
        let mut instructions = vec![
            instruction_from_constraint_row(
                SelectedInstructionId(0),
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot).into(),
                    byte_offset: 0,
                },
                fa_key,
                (super::make_operands(fa_row, &[p_slot])).into(),
                fa_row,
            ),
            instruction_from_constraint_row(
                SelectedInstructionId(1),
                SelectedInstructionKind::MaterializeI64 {
                    value: selected_instructions::SelectedInt64Immediate::unsigned(4),
                },
                mat_key,
                (super::make_operands(mat_row, &[virtual_register_4])).into(),
                mat_row,
            ),
            plain_instruction(
                SelectedInstructionId(2),
                SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Outgoing(out_slot).into(),
                    byte_offset: 0,
                },
                st64_key,
                (vec![use_op(p_slot)]).into(),
            ),
            plain_instruction(
                SelectedInstructionId(3),
                SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Outgoing(out_slot).into(),
                    byte_offset: 8,
                },
                st64_key,
                (vec![use_op(virtual_register_4)]).into(),
            ),
        ];
        if with_unaligned_overlap {
            instructions.push(plain_instruction(
                SelectedInstructionId(4),
                SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Outgoing(out_slot).into(),
                    byte_offset: 4,
                },
                st64_key,
                (vec![use_op(dyn_v)]).into(),
            ));
        }
        let function = SelectedFunction {
            contracts: std::sync::Arc::new(SelectedFunctionContracts {
                local_storage_slots: vec![SelectedLocalStorageSlot {
                    id: slot,
                    byte_size: 16,
                    alignment: 8,
                    reason: selected_instructions::StackSlotReason::for_test_slot(slot),
                }],
                ..empty_contracts(
                    MachineId::new(1).unwrap(),
                    vec![
                        plain_virtual_register(dyn_v, gpr, i64_ty, entry_origin(0, 1)),
                        plain_virtual_register(p_slot, gpr, i64_ty, scratch_origin(0, 0)),
                        plain_virtual_register(
                            virtual_register_4,
                            gpr,
                            i64_ty,
                            scratch_origin(1, 0),
                        ),
                    ],
                )
            }),
            entry_block: SelectedBlockId(0),
            blocks: selected_instructions::SelectedBlocks::from(vec![block_from_raw_ids(
                0,
                1,
                instructions,
                return_unit_terminator(5, ret_key, 1),
            )]),
        };
        let machine_to_index: FlatMap<MachineId, usize> = FlatMap::new();
        super::analyze_function(&function, &machine_to_index)
    };

    let poisoned = build(true);
    assert_eq!(
        poisoned.outgoing_qwords.get(&(site, 0, 8)),
        Some(&QwordLattice::Top),
        "unaligned Store64 at offset 4 overlaps [8, 16) and must poison outgoing_qwords"
    );
    assert_eq!(
        poisoned.outgoing_ptrs.get(&(site, 0)),
        Some(&None),
        "unaligned Store64 at offset 4 overlaps [0, 8) and must poison outgoing_ptrs"
    );

    let clean = build(false);
    assert_eq!(
        clean.outgoing_qwords.get(&(site, 0, 8)),
        Some(&QwordLattice::Known(QwordSource::Const(4)))
    );
    assert_eq!(
        clean.outgoing_ptrs.get(&(site, 0)),
        Some(&Some(PtrOriginKind::Local { slot, offset: 0 }))
    );
}

#[test]
fn missing_caller_outgoing_slot_widens_incoming_direct8_and_deref8_to_top() {
    use semantic_vocabulary::{InvocationSite, OperationId};

    let slot = test_local_slot(11);
    let site1 = InvocationSite::Operation(OperationId::new(1).unwrap());

    let build = |include_untracked_caller: bool| {
        // 0 = callee, 1 = caller_with_stores, 2 = caller_without_stores (optional)
        let mut callee = empty_func_analysis();
        callee
            .vreg_qword
            .insert(VirtualRegisterId(1), QwordSource::IncomingDirect8(0));
        callee
            .vreg_qword
            .insert(VirtualRegisterId(2), QwordSource::IncomingDeref8(1));

        let mut caller1 = empty_func_analysis();
        caller1
            .local_qwords
            .insert((slot, 8), QwordLattice::Known(QwordSource::Const(8)));
        caller1
            .outgoing_qwords
            .insert((site1, 0, 8), QwordLattice::Known(QwordSource::Const(4)));
        caller1
            .outgoing_ptrs
            .insert((site1, 1), Some(PtrOriginKind::Local { slot, offset: 0 }));
        caller1.direct_calls.push(DirectCallInfo {
            callee_idx: 0,
            reg_args: Vec::new(),
            invocation_sites: vec![site1],
        });

        let mut analyses = vec![callee, caller1];
        let mut externally_callable = vec![false, true];
        if include_untracked_caller {
            let mut caller2 = empty_func_analysis();
            caller2.direct_calls.push(DirectCallInfo {
                callee_idx: 0,
                reg_args: Vec::new(),
                invocation_sites: Vec::new(),
            });
            analyses.push(caller2);
            externally_callable.push(true);
        }
        let analysis_count = analyses.len();
        let mut local_safe = super::FunctionSetBuckets::new(analysis_count);
        local_safe.insert(1, slot);
        let no_mutated: super::FunctionSetBuckets<ParamPtrNode> = super::FunctionSetBuckets::new(0);
        let lattices = propagate_interprocedural_const_lattices(
            &analyses,
            &externally_callable,
            &local_safe,
            &no_mutated,
            MAX_INTERPROCEDURAL_WORKLIST_POPS,
        );
        (
            resolve_qword(
                &analyses,
                &externally_callable,
                &local_safe,
                &no_mutated,
                &lattices,
                0,
                QwordSource::IncomingDirect8(0),
                4,
            ),
            resolve_qword(
                &analyses,
                &externally_callable,
                &local_safe,
                &no_mutated,
                &lattices,
                0,
                QwordSource::IncomingDeref8(1),
                4,
            ),
        )
    };

    assert_eq!(
        build(true),
        (ConstLattice::Top, ConstLattice::Top),
        "caller with missing outgoing slot stores must widen IncomingDirect8 and IncomingDeref8 to Top"
    );
    assert_eq!(
        build(false),
        (ConstLattice::Const(4), ConstLattice::Const(8)),
        "when all callers provide uniform outgoing slot stores, both resolve cleanly"
    );
}

#[test]
fn non_ssa_entry_fixed_view_marks_view_mutated_at_offset_8() {
    use register_model::{RegisterClassId, RegisterConstraintKey, RegisterOperandAccess};
    use selected_instructions::{
        SelectedBlockId, SelectedFunction, SelectedInstructionId, SelectedInstructionKind,
        VirtualRegister,
    };
    use semantic_vocabulary::{IntegerSign, IntegerType, MachineId, ScalarType};
    use std::sync::Arc;

    let view = RegisterViewId(3);
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let build = |redefine_entry_reg: bool| {
        let mut insts = Vec::new();
        if redefine_entry_reg {
            insts.push(plain_instruction(
                SelectedInstructionId(0),
                SelectedInstructionKind::MaterializeI64 {
                    value: selected_instructions::SelectedInt64Immediate::unsigned(0),
                },
                RegisterConstraintKey::instruction(0),
                (vec![plain_register_operand(
                    0,
                    VirtualRegisterId(0),
                    RegisterOperandAccess::Def,
                    RegisterClassId(0),
                )])
                .into(),
            ));
        }
        let function = SelectedFunction {
            contracts: Arc::new(empty_contracts(
                MachineId::new(1).unwrap(),
                vec![VirtualRegister {
                    id: VirtualRegisterId(0),
                    scalar_type: u64_ty,
                    class: RegisterClassId(0),
                    origin: entry_origin(0, 1),
                    definition_site: None,
                    entry_fixed_view: Some(view),
                }],
            )),
            entry_block: SelectedBlockId(0),
            blocks: selected_instructions::SelectedBlocks::from(vec![block_from_raw_ids(
                0,
                1,
                insts,
                return_terminator(
                    instruction_without_operands(
                        SelectedInstructionId(1),
                        SelectedInstructionKind::ReturnUnit,
                        RegisterConstraintKey::instruction(1),
                    ),
                    1,
                ),
            )]),
        };
        let machine_to_index: FlatMap<MachineId, usize> = FlatMap::new();
        super::analyze_function(&function, &machine_to_index)
    };

    assert!(
        build(true)
            .param_mutated_at_8
            .contains(&ParamPtrNode::EntryView(view)),
        "non-SSA entry_fixed_view register must conservatively mark EntryView mutated at offset 8"
    );
    assert!(
        !build(false)
            .param_mutated_at_8
            .contains(&ParamPtrNode::EntryView(view)),
        "untouched SSA entry_fixed_view register must stay unmutated"
    );
}

#[test]
fn missing_caller_register_arg_widens_entry_direct_and_deref8_to_top() {
    let slot = test_local_slot(19);
    let direct_view = RegisterViewId(0);
    let deref_view = RegisterViewId(1);

    let build = |include_missing_arg_caller: bool| {
        let mut callee = empty_func_analysis();
        callee
            .vreg_qword
            .insert(VirtualRegisterId(1), QwordSource::EntryDirect(direct_view));
        callee
            .vreg_qword
            .insert(VirtualRegisterId(2), QwordSource::EntryDeref8(deref_view));

        let mut caller1 = empty_func_analysis();
        caller1
            .vreg_qword
            .insert(VirtualRegisterId(10), QwordSource::Const(4));
        caller1
            .local_qwords
            .insert((slot, 8), QwordLattice::Known(QwordSource::Const(8)));
        caller1.ptr_origin.insert(
            VirtualRegisterId(11),
            PtrOriginKind::Local { slot, offset: 0 },
        );
        caller1.direct_calls.push(DirectCallInfo {
            callee_idx: 0,
            reg_args: vec![
                (direct_view, VirtualRegisterId(10)),
                (deref_view, VirtualRegisterId(11)),
            ],
            invocation_sites: Vec::new(),
        });

        let mut analyses = vec![callee, caller1];
        let mut externally_callable = vec![false, true];
        if include_missing_arg_caller {
            let mut caller2 = empty_func_analysis();
            caller2.direct_calls.push(DirectCallInfo {
                callee_idx: 0,
                reg_args: Vec::new(),
                invocation_sites: Vec::new(),
            });
            analyses.push(caller2);
            externally_callable.push(true);
        }
        let analysis_count = analyses.len();
        let mut local_safe = super::FunctionSetBuckets::new(analysis_count);
        local_safe.insert(1, slot);
        let no_mutated: super::FunctionSetBuckets<ParamPtrNode> = super::FunctionSetBuckets::new(0);
        let lattices = propagate_interprocedural_const_lattices(
            &analyses,
            &externally_callable,
            &local_safe,
            &no_mutated,
            MAX_INTERPROCEDURAL_WORKLIST_POPS,
        );
        (
            resolve_qword(
                &analyses,
                &externally_callable,
                &local_safe,
                &no_mutated,
                &lattices,
                0,
                QwordSource::EntryDirect(direct_view),
                4,
            ),
            resolve_qword(
                &analyses,
                &externally_callable,
                &local_safe,
                &no_mutated,
                &lattices,
                0,
                QwordSource::EntryDeref8(deref_view),
                4,
            ),
        )
    };

    assert_eq!(
        build(true),
        (ConstLattice::Top, ConstLattice::Top),
        "caller omitting register argument views must widen EntryDirect and EntryDeref8 to Top"
    );
    assert_eq!(
        build(false),
        (ConstLattice::Const(4), ConstLattice::Const(8)),
        "when all callers pass uniform register arguments, both resolve cleanly"
    );
}

#[test]
fn decode_native_scalar_codec_covers_canonical_codecs_and_fails_closed() {
    use super::specialize::decode_native_scalar_codec;

    // Unsigned & signed integers (1/2/4/8 bytes).
    assert_eq!(decode_native_scalar_codec(1), Some((1, false)));
    assert_eq!(decode_native_scalar_codec(2), Some((2, false)));
    assert_eq!(decode_native_scalar_codec(4), Some((4, false)));
    assert_eq!(decode_native_scalar_codec(8), Some((8, false)));
    assert_eq!(decode_native_scalar_codec(257), Some((1, true)));
    assert_eq!(decode_native_scalar_codec(258), Some((2, true)));
    assert_eq!(decode_native_scalar_codec(260), Some((4, true)));
    assert_eq!(decode_native_scalar_codec(264), Some((8, false)));

    // IEEE floats, booleans, addresses, and callables.
    assert_eq!(decode_native_scalar_codec(516), Some((4, false)));
    assert_eq!(decode_native_scalar_codec(520), Some((8, false)));
    assert_eq!(
        decode_native_scalar_codec((8 << 12) | 1025),
        Some((1, false))
    );
    assert_eq!(
        decode_native_scalar_codec((1 << 12) | 1025),
        Some((1, false))
    );
    assert_eq!(
        decode_native_scalar_codec((16 << 12) | 1026),
        Some((2, false))
    );
    assert_eq!(
        decode_native_scalar_codec((32 << 12) | 1028),
        Some((4, false))
    );
    assert_eq!(
        decode_native_scalar_codec((64 << 12) | 1032),
        Some((8, false))
    );
    assert_eq!(decode_native_scalar_codec(2052), Some((4, false)));
    assert_eq!(decode_native_scalar_codec(2056), Some((8, false)));
    assert_eq!(
        decode_native_scalar_codec((7 << 12) | 3080),
        Some((8, false))
    );

    // Negative twins: non-power-of-two widths and malformed/non-canonical encodings.
    for rejected in [
        0,
        3,
        5,
        6,
        7,
        9,
        259,
        261,
        512,
        514,
        1024,
        1025,
        1026,
        (9 << 12) | 1025,
        (24 << 12) | 1027,
        (65 << 12) | 1033,
        2048,
        2050,
        3080,
        0x901,
        (1 << 12) | 1,
    ] {
        assert_eq!(
            decode_native_scalar_codec(rejected),
            None,
            "codec {rejected:#x} must fail closed"
        );
    }
}

#[test]
fn specialize_lowers_constant_bool8_float_address_and_callable_codecs_and_rejects_malformed() {
    use register_model::RegisterOperandAccess;
    use selected_instructions::{
        SelectedBlockId, SelectedFunction, SelectedInstruction, SelectedInstructionId,
        SelectedInstructionKind, SelectedInstructionProvenance, VirtualRegister, VirtualRegisterId,
        VirtualRegisterOrigin,
    };
    use semantic_vocabulary::{IntegerSign, IntegerType, MachineId, ScalarType};
    use target::NativeTarget;

    let env = register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
        .unwrap();
    let keys = env.selected_keys();
    let gpr64_class = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    let run_case = |codec_word: u64, is_load: bool| {
        let mut virtual_registers = Vec::new();
        for reg_index in 0..8u32 {
            virtual_registers.push(VirtualRegister {
                id: VirtualRegisterId(reg_index),
                scalar_type: u64_ty,
                class: gpr64_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(0),
                    operand: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            });
        }
        let op = |position: u16, reg: u32, access: RegisterOperandAccess| {
            plain_register_operand(position, VirtualRegisterId(reg), access, gpr64_class)
        };
        let mat = SelectedInstruction {
            id: SelectedInstructionId(0),
            kind: SelectedInstructionKind::MaterializeI64 {
                value: selected_instructions::SelectedInt64Immediate::unsigned(codec_word),
            },
            constraint: keys.materialize_i64,
            operands: vec![op(0, 1, RegisterOperandAccess::Def)].into(),
            implicit_uses: Vec::new().into(),
            implicit_defs: Vec::new().into(),
            clobbers: Vec::new().into(),
            provenance: SelectedInstructionProvenance::default(),
        };
        let encoded_inst = if is_load {
            SelectedInstruction {
                id: SelectedInstructionId(1),
                kind: SelectedInstructionKind::LoadEncodedScalar,
                constraint: keys.load_encoded_scalar.unwrap(),
                operands: vec![
                    op(0, 0, RegisterOperandAccess::Use),
                    op(1, 1, RegisterOperandAccess::Use),
                    op(2, 2, RegisterOperandAccess::Def),
                    op(3, 3, RegisterOperandAccess::Def),
                    op(4, 4, RegisterOperandAccess::Def),
                    op(5, 5, RegisterOperandAccess::Def),
                ]
                .into(),
                implicit_uses: Vec::new().into(),
                implicit_defs: Vec::new().into(),
                clobbers: Vec::new().into(),
                provenance: SelectedInstructionProvenance::default(),
            }
        } else {
            SelectedInstruction {
                id: SelectedInstructionId(1),
                kind: SelectedInstructionKind::StoreEncodedScalar,
                constraint: keys.store_encoded_scalar.unwrap(),
                operands: vec![
                    op(0, 0, RegisterOperandAccess::Use),
                    op(1, 1, RegisterOperandAccess::Use),
                    op(2, 2, RegisterOperandAccess::Use),
                    op(3, 3, RegisterOperandAccess::Def),
                    op(4, 4, RegisterOperandAccess::Def),
                    op(5, 5, RegisterOperandAccess::Def),
                ]
                .into(),
                implicit_uses: Vec::new().into(),
                implicit_defs: Vec::new().into(),
                clobbers: Vec::new().into(),
                provenance: SelectedInstructionProvenance::default(),
            }
        };
        let mut function = SelectedFunction {
            contracts: std::sync::Arc::new(empty_contracts(
                MachineId::new(1).unwrap(),
                virtual_registers,
            )),
            entry_block: SelectedBlockId(0),
            blocks: selected_instructions::SelectedBlocks::from(vec![block_from_raw_ids(
                0,
                1,
                vec![mat, encoded_inst],
                return_terminator(
                    instruction_without_operands(
                        SelectedInstructionId(2),
                        SelectedInstructionKind::ReturnUnit,
                        keys.return_unit,
                    ),
                    1,
                ),
            )]),
        };
        super::specialize::lower_constant_codec_encoded_scalars(
            &mut function,
            &env,
            &keys,
            gpr64_class,
        );
        function.blocks[0].instructions[1].kind
    };

    assert_eq!(
        run_case((8 << 12) | 1025, false),
        SelectedInstructionKind::Store {
            byte_offset: 0,
            byte_size: 1,
        }
    );
    assert_eq!(
        run_case((8 << 12) | 1025, true),
        SelectedInstructionKind::Load8 { byte_offset: 0 }
    );
    assert_eq!(
        run_case(516, false),
        SelectedInstructionKind::Store {
            byte_offset: 0,
            byte_size: 4,
        }
    );
    assert_eq!(
        run_case(520, true),
        SelectedInstructionKind::Load64 { byte_offset: 0 }
    );
    assert_eq!(
        run_case(2056, false),
        SelectedInstructionKind::Store {
            byte_offset: 0,
            byte_size: 8,
        }
    );
    assert_eq!(
        run_case((9 << 12) | 3080, true),
        SelectedInstructionKind::Load64 { byte_offset: 0 }
    );
    assert_eq!(
        run_case(0x901, false),
        SelectedInstructionKind::StoreEncodedScalar
    );
    assert_eq!(
        run_case(1025, true),
        SelectedInstructionKind::LoadEncodedScalar
    );
}
