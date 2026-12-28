use super::*;
use register_environment::baseline_target_register_environment;
use register_homes::VirtualRegisterAllocationLegality;
use selected_instructions::{
    ConsecutiveRegisterTuple, CopyAffinity, FunctionLiveRanges, LiveRangePoint, SelectedBlockId,
    SelectedInstructionId, VirtualInterference, VirtualRegisterId,
};
use semantic_vocabulary::MachineId;
use target::NativeTarget;

fn copy(id: u32, source: u32, destination: u32) -> CopyAffinity {
    CopyAffinity {
        block: SelectedBlockId(0),
        instruction: SelectedInstructionId(id),
        source: VirtualRegisterId(source),
        destination: VirtualRegisterId(destination),
    }
}

fn setup_domains(
    leg: &[VirtualRegisterAllocationLegality],
    masks: &[RegisterMask],
) -> Vec<AllocationDomain> {
    leg.iter()
        .zip(masks)
        .map(|(register, &candidates_mask)| AllocationDomain {
            leader: register.virtual_register,
            class: register.class,
            extra_members: Vec::new(),
            first_point: LiveRangePoint(0),
            candidates_mask,
            candidates: Vec::new(),
        })
        .collect()
}

#[test]
fn full_view_count_sorts_after_smaller_domains() {
    for count in [0, 1, 127, 128, 255] {
        assert!(u64::pack(count, 0, 0) < u64::pack(256, 1, 0));
        assert!(u128::pack(count, 0, 0) < u128::pack(256, 1, 0));
    }
}

#[test]
fn x86_high_evex_copy_group_coalesces_into_the_only_shared_view() {
    let environment = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    let physical = environment.physical();
    let find_view = |name: &str| {
        physical
            .model()
            .views
            .iter()
            .find(|view| &*view.name == name)
            .unwrap()
    };
    let first = find_view("xmm31");
    let second = find_view("xmm30");
    assert!(first.id.0 >= 128 && second.id.0 >= 128);
    let legality = [0, 1].map(|register| VirtualRegisterAllocationLegality {
        virtual_register: VirtualRegisterId(register),
        class: first.class,
        spans: register_homes::LegalitySpanSlice::EMPTY,
        early_clobber_points: Vec::new(),
        entry_transitions: Vec::new(),
    });
    let shared = RegisterMask::bit(usize::from(first.id.0));
    let domains = setup_domains(
        &legality,
        &[shared, shared | RegisterMask::bit(usize::from(second.id.0))],
    );
    let ranges = FunctionLiveRanges {
        machine: MachineId::new(1).unwrap(),
        block_domains: Vec::new(),
        virtual_occurrences: Box::new([]),
        virtual_fixed_constraints: Box::new([]),
        virtual_fragments: Box::new([]),
        virtual_edge_connectors: Box::new([]),
        arch_actions: Box::new([]),
        arch_fragments: Box::new([]),
        arch_edge_connectors: Box::new([]),
        virtual_registers: Vec::new(),
        architectural_units: Vec::new(),
        interference: Vec::new().into(),
        tied_pairs: Vec::new(),
        edge_transfers: Vec::new(),
        copy_affinities: vec![copy(0, 0, 1)],
        consecutive_tuples: Vec::new(),
        early_clobbers: Vec::new(),
    };
    let domain_of = [0, 1];
    let copies = PreparedAffinities::new(2, &domain_of, &ranges.copy_affinities);
    let conflicts =
        PreparedConflicts::new(0, &domains, &domain_of, &ranges, physical, &copies).unwrap();
    assert!(conflicts.uses_bitmasks());
    let preference = PreservationPreference::with_avoided_views(physical, RegisterMask::EMPTY, &[]);
    let mut colors = [first.id, second.id];
    recolor::exchange::refine(&domains, &conflicts, &copies, &preference, &mut colors, 128);
    assert_eq!(colors, [first.id, first.id]);
}

#[test]
fn two_hop_copy_chain_coalesces_into_higher_assigned_target() {
    let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
    let gpr_views: Vec<RegisterViewId> = env
        .physical()
        .model()
        .views
        .iter()
        .filter(|v| v.class == env.physical().model().views[0].class)
        .take(8)
        .map(|v| v.id)
        .collect();
    let low = gpr_views[0];
    let high = gpr_views[5];
    let all_mask = gpr_views.iter().fold(RegisterMask::EMPTY, |mask, view| {
        mask | RegisterMask::bit(usize::from(view.0))
    });
    let class = env.physical().model().views[0].class;

    // v0 = assigned target (high), v1 = producer (being placed), v2 = active bridge
    // Chain: v1 -> v2 -> v0.
    let leg: Vec<_> = (0..3)
        .map(|id| VirtualRegisterAllocationLegality {
            virtual_register: VirtualRegisterId(id),
            class,
            spans: register_homes::LegalitySpanSlice::EMPTY,
            early_clobber_points: Vec::new(),
            entry_transitions: Vec::new(),
        })
        .collect();
    let masks = [RegisterMask::bit(usize::from(high.0)), all_mask, all_mask];
    let domains = setup_domains(&leg, &masks);
    let domain_of = [0u32, 1, 2];
    let ranges = FunctionLiveRanges {
        machine: MachineId::new(1).unwrap(),
        block_domains: Vec::new(),
        virtual_occurrences: Box::new([]),
        virtual_fixed_constraints: Box::new([]),
        virtual_fragments: Box::new([]),
        virtual_edge_connectors: Box::new([]),
        arch_actions: Box::new([]),
        arch_fragments: Box::new([]),
        arch_edge_connectors: Box::new([]),
        virtual_registers: Vec::new(),
        architectural_units: Vec::new(),
        interference: Vec::new().into(),
        tied_pairs: Vec::new(),
        edge_transfers: Vec::new(),
        copy_affinities: vec![copy(0, 1, 2), copy(1, 2, 0)],
        consecutive_tuples: Vec::new(),
        early_clobbers: Vec::new(),
    };
    let affinities = PreparedAffinities::new(domains.len(), &domain_of, &ranges.copy_affinities);
    let consecutive =
        PreparedConsecutiveTuples::new(domains.len(), &domain_of, &ranges.consecutive_tuples);
    let conflicts = PreparedConflicts::new(
        0,
        &domains,
        &domain_of,
        &ranges,
        env.physical(),
        &affinities,
    )
    .unwrap();

    let active = [false, false, true];
    let homes = [Some(high), None, None];
    let assigned_partner_mask = [
        RegisterMask::EMPTY,
        RegisterMask::EMPTY,
        RegisterMask::bit(usize::from(high.0)),
    ];
    let viable = ViableViewPool::from_domains(&domains);

    let empty_two_address = PreparedTwoAddressPreferences::empty();
    let read_state = PlacementReadState {
        domains: &domains,
        active: &active,
        homes: &homes,
        physical: env.physical(),
    };
    let prepared = PreparedPlacementTables {
        affinities: &affinities,
        two_address: &empty_two_address,
        consecutive: &consecutive,
        conflicts: &conflicts,
    };
    assert_ne!(low, high);
    let mask_choice = preferred_view_mask(
        1,
        &masks,
        &assigned_partner_mask,
        &read_state,
        &prepared,
        ViewChoice::neutral(),
    );
    let fallback_choice = preferred_view(1, &viable, &read_state, &prepared, ViewChoice::neutral());
    assert_eq!(mask_choice, Some(high));
    assert_eq!(fallback_choice, Some(high));
}

#[test]
fn multi_partner_votes_prefer_net_gain_view_over_zero_gain_lower_view() {
    let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
    let class = env.physical().model().views[0].class;
    let gpr_views: Vec<RegisterViewId> = env
        .physical()
        .model()
        .views
        .iter()
        .filter(|v| v.class == class)
        .take(8)
        .map(|v| v.id)
        .collect();
    let high = gpr_views[5];
    let all_mask = gpr_views.iter().fold(RegisterMask::EMPTY, |mask, view| {
        mask | RegisterMask::bit(usize::from(view.0))
    });

    // v0 = assigned (high), v1 = being placed, v2 = active partner linked to v0,
    // v3 = active partner with no assigned partners (peak == 0).
    let leg: Vec<_> = (0..4)
        .map(|id| VirtualRegisterAllocationLegality {
            virtual_register: VirtualRegisterId(id),
            class,
            spans: register_homes::LegalitySpanSlice::EMPTY,
            early_clobber_points: Vec::new(),
            entry_transitions: Vec::new(),
        })
        .collect();
    let masks = [
        RegisterMask::bit(usize::from(high.0)),
        all_mask,
        all_mask,
        all_mask,
    ];
    let domains = setup_domains(&leg, &masks);
    let domain_of = [0u32, 1, 2, 3];
    let ranges = FunctionLiveRanges {
        machine: MachineId::new(1).unwrap(),
        block_domains: Vec::new(),
        virtual_occurrences: Box::new([]),
        virtual_fixed_constraints: Box::new([]),
        virtual_fragments: Box::new([]),
        virtual_edge_connectors: Box::new([]),
        arch_actions: Box::new([]),
        arch_fragments: Box::new([]),
        arch_edge_connectors: Box::new([]),
        virtual_registers: Vec::new(),
        architectural_units: Vec::new(),
        interference: Vec::new().into(),
        tied_pairs: Vec::new(),
        edge_transfers: Vec::new(),
        copy_affinities: vec![copy(0, 1, 2), copy(1, 2, 0), copy(2, 1, 3)],
        consecutive_tuples: Vec::new(),
        early_clobbers: Vec::new(),
    };
    let affinities = PreparedAffinities::new(domains.len(), &domain_of, &ranges.copy_affinities);
    let consecutive =
        PreparedConsecutiveTuples::new(domains.len(), &domain_of, &ranges.consecutive_tuples);
    let conflicts = PreparedConflicts::new(
        0,
        &domains,
        &domain_of,
        &ranges,
        env.physical(),
        &affinities,
    )
    .unwrap();

    let active = [false, false, true, true];
    let homes = [Some(high), None, None, None];
    let assigned_partner_mask = [
        RegisterMask::EMPTY,
        RegisterMask::EMPTY,
        RegisterMask::bit(usize::from(high.0)),
        RegisterMask::EMPTY,
    ];
    let viable = ViableViewPool::from_domains(&domains);

    let empty_two_address = PreparedTwoAddressPreferences::empty();
    let read_state = PlacementReadState {
        domains: &domains,
        active: &active,
        homes: &homes,
        physical: env.physical(),
    };
    let prepared = PreparedPlacementTables {
        affinities: &affinities,
        two_address: &empty_two_address,
        consecutive: &consecutive,
        conflicts: &conflicts,
    };
    let mask_choice = preferred_view_mask(
        1,
        &masks,
        &assigned_partner_mask,
        &read_state,
        &prepared,
        ViewChoice::neutral(),
    );
    let fallback_choice = preferred_view(1, &viable, &read_state, &prepared, ViewChoice::neutral());
    assert_eq!(mask_choice, Some(high));
    assert_eq!(fallback_choice, Some(high));
}

#[test]
fn unreachable_partner_peak_preserves_neighbor_affinity_avoidance() {
    let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
    let class = env.physical().model().views[0].class;
    let gpr_views: Vec<RegisterViewId> = env
        .physical()
        .model()
        .views
        .iter()
        .filter(|v| v.class == class)
        .take(8)
        .map(|v| v.id)
        .collect();
    let low = gpr_views[0];
    let next = gpr_views[1];
    let high = gpr_views[5];
    let all_mask = gpr_views.iter().fold(RegisterMask::EMPTY, |mask, view| {
        mask | RegisterMask::bit(usize::from(view.0))
    });
    let without_high = all_mask & !RegisterMask::bit(usize::from(high.0));

    // v0 = assigned (high), v1 = being placed (cannot use high), v2 = active partner linked
    // to v0, v3 = active neighbor interfering with v1 and linked to v4 = assigned (low).
    // Because v1 cannot join high, zero-net-gain views (< high) must not narrow away next,
    // so stolen-affinity avoidance steers v1 away from low to next.
    let leg: Vec<_> = (0..5)
        .map(|id| VirtualRegisterAllocationLegality {
            virtual_register: VirtualRegisterId(id),
            class,
            spans: register_homes::LegalitySpanSlice::EMPTY,
            early_clobber_points: Vec::new(),
            entry_transitions: Vec::new(),
        })
        .collect();
    let masks = [
        RegisterMask::bit(usize::from(high.0)),
        without_high,
        all_mask,
        all_mask,
        RegisterMask::bit(usize::from(low.0)),
    ];
    let domains = setup_domains(&leg, &masks);
    let domain_of = [0u32, 1, 2, 3, 4];
    let ranges = FunctionLiveRanges {
        machine: MachineId::new(1).unwrap(),
        block_domains: Vec::new(),
        virtual_occurrences: Box::new([]),
        virtual_fixed_constraints: Box::new([]),
        virtual_fragments: Box::new([]),
        virtual_edge_connectors: Box::new([]),
        arch_actions: Box::new([]),
        arch_fragments: Box::new([]),
        arch_edge_connectors: Box::new([]),
        virtual_registers: Vec::new(),
        architectural_units: Vec::new(),
        interference: vec![VirtualInterference {
            lower: VirtualRegisterId(1),
            higher: VirtualRegisterId(3),
        }]
        .into(),
        tied_pairs: Vec::new(),
        edge_transfers: Vec::new(),
        copy_affinities: vec![copy(0, 1, 2), copy(1, 2, 0), copy(2, 3, 4)],
        consecutive_tuples: Vec::new(),
        early_clobbers: Vec::new(),
    };
    let affinities = PreparedAffinities::new(domains.len(), &domain_of, &ranges.copy_affinities);
    let consecutive =
        PreparedConsecutiveTuples::new(domains.len(), &domain_of, &ranges.consecutive_tuples);
    let conflicts = PreparedConflicts::new(
        0,
        &domains,
        &domain_of,
        &ranges,
        env.physical(),
        &affinities,
    )
    .unwrap();

    let active = [false, false, true, true, false];
    let homes = [Some(high), None, None, None, Some(low)];
    let assigned_partner_mask = [
        RegisterMask::EMPTY,
        RegisterMask::EMPTY,
        RegisterMask::bit(usize::from(high.0)),
        RegisterMask::bit(usize::from(low.0)),
        RegisterMask::EMPTY,
    ];
    let empty_two_address = PreparedTwoAddressPreferences::empty();
    let read_state = PlacementReadState {
        domains: &domains,
        active: &active,
        homes: &homes,
        physical: env.physical(),
    };
    let prepared = PreparedPlacementTables {
        affinities: &affinities,
        two_address: &empty_two_address,
        consecutive: &consecutive,
        conflicts: &conflicts,
    };
    assert!(conflicts.uses_bitmasks());
    let mask_choice = preferred_view_mask(
        1,
        &masks,
        &assigned_partner_mask,
        &read_state,
        &prepared,
        ViewChoice::neutral(),
    );
    assert_eq!(mask_choice, Some(next));
}

#[test]
fn consecutive_tuple_steers_slot3_to_v3_and_partners_to_v0_v1_v2() {
    let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
    let vec_class = env
        .constraint(env.selected_keys().packed_add_i16x8_reg.unwrap())
        .unwrap()
        .operands[2]
        .class;
    let vec_views: Vec<RegisterViewId> = env
        .physical()
        .model()
        .class(vec_class)
        .unwrap()
        .views
        .iter()
        .take(8)
        .copied()
        .collect();
    let all_mask = vec_views.iter().fold(RegisterMask::EMPTY, |mask, view| {
        mask | RegisterMask::bit(usize::from(view.0))
    });
    let leg: Vec<_> = (0..4)
        .map(|id| VirtualRegisterAllocationLegality {
            virtual_register: VirtualRegisterId(id),
            class: vec_class,
            spans: register_homes::LegalitySpanSlice::EMPTY,
            early_clobber_points: Vec::new(),
            entry_transitions: Vec::new(),
        })
        .collect();
    let masks = [all_mask; 4];
    let domains = setup_domains(&leg, &masks);
    let domain_of = [0u32, 1, 2, 3];
    let ranges = FunctionLiveRanges {
        machine: MachineId::new(1).unwrap(),
        block_domains: Vec::new(),
        virtual_occurrences: Box::new([]),
        virtual_fixed_constraints: Box::new([]),
        virtual_fragments: Box::new([]),
        virtual_edge_connectors: Box::new([]),
        arch_actions: Box::new([]),
        arch_fragments: Box::new([]),
        arch_edge_connectors: Box::new([]),
        virtual_registers: Vec::new(),
        architectural_units: Vec::new(),
        interference: Vec::new().into(),
        tied_pairs: Vec::new(),
        edge_transfers: Vec::new(),
        copy_affinities: Vec::new(),
        consecutive_tuples: vec![ConsecutiveRegisterTuple {
            count: 4,
            registers: [
                VirtualRegisterId(0),
                VirtualRegisterId(1),
                VirtualRegisterId(2),
                VirtualRegisterId(3),
            ],
        }],
        early_clobbers: Vec::new(),
    };
    let affinities = PreparedAffinities::new(domains.len(), &domain_of, &ranges.copy_affinities);
    let consecutive =
        PreparedConsecutiveTuples::new(domains.len(), &domain_of, &ranges.consecutive_tuples);
    let conflicts = PreparedConflicts::new(
        0,
        &domains,
        &domain_of,
        &ranges,
        env.physical(),
        &affinities,
    )
    .unwrap();
    let active = [true, true, true, false];
    let mut homes = [None, None, None, None];
    let assigned_partner_mask = [RegisterMask::EMPTY; 4];

    let empty_two_address = PreparedTwoAddressPreferences::empty();
    let prepared = PreparedPlacementTables {
        affinities: &affinities,
        two_address: &empty_two_address,
        consecutive: &consecutive,
        conflicts: &conflicts,
    };
    // Placing slot 3 (e.g. loop-invariant alpha) first must prefer vec_views[3]
    // so slots 0..2 can take vec_views[0..3] with zero st4 register moves.
    let slot3 = preferred_view_mask(
        3,
        &masks,
        &assigned_partner_mask,
        &PlacementReadState {
            domains: &domains,
            active: &active,
            homes: &homes,
            physical: env.physical(),
        },
        &prepared,
        ViewChoice::neutral(),
    );
    assert_eq!(slot3, Some(vec_views[3]));
    homes[3] = slot3;

    // Placing slot 0 next must match vec_views[0] (slot3 - 3).
    let slot0 = preferred_view_mask(
        0,
        &masks,
        &assigned_partner_mask,
        &PlacementReadState {
            domains: &domains,
            active: &[false, true, true, false],
            homes: &homes,
            physical: env.physical(),
        },
        &prepared,
        ViewChoice::neutral(),
    );
    assert_eq!(slot0, Some(vec_views[0]));
}

fn synthetic_selected_function(
    instructions: Vec<selected_instructions::SelectedInstruction>,
) -> SelectedFunction {
    use selected_instructions::{
        SelectedBlock, SelectedBlockOrigin, SelectedFunctionContracts, SelectedInstruction,
        SelectedInstructionKind, SelectedInstructionProvenance, SelectedTerminator,
    };
    let block = SelectedBlockId(0);
    SelectedFunction {
        contracts: std::sync::Arc::new(SelectedFunctionContracts {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: target_vocabulary::TerminalPsiProvenance::default(),
            structural: None,
            structural_block_parameters: vec![],
            local_storage_slots: vec![],
            outgoing_arguments: vec![],
            calls: vec![],
            normalized_foreign_calls: vec![],
            memory_accesses: vec![],
            virtual_registers: vec![],
            boundary_settlements: vec![],
        }),
        entry_block: block,
        blocks: vec![SelectedBlock {
            id: block,
            origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(1).unwrap()),
            instructions,
            terminator: SelectedTerminator::Return {
                psi_return_edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(999),
                    kind: SelectedInstructionKind::ReturnUnit,
                    constraint: register_model::RegisterConstraintKey::instruction(0),
                    operands: Default::default(),
                    implicit_uses: Default::default(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: SelectedInstructionProvenance::default(),
                },
            },
        }]
        .into(),
    }
}

fn synthetic_inst(
    id: u32,
    kind: selected_instructions::SelectedInstructionKind,
    class: register_model::RegisterClassId,
    uses: &[u32],
    def: u32,
) -> selected_instructions::SelectedInstruction {
    use register_model::RegisterOperandAccess;
    use selected_instructions::{
        SelectedInstruction, SelectedInstructionProvenance, SelectedOperand,
    };
    let mut operands = Vec::with_capacity(uses.len() + 1);
    for (idx, &v) in uses.iter().enumerate() {
        operands.push(SelectedOperand {
            operand: idx as u16,
            virtual_register: VirtualRegisterId(v),
            access: RegisterOperandAccess::Use,
            class,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        });
    }
    operands.push(SelectedOperand {
        operand: uses.len() as u16,
        virtual_register: VirtualRegisterId(def),
        access: RegisterOperandAccess::Def,
        class,
        fixed_view: None,
        tied_to: None,
        early_clobber: false,
    });
    SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: register_model::RegisterConstraintKey::instruction(0),
        operands: operands.into(),
        implicit_uses: Default::default(),
        implicit_defs: Default::default(),
        clobbers: Default::default(),
        provenance: SelectedInstructionProvenance::default(),
    }
}

#[test]
fn x86_two_address_scalar_float_prefers_lhs_and_avoids_rhs_through_copy_affinity() {
    use selected_instructions::{
        IeeeFloatArithmeticForm, IeeeFloatArithmeticOperation, SelectedInstructionKind,
    };
    use semantic_vocabulary::IeeeFloatFormat;

    let env = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    let fp_class = env
        .constraint(env.selected_keys().scalar_float_binary_reg.unwrap())
        .unwrap()
        .operands[0]
        .class;
    let fp_views: Vec<RegisterViewId> = env
        .physical()
        .model()
        .class(fp_class)
        .unwrap()
        .views
        .iter()
        .take(4)
        .copied()
        .collect();
    let (xmm0, xmm1) = (fp_views[0], fp_views[1]);
    let all_mask = fp_views.iter().fold(RegisterMask::EMPTY, |mask, view| {
        mask | RegisterMask::bit(usize::from(view.0))
    });

    // v0 = c (lhs of mul), v1 = v (rhs of mul), v2 = t1 = c * v,
    // v3 = x_old (lhs of add), v4 = t2 = x_old + t1, v5 = call_arg (fixed xmm0).
    // CopyFloat64(v4 -> v5) binds v4's copy-affinity target to xmm0.
    let leg: Vec<_> = (0..6)
        .map(|id| VirtualRegisterAllocationLegality {
            virtual_register: VirtualRegisterId(id),
            class: fp_class,
            spans: register_homes::LegalitySpanSlice::EMPTY,
            early_clobber_points: Vec::new(),
            entry_transitions: Vec::new(),
        })
        .collect();
    let masks = [
        all_mask,
        all_mask,
        all_mask,
        all_mask,
        all_mask,
        RegisterMask::bit(usize::from(xmm0.0)),
    ];
    let domains = setup_domains(&leg, &masks);
    let domain_of = [0u32, 1, 2, 3, 4, 5];
    let ranges = FunctionLiveRanges {
        machine: MachineId::new(1).unwrap(),
        block_domains: Vec::new(),
        virtual_occurrences: Box::new([]),
        virtual_fixed_constraints: Box::new([]),
        virtual_fragments: Box::new([]),
        virtual_edge_connectors: Box::new([]),
        arch_actions: Box::new([]),
        arch_fragments: Box::new([]),
        arch_edge_connectors: Box::new([]),
        virtual_registers: Vec::new(),
        architectural_units: Vec::new(),
        interference: vec![
            VirtualInterference {
                lower: VirtualRegisterId(0),
                higher: VirtualRegisterId(1),
            },
            VirtualInterference {
                lower: VirtualRegisterId(2),
                higher: VirtualRegisterId(3),
            },
        ]
        .into(),
        tied_pairs: Vec::new(),
        edge_transfers: Vec::new(),
        copy_affinities: vec![copy(2, 4, 5)],
        consecutive_tuples: Vec::new(),
        early_clobbers: Vec::new(),
    };
    let mul_form = IeeeFloatArithmeticForm {
        format: IeeeFloatFormat::Binary64,
        operation: IeeeFloatArithmeticOperation::Multiply,
    };
    let add_form = IeeeFloatArithmeticForm {
        format: IeeeFloatFormat::Binary64,
        operation: IeeeFloatArithmeticOperation::Add,
    };
    let selected = synthetic_selected_function(vec![
        synthetic_inst(
            0,
            SelectedInstructionKind::ScalarFloatBinaryReg { form: mul_form },
            fp_class,
            &[0, 1],
            2,
        ),
        synthetic_inst(
            1,
            SelectedInstructionKind::ScalarFloatBinaryReg { form: add_form },
            fp_class,
            &[3, 2],
            4,
        ),
    ]);
    let affinities = PreparedAffinities::new(domains.len(), &domain_of, &ranges.copy_affinities);
    let consecutive =
        PreparedConsecutiveTuples::new(domains.len(), &domain_of, &ranges.consecutive_tuples);
    let conflicts = PreparedConflicts::new(
        0,
        &domains,
        &domain_of,
        &ranges,
        env.physical(),
        &affinities,
    )
    .unwrap();
    let two_address = PreparedTwoAddressPreferences::new(
        env.physical().model().architecture,
        domains.len(),
        &domain_of,
        Some(&selected),
        &conflicts,
    );
    let viable = ViableViewPool::from_domains(&domains);
    let prepared = PreparedPlacementTables {
        affinities: &affinities,
        two_address: &two_address,
        consecutive: &consecutive,
        conflicts: &conflicts,
    };

    // v5 (call_arg) is already assigned xmm0; v4 has CopyAffinity to v5.
    let mut homes = [None, None, None, None, None, Some(xmm0)];
    let assigned_partner_mask = [
        RegisterMask::EMPTY,
        RegisterMask::EMPTY,
        RegisterMask::EMPTY,
        RegisterMask::EMPTY,
        RegisterMask::bit(usize::from(xmm0.0)),
        RegisterMask::EMPTY,
    ];

    // Placing v0 (c) first: v2 avoids v4's target xmm0, so v0 steers to xmm1.
    let active_v0 = [false, true, true, true, true, false];
    let state_v0 = PlacementReadState {
        domains: &domains,
        active: &active_v0,
        homes: &homes,
        physical: env.physical(),
    };
    let v0_mask = preferred_view_mask(
        0,
        &masks,
        &assigned_partner_mask,
        &state_v0,
        &prepared,
        ViewChoice::neutral(),
    );
    let v0_slice = preferred_view(0, &viable, &state_v0, &prepared, ViewChoice::neutral());
    assert_eq!(v0_mask, Some(xmm1));
    assert_eq!(v0_slice, Some(xmm1));
    homes[0] = v0_mask;

    // Placing v2 (t1): prefers v0 (xmm1) and avoids v4's copy target (xmm0) -> xmm1.
    let active_v2 = [false, true, false, true, true, false];
    let state_v2 = PlacementReadState {
        domains: &domains,
        active: &active_v2,
        homes: &homes,
        physical: env.physical(),
    };
    let v2_mask = preferred_view_mask(
        2,
        &masks,
        &assigned_partner_mask,
        &state_v2,
        &prepared,
        ViewChoice::neutral(),
    );
    let v2_slice = preferred_view(2, &viable, &state_v2, &prepared, ViewChoice::neutral());
    assert_eq!(v2_mask, Some(xmm1));
    assert_eq!(v2_slice, Some(xmm1));
    homes[2] = v2_mask;

    // Placing v3 (x_old): prefers v4's copy target (xmm0) -> xmm0 (0 movapds on addsd).
    let active_v3 = [false, true, false, false, true, false];
    let state_v3 = PlacementReadState {
        domains: &domains,
        active: &active_v3,
        homes: &homes,
        physical: env.physical(),
    };
    let v3_mask = preferred_view_mask(
        3,
        &masks,
        &assigned_partner_mask,
        &state_v3,
        &prepared,
        ViewChoice::neutral(),
    );
    let v3_slice = preferred_view(3, &viable, &state_v3, &prepared, ViewChoice::neutral());
    assert_eq!(v3_mask, Some(xmm0));
    assert_eq!(v3_slice, Some(xmm0));
}

#[test]
fn x86_select_i64_coalesces_dst_with_when_false_or_when_true() {
    use selected_instructions::{SelectI64Condition, SelectedInstructionKind};

    let env = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    let gpr_class = env.physical().model().views[0].class;
    let gpr_views: Vec<RegisterViewId> = env
        .physical()
        .model()
        .class(gpr_class)
        .unwrap()
        .views
        .iter()
        .take(4)
        .copied()
        .collect();
    let (r1, r2) = (gpr_views[1], gpr_views[2]);
    let all_mask = gpr_views.iter().fold(RegisterMask::EMPTY, |mask, view| {
        mask | RegisterMask::bit(usize::from(view.0))
    });

    // v0 (when_true), v1 (when_false) -> SelectI64 -> v2 (dst): v1 = r2 -> v2 picks r2.
    // v3 (when_true), v4 (when_false) -> SelectI64 -> v5 (dst): v3 = r1 (v4 unassigned) -> v5 picks r1.
    let leg: Vec<_> = (0..6)
        .map(|id| VirtualRegisterAllocationLegality {
            virtual_register: VirtualRegisterId(id),
            class: gpr_class,
            spans: register_homes::LegalitySpanSlice::EMPTY,
            early_clobber_points: Vec::new(),
            entry_transitions: Vec::new(),
        })
        .collect();
    let masks = [all_mask; 6];
    let domains = setup_domains(&leg, &masks);
    let domain_of = [0u32, 1, 2, 3, 4, 5];
    let ranges = FunctionLiveRanges {
        machine: MachineId::new(1).unwrap(),
        block_domains: Vec::new(),
        virtual_occurrences: Box::new([]),
        virtual_fixed_constraints: Box::new([]),
        virtual_fragments: Box::new([]),
        virtual_edge_connectors: Box::new([]),
        arch_actions: Box::new([]),
        arch_fragments: Box::new([]),
        arch_edge_connectors: Box::new([]),
        virtual_registers: Vec::new(),
        architectural_units: Vec::new(),
        interference: Vec::new().into(),
        tied_pairs: Vec::new(),
        edge_transfers: Vec::new(),
        copy_affinities: Vec::new(),
        consecutive_tuples: Vec::new(),
        early_clobbers: Vec::new(),
    };
    let selected = synthetic_selected_function(vec![
        synthetic_inst(
            0,
            SelectedInstructionKind::SelectI64 {
                condition: SelectI64Condition::NotEqual,
            },
            gpr_class,
            &[0, 1],
            2,
        ),
        synthetic_inst(
            1,
            SelectedInstructionKind::SelectI64 {
                condition: SelectI64Condition::U64LessThan,
            },
            gpr_class,
            &[3, 4],
            5,
        ),
    ]);
    let affinities = PreparedAffinities::new(domains.len(), &domain_of, &ranges.copy_affinities);
    let consecutive =
        PreparedConsecutiveTuples::new(domains.len(), &domain_of, &ranges.consecutive_tuples);
    let conflicts = PreparedConflicts::new(
        0,
        &domains,
        &domain_of,
        &ranges,
        env.physical(),
        &affinities,
    )
    .unwrap();
    let two_address = PreparedTwoAddressPreferences::new(
        env.physical().model().architecture,
        domains.len(),
        &domain_of,
        Some(&selected),
        &conflicts,
    );
    let assigned_partner_mask = [RegisterMask::EMPTY; 6];
    let homes = [None, Some(r2), None, Some(r1), None, None];
    let active = [true, false, false, false, true, false];
    let read_state = PlacementReadState {
        domains: &domains,
        active: &active,
        homes: &homes,
        physical: env.physical(),
    };
    let prepared = PreparedPlacementTables {
        affinities: &affinities,
        two_address: &two_address,
        consecutive: &consecutive,
        conflicts: &conflicts,
    };
    assert_eq!(
        preferred_view_mask(
            2,
            &masks,
            &assigned_partner_mask,
            &read_state,
            &prepared,
            ViewChoice::neutral(),
        ),
        Some(r2)
    );
    assert_eq!(
        preferred_view_mask(
            5,
            &masks,
            &assigned_partner_mask,
            &read_state,
            &prepared,
            ViewChoice::neutral(),
        ),
        Some(r1)
    );
}

#[test]
fn x86_two_address_integer_ops_match_commutative_avoid_sub_rhs_and_skip_interfering() {
    use selected_instructions::SelectedInstructionKind;

    let env = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    let gpr_class = env.physical().model().views[0].class;
    let gpr_views: Vec<RegisterViewId> = env
        .physical()
        .model()
        .class(gpr_class)
        .unwrap()
        .views
        .iter()
        .take(4)
        .copied()
        .collect();
    let (r0, r1, r2) = (gpr_views[0], gpr_views[1], gpr_views[2]);
    let all_mask = gpr_views.iter().fold(RegisterMask::EMPTY, |mask, view| {
        mask | RegisterMask::bit(usize::from(view.0))
    });

    // v0, v1 -> BitwiseOrI64 -> v2 (commutative: v1 assigned r2 => v2 picks r2)
    // v3, v4 -> WrappingSubtractI64 -> v5 (non-commutative: v4 assigned r0 => v5 avoids r0, picks r1)
    // v6, v7 -> WrappingSubtractI64 -> v8 (v6 interferes with v8 => prefer(v6, v8) dropped)
    let leg: Vec<_> = (0..9)
        .map(|id| VirtualRegisterAllocationLegality {
            virtual_register: VirtualRegisterId(id),
            class: gpr_class,
            spans: register_homes::LegalitySpanSlice::EMPTY,
            early_clobber_points: Vec::new(),
            entry_transitions: Vec::new(),
        })
        .collect();
    let masks = [all_mask; 9];
    let domains = setup_domains(&leg, &masks);
    let domain_of = [0u32, 1, 2, 3, 4, 5, 6, 7, 8];
    let ranges = FunctionLiveRanges {
        machine: MachineId::new(1).unwrap(),
        block_domains: Vec::new(),
        virtual_occurrences: Box::new([]),
        virtual_fixed_constraints: Box::new([]),
        virtual_fragments: Box::new([]),
        virtual_edge_connectors: Box::new([]),
        arch_actions: Box::new([]),
        arch_fragments: Box::new([]),
        arch_edge_connectors: Box::new([]),
        virtual_registers: Vec::new(),
        architectural_units: Vec::new(),
        interference: vec![VirtualInterference {
            lower: VirtualRegisterId(6),
            higher: VirtualRegisterId(8),
        }]
        .into(),
        tied_pairs: Vec::new(),
        edge_transfers: Vec::new(),
        copy_affinities: Vec::new(),
        consecutive_tuples: Vec::new(),
        early_clobbers: Vec::new(),
    };
    let selected = synthetic_selected_function(vec![
        synthetic_inst(
            0,
            SelectedInstructionKind::BitwiseOrI64,
            gpr_class,
            &[0, 1],
            2,
        ),
        synthetic_inst(
            1,
            SelectedInstructionKind::WrappingSubtractI64,
            gpr_class,
            &[3, 4],
            5,
        ),
        synthetic_inst(
            2,
            SelectedInstructionKind::WrappingSubtractI64,
            gpr_class,
            &[6, 7],
            8,
        ),
    ]);
    let affinities = PreparedAffinities::new(domains.len(), &domain_of, &ranges.copy_affinities);
    let consecutive =
        PreparedConsecutiveTuples::new(domains.len(), &domain_of, &ranges.consecutive_tuples);
    let conflicts = PreparedConflicts::new(
        0,
        &domains,
        &domain_of,
        &ranges,
        env.physical(),
        &affinities,
    )
    .unwrap();
    let two_address = PreparedTwoAddressPreferences::new(
        env.physical().model().architecture,
        domains.len(),
        &domain_of,
        Some(&selected),
        &conflicts,
    );
    let viable = ViableViewPool::from_domains(&domains);
    let assigned_partner_mask = [RegisterMask::EMPTY; 9];

    // Commutative BitwiseOrI64: v1 = r2 -> v2 picks r2.
    let homes = [
        None,
        Some(r2),
        None,
        None,
        Some(r0),
        None,
        Some(r2),
        None,
        None,
    ];
    let active = [true, false, false, true, false, false, false, true, false];
    let read_state = PlacementReadState {
        domains: &domains,
        active: &active,
        homes: &homes,
        physical: env.physical(),
    };
    let prepared = PreparedPlacementTables {
        affinities: &affinities,
        two_address: &two_address,
        consecutive: &consecutive,
        conflicts: &conflicts,
    };
    let or_mask = preferred_view_mask(
        2,
        &masks,
        &assigned_partner_mask,
        &read_state,
        &prepared,
        ViewChoice::neutral(),
    );
    let or_slice = preferred_view(2, &viable, &read_state, &prepared, ViewChoice::neutral());
    assert_eq!(or_mask, Some(r2));
    assert_eq!(or_slice, Some(r2));

    // Non-commutative WrappingSubtractI64: v4 (rhs) = r0 -> v5 avoids r0, picks r1.
    let sub_mask = preferred_view_mask(
        5,
        &masks,
        &assigned_partner_mask,
        &read_state,
        &prepared,
        ViewChoice::neutral(),
    );
    let sub_slice = preferred_view(5, &viable, &read_state, &prepared, ViewChoice::neutral());
    assert_eq!(sub_mask, Some(r1));
    assert_eq!(sub_slice, Some(r1));

    // Interfering lhs (v6 = r2, interferes with v8): prefer edge is filtered out,
    // so v8 defaults to r0 rather than scoring r2.
    let mut masks_no_r2 = masks;
    masks_no_r2[8] = all_mask;
    let intf_mask = preferred_view_mask(
        8,
        &masks_no_r2,
        &assigned_partner_mask,
        &read_state,
        &prepared,
        ViewChoice::neutral(),
    );
    assert_eq!(intf_mask, Some(r0));
}

#[test]
fn aarch64_mla_and_umlal_coalesce_accumulator_and_avoid_source_aliasing() {
    use selected_instructions::SelectedInstructionKind;

    let env = baseline_target_register_environment(NativeTarget::macos_arm64()).unwrap();
    let vec_class = env
        .physical()
        .model()
        .views
        .iter()
        .find(|v| &*v.name == "q0")
        .unwrap()
        .class;
    let views = &env.physical().model().class(vec_class).unwrap().views;
    let (v0, v1, v2) = (views[0], views[1], views[2]);
    let all_mask = RegisterMask::bit(usize::from(v0.0))
        | RegisterMask::bit(usize::from(v1.0))
        | RegisterMask::bit(usize::from(v2.0));
    // Case 1 (v0..v3): PackedWidenMulAddU8x8ToU16x8Reg(a=r0, b=r1, acc=r2, dst=r3).
    // `r2` (acc) is already assigned `v2`, `r0` (a) is assigned `v0`, `r1` (b) is assigned `v1`.
    // `r3` (dst) must coalesce with `acc` (`v2`).
    // Case 2 (v4..v7): PackedMulAddI16x8Reg(a=r4, b=r5, acc=r6, dst=r7) where `acc` interferes
    // with `dst` (`r6` live after mla), `r4` (a) is at `v0`, `r5` (b) is at `v1`.
    // `r7` (dst) must avoid `v0` and `v1` (which would force 2 `mov.16b` via `v31`) and pick `v2`.
    let leg: Vec<_> = (0..8)
        .map(|id| VirtualRegisterAllocationLegality {
            virtual_register: VirtualRegisterId(id),
            class: vec_class,
            spans: register_homes::LegalitySpanSlice::EMPTY,
            early_clobber_points: Vec::new(),
            entry_transitions: Vec::new(),
        })
        .collect();
    let masks = [all_mask; 8];
    let domains = setup_domains(&leg, &masks);
    let domain_of: Vec<u32> = (0..8).collect();
    let ranges = FunctionLiveRanges {
        machine: MachineId::new(1).unwrap(),
        block_domains: Vec::new(),
        virtual_occurrences: Box::new([]),
        virtual_fixed_constraints: Box::new([]),
        virtual_fragments: Box::new([]),
        virtual_edge_connectors: Box::new([]),
        arch_actions: Box::new([]),
        arch_fragments: Box::new([]),
        arch_edge_connectors: Box::new([]),
        virtual_registers: Vec::new(),
        tied_pairs: Vec::new(),
        edge_transfers: Vec::new(),
        copy_affinities: Vec::new(),
        consecutive_tuples: Vec::new(),
        early_clobbers: Vec::new(),
        architectural_units: Vec::new(),
        interference: vec![VirtualInterference {
            lower: VirtualRegisterId(6),
            higher: VirtualRegisterId(7),
        }]
        .into(),
    };
    let selected = synthetic_selected_function(vec![
        synthetic_inst(
            0,
            SelectedInstructionKind::PackedWidenMulAddU8x8ToU16x8Reg,
            vec_class,
            &[0, 1, 2],
            3,
        ),
        synthetic_inst(
            1,
            SelectedInstructionKind::PackedMulAddI16x8Reg,
            vec_class,
            &[4, 5, 6],
            7,
        ),
    ]);
    let affinities = PreparedAffinities::new(domains.len(), &domain_of, &ranges.copy_affinities);
    let consecutive =
        PreparedConsecutiveTuples::new(domains.len(), &domain_of, &ranges.consecutive_tuples);
    let conflicts = PreparedConflicts::new(
        0,
        &domains,
        &domain_of,
        &ranges,
        env.physical(),
        &affinities,
    )
    .unwrap();
    let two_address = PreparedTwoAddressPreferences::new(
        env.physical().model().architecture,
        domains.len(),
        &domain_of,
        Some(&selected),
        &conflicts,
    );
    let viable = ViableViewPool::from_domains(&domains);
    let assigned_partner_mask = [RegisterMask::EMPTY; 8];
    let homes = [
        Some(v0),
        Some(v1),
        Some(v2),
        None,
        Some(v0),
        Some(v1),
        None,
        None,
    ];
    let active = [false, false, false, false, false, false, true, false];
    let read_state = PlacementReadState {
        domains: &domains,
        active: &active,
        homes: &homes,
        physical: env.physical(),
    };
    let prepared = PreparedPlacementTables {
        affinities: &affinities,
        two_address: &two_address,
        consecutive: &consecutive,
        conflicts: &conflicts,
    };

    // Case 1: `dst` (3) prefers `acc` (`v2`) over `a` (`v0`) and `b` (`v1`).
    assert_eq!(
        preferred_view_mask(
            3,
            &masks,
            &assigned_partner_mask,
            &read_state,
            &prepared,
            ViewChoice::neutral(),
        ),
        Some(v2)
    );
    assert_eq!(
        preferred_view(3, &viable, &read_state, &prepared, ViewChoice::neutral(),),
        Some(v2)
    );

    // Case 2: `acc` (6) interferes with `dst` (7); `dst` avoids `a` (`v0`) and `b` (`v1`), picking `v2`.
    assert_eq!(
        preferred_view_mask(
            7,
            &masks,
            &assigned_partner_mask,
            &read_state,
            &prepared,
            ViewChoice::neutral(),
        ),
        Some(v2)
    );
    assert_eq!(
        preferred_view(7, &viable, &read_state, &prepared, ViewChoice::neutral(),),
        Some(v2)
    );
}

#[test]
fn aarch64_udot_and_sdot_add_coalesce_accumulator_and_avoid_source_aliasing() {
    let env = baseline_target_register_environment(NativeTarget::macos_arm64()).unwrap();
    let vec_class = env.physical().model().view_named("q0").unwrap().class;
    let views = &env.physical().model().class(vec_class).unwrap().views;
    let (v0, v1, v2) = (views[0], views[1], views[2]);
    let all_mask = RegisterMask::bit(usize::from(v0.0))
        | RegisterMask::bit(usize::from(v1.0))
        | RegisterMask::bit(usize::from(v2.0));
    let leg: Vec<_> = (0..8)
        .map(|id| VirtualRegisterAllocationLegality {
            virtual_register: VirtualRegisterId(id),
            class: vec_class,
            spans: register_homes::LegalitySpanSlice::EMPTY,
            early_clobber_points: Vec::new(),
            entry_transitions: Vec::new(),
        })
        .collect();
    let masks = [all_mask; 8];
    let domains = setup_domains(&leg, &masks);
    let domain_of: Vec<u32> = (0..8).collect();
    let ranges = FunctionLiveRanges {
        machine: MachineId::new(1).unwrap(),
        block_domains: Vec::new(),
        virtual_occurrences: Box::new([]),
        virtual_fixed_constraints: Box::new([]),
        virtual_fragments: Box::new([]),
        virtual_edge_connectors: Box::new([]),
        arch_actions: Box::new([]),
        arch_fragments: Box::new([]),
        arch_edge_connectors: Box::new([]),
        virtual_registers: Vec::new(),
        tied_pairs: Vec::new(),
        edge_transfers: Vec::new(),
        copy_affinities: Vec::new(),
        consecutive_tuples: Vec::new(),
        early_clobbers: Vec::new(),
        architectural_units: Vec::new(),
        interference: vec![VirtualInterference {
            lower: VirtualRegisterId(6),
            higher: VirtualRegisterId(7),
        }]
        .into(),
    };
    let selected = synthetic_selected_function(vec![
        synthetic_inst(
            0,
            selected_instructions::SelectedInstructionKind::PackedUdotAddU8x16ToU32x4Reg,
            vec_class,
            &[0, 1, 2],
            3,
        ),
        synthetic_inst(
            1,
            selected_instructions::SelectedInstructionKind::PackedSdotAddI8x16ToI32x4Reg,
            vec_class,
            &[4, 5, 6],
            7,
        ),
    ]);
    let affinities = PreparedAffinities::new(domains.len(), &domain_of, &ranges.copy_affinities);
    let consecutive =
        PreparedConsecutiveTuples::new(domains.len(), &domain_of, &ranges.consecutive_tuples);
    let conflicts = PreparedConflicts::new(
        0,
        &domains,
        &domain_of,
        &ranges,
        env.physical(),
        &affinities,
    )
    .unwrap();
    let two_address = PreparedTwoAddressPreferences::new(
        env.physical().model().architecture,
        domains.len(),
        &domain_of,
        Some(&selected),
        &conflicts,
    );
    let viable = ViableViewPool::from_domains(&domains);
    let assigned_partner_mask = [RegisterMask::EMPTY; 8];
    let homes = [
        Some(v0),
        Some(v1),
        Some(v2),
        None,
        Some(v0),
        Some(v1),
        None,
        None,
    ];
    let active = [false, false, false, false, false, false, true, false];
    let read_state = PlacementReadState {
        domains: &domains,
        active: &active,
        homes: &homes,
        physical: env.physical(),
    };
    let prepared = PreparedPlacementTables {
        affinities: &affinities,
        two_address: &two_address,
        consecutive: &consecutive,
        conflicts: &conflicts,
    };

    // udot_add: `dst` (3) coalesces with `acc` (`v2`).
    assert_eq!(
        preferred_view_mask(
            3,
            &masks,
            &assigned_partner_mask,
            &read_state,
            &prepared,
            ViewChoice::neutral(),
        ),
        Some(v2)
    );
    // sdot_add: `acc` (6) interferes with `dst` (7); `dst` avoids `a`/`b` (`v0`/`v1`) and picks `v2`.
    assert_eq!(
        preferred_view(7, &viable, &read_state, &prepared, ViewChoice::neutral(),),
        Some(v2)
    );
}

#[test]
fn partner_votes_inline_spill_and_consecutive_unmapped_agree_with_fallback() {
    let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
    let class = env.physical().model().views[0].class;
    let gpr_views: Vec<RegisterViewId> = env
        .physical()
        .model()
        .views
        .iter()
        .filter(|v| v.class == class)
        .take(8)
        .map(|v| v.id)
        .collect();
    let target_a = gpr_views[4];
    let target_b = gpr_views[6];
    let all_mask = gpr_views.iter().fold(RegisterMask::EMPTY, |mask, view| {
        mask | RegisterMask::bit(usize::from(view.0))
    });

    // 20 domains:
    // - d0: assigned target_a
    // - d1: assigned target_b
    // - d2: domain being placed
    // - d3..d20 (18 active partners > INLINE_PARTNERS=16):
    //     - d3..d10 (8 partners) have no assigned partners (peak == 0)
    //     - d11..d14 (4 partners) have affinity to d0 (target_a)
    //     - d15..d20 (6 partners) have affinity to d1 (target_b) -> target_b wins!
    let count = 21usize;
    let leg: Vec<_> = (0..count as u32)
        .map(|id| VirtualRegisterAllocationLegality {
            virtual_register: VirtualRegisterId(id),
            class,
            spans: register_homes::LegalitySpanSlice::EMPTY,
            early_clobber_points: Vec::new(),
            entry_transitions: Vec::new(),
        })
        .collect();
    let mut masks = vec![all_mask; count];
    masks[0] = RegisterMask::bit(usize::from(target_a.0));
    masks[1] = RegisterMask::bit(usize::from(target_b.0));
    let domains = setup_domains(&leg, &masks);
    let domain_of: Vec<u32> = (0..count as u32).collect();
    let mut copy_affinities = Vec::new();
    let mut cid = 0u32;
    for p in 3..count as u32 {
        copy_affinities.push(copy(cid, 2, p));
        cid += 1;
        if (11..15).contains(&p) {
            copy_affinities.push(copy(cid, p, 0));
            cid += 1;
        } else if p >= 15 {
            copy_affinities.push(copy(cid, p, 1));
            cid += 1;
        }
    }
    // Also verify unmapped consecutive tuples yield empty PreparedConsecutiveTuples.
    let unmapped_tuple = ConsecutiveRegisterTuple {
        count: 2,
        registers: [
            VirtualRegisterId(999),
            VirtualRegisterId(1000),
            VirtualRegisterId(0),
            VirtualRegisterId(0),
        ],
    };
    let consecutive = PreparedConsecutiveTuples::new(domains.len(), &domain_of, &[unmapped_tuple]);
    assert!(consecutive.is_empty());

    let ranges = FunctionLiveRanges {
        machine: MachineId::new(1).unwrap(),
        block_domains: Vec::new(),
        virtual_occurrences: Box::new([]),
        virtual_fixed_constraints: Box::new([]),
        virtual_fragments: Box::new([]),
        virtual_edge_connectors: Box::new([]),
        arch_actions: Box::new([]),
        arch_fragments: Box::new([]),
        arch_edge_connectors: Box::new([]),
        virtual_registers: Vec::new(),
        architectural_units: Vec::new(),
        interference: Vec::new().into(),
        tied_pairs: Vec::new(),
        edge_transfers: Vec::new(),
        copy_affinities,
        consecutive_tuples: Vec::new(),
        early_clobbers: Vec::new(),
    };
    let affinities = PreparedAffinities::new(domains.len(), &domain_of, &ranges.copy_affinities);
    let conflicts = PreparedConflicts::new(
        0,
        &domains,
        &domain_of,
        &ranges,
        env.physical(),
        &affinities,
    )
    .unwrap();
    let empty_two_address = PreparedTwoAddressPreferences::empty();

    let mut active = vec![true; count];
    active[0] = false;
    active[1] = false;
    active[2] = false;
    let mut homes = vec![None; count];
    homes[0] = Some(target_a);
    homes[1] = Some(target_b);
    let mut assigned_partner_mask = vec![RegisterMask::EMPTY; count];
    assigned_partner_mask[11..15].fill(RegisterMask::bit(usize::from(target_a.0)));
    assigned_partner_mask[15..].fill(RegisterMask::bit(usize::from(target_b.0)));
    let viable = ViableViewPool::from_domains(&domains);
    let read_state = PlacementReadState {
        domains: &domains,
        active: &active,
        homes: &homes,
        physical: env.physical(),
    };
    let prepared = PreparedPlacementTables {
        affinities: &affinities,
        two_address: &empty_two_address,
        consecutive: &consecutive,
        conflicts: &conflicts,
    };

    let mask_choice = preferred_view_mask(
        2,
        &masks,
        &assigned_partner_mask,
        &read_state,
        &prepared,
        ViewChoice::neutral(),
    );
    let fallback_choice = preferred_view(2, &viable, &read_state, &prepared, ViewChoice::neutral());
    assert_eq!(mask_choice, Some(target_b));
    assert_eq!(fallback_choice, Some(target_b));

    // Verify empty-domain fast return in compute_function.
    let empty_leg = FunctionAllocationLegality {
        machine: MachineId::new(1).unwrap(),
        virtual_registers: Vec::new(),
        spans: Box::new([]),
        candidate_sets: Vec::new(),
    };
    let empty_ranges = FunctionLiveRanges {
        machine: MachineId::new(1).unwrap(),
        block_domains: Vec::new(),
        virtual_occurrences: Box::new([]),
        virtual_fixed_constraints: Box::new([]),
        virtual_fragments: Box::new([]),
        virtual_edge_connectors: Box::new([]),
        arch_actions: Box::new([]),
        arch_fragments: Box::new([]),
        arch_edge_connectors: Box::new([]),
        virtual_registers: Vec::new(),
        architectural_units: Vec::new(),
        interference: Vec::new().into(),
        tied_pairs: Vec::new(),
        edge_transfers: Vec::new(),
        copy_affinities: Vec::new(),
        consecutive_tuples: Vec::new(),
        early_clobbers: Vec::new(),
    };
    let empty_homes =
        compute_function(0, &empty_leg, &empty_ranges, None, env.physical(), None).unwrap();
    assert!(empty_homes.assignments.is_empty());
}

#[test]
fn loop_depth_weighted_affinities_prefer_inner_loop_partner_over_outer_loop() {
    let env = baseline_target_register_environment(NativeTarget::linux_x64())
        .expect("x86_64 baseline environment");
    let class = env.physical().model().views[0].class;
    let gpr_views: Vec<RegisterViewId> = env
        .physical()
        .model()
        .views
        .iter()
        .filter(|v| v.allocatable && v.class == class)
        .map(|v| v.id)
        .take(4)
        .collect();
    let view_outer = gpr_views[0];
    let view_inner = gpr_views[1];
    let all_mask = gpr_views.iter().fold(RegisterMask::EMPTY, |mask, view| {
        mask | RegisterMask::bit(usize::from(view.0))
    });
    let count = 3usize;
    let leg: Vec<_> = (0..count as u32)
        .map(|id| VirtualRegisterAllocationLegality {
            virtual_register: VirtualRegisterId(id),
            class,
            spans: register_homes::LegalitySpanSlice::EMPTY,
            early_clobber_points: Vec::new(),
            entry_transitions: Vec::new(),
        })
        .collect();
    let mut masks = vec![all_mask; count];
    masks[0] = RegisterMask::bit(usize::from(view_outer.0));
    masks[1] = RegisterMask::bit(usize::from(view_inner.0));
    let domains = setup_domains(&leg, &masks);
    let domain_of: Vec<u32> = (0..count as u32).collect();

    // Domain 2 has TWO outer-loop (block 0, depth 0 -> weight 1 each = 2) copies to domain 0,
    // and ONE inner-loop (block 1, depth 2 -> weight 4) copy to domain 1.
    // Without loop weighting, outer-loop (2) beats inner-loop (1); with loop weighting,
    // inner-loop (4) beats outer-loop (2).
    let copy_affinities = vec![
        selected_instructions::CopyAffinity {
            instruction: selected_instructions::SelectedInstructionId(0),
            block: selected_instructions::SelectedBlockId(0),
            source: VirtualRegisterId(0),
            destination: VirtualRegisterId(2),
        },
        selected_instructions::CopyAffinity {
            instruction: selected_instructions::SelectedInstructionId(1),
            block: selected_instructions::SelectedBlockId(0),
            source: VirtualRegisterId(0),
            destination: VirtualRegisterId(2),
        },
        selected_instructions::CopyAffinity {
            instruction: selected_instructions::SelectedInstructionId(2),
            block: selected_instructions::SelectedBlockId(1),
            source: VirtualRegisterId(1),
            destination: VirtualRegisterId(2),
        },
    ];
    let ranges = FunctionLiveRanges {
        machine: MachineId::new(1).unwrap(),
        block_domains: Vec::new(),
        virtual_occurrences: Box::new([]),
        virtual_fixed_constraints: Box::new([]),
        virtual_fragments: Box::new([]),
        virtual_edge_connectors: Box::new([]),
        arch_actions: Box::new([]),
        arch_fragments: Box::new([]),
        arch_edge_connectors: Box::new([]),
        virtual_registers: Vec::new(),
        architectural_units: Vec::new(),
        interference: Vec::new().into(),
        tied_pairs: Vec::new(),
        edge_transfers: Vec::new(),
        copy_affinities,
        consecutive_tuples: Vec::new(),
        early_clobbers: Vec::new(),
    };
    let block_depths = [0u32, 2u32];
    let affinities = PreparedAffinities::new_weighted(
        domains.len(),
        &domain_of,
        &ranges.copy_affinities,
        &block_depths,
    );
    let conflicts = PreparedConflicts::new(
        0,
        &domains,
        &domain_of,
        &ranges,
        env.physical(),
        &affinities,
    )
    .unwrap();
    let empty_two_address = PreparedTwoAddressPreferences::empty();
    let consecutive = PreparedConsecutiveTuples::new(domains.len(), &domain_of, &[]);
    let active = vec![false; count];
    let homes = vec![Some(view_outer), Some(view_inner), None];
    let assigned_partner_mask = vec![RegisterMask::EMPTY; count];
    let viable = ViableViewPool::from_domains(&domains);
    let read_state = PlacementReadState {
        domains: &domains,
        active: &active,
        homes: &homes,
        physical: env.physical(),
    };
    let prepared = PreparedPlacementTables {
        affinities: &affinities,
        two_address: &empty_two_address,
        consecutive: &consecutive,
        conflicts: &conflicts,
    };

    let mask_choice = preferred_view_mask(
        2,
        &masks,
        &assigned_partner_mask,
        &read_state,
        &prepared,
        ViewChoice::neutral(),
    );
    let fallback_choice = preferred_view(2, &viable, &read_state, &prepared, ViewChoice::neutral());
    assert_eq!(mask_choice, Some(view_inner));
    assert_eq!(fallback_choice, Some(view_inner));

    // Start from a completed cold-biased coloring. A single hot match
    // must win even at the expense of two more static misses.
    let mut colored = [Some(view_outer), Some(view_inner), Some(view_outer)];
    let preference =
        PreservationPreference::with_avoided_views(env.physical(), RegisterMask::EMPTY, &[]);
    recolor::exchange::improve(&domains, &conflicts, &mut colored, &affinities, &preference);
    assert_eq!(
        colored,
        [Some(view_outer), Some(view_inner), Some(view_inner)]
    );
}

fn build_synthetic_function(
    env: &register_environment::ValidatedTargetRegisterEnvironment,
    machine_id: u64,
    register_count: u32,
    max_candidates: usize,
    clique_width: u32,
) -> (FunctionAllocationLegality, FunctionLiveRanges) {
    use selected_instructions::{LiveRangeFragment, SelectedInstructionId, VirtualLiveRange};
    use std::sync::Arc;
    let model = env.physical().model();
    let gpr_class = model.views[0].class;
    let views: Arc<[RegisterViewId]> = model
        .views
        .iter()
        .filter(|v| v.class == gpr_class)
        .take(max_candidates)
        .map(|v| v.id)
        .collect::<Vec<_>>()
        .into();
    let machine = MachineId::new(machine_id).unwrap();
    let mut legality_regs = Vec::with_capacity(register_count as usize);
    let mut range_regs = Vec::with_capacity(register_count as usize);
    let mut frag_slab = Vec::with_capacity(register_count as usize);
    let mut interference = Vec::new();
    let mut copy_affinities = Vec::new();
    for id in 0..register_count {
        let start = LiveRangePoint(id * 2);
        let end = LiveRangePoint((id + clique_width) * 2);
        legality_regs.push((
            VirtualRegisterId(id),
            gpr_class,
            vec![(SelectedBlockId(0), start, end, Arc::clone(&views))],
            Vec::new(),
            Vec::new(),
        ));
        let frag_start = frag_slab.len();
        frag_slab.push(LiveRangeFragment {
            block: SelectedBlockId(0),
            start,
            end,
        });
        range_regs.push(VirtualLiveRange {
            virtual_register: VirtualRegisterId(id),
            class: gpr_class,
            occurrences: selected_instructions::LiveRangeSlice::EMPTY,
            fixed_constraints: selected_instructions::LiveRangeSlice::EMPTY,
            fragments: selected_instructions::LiveRangeSlice::from_parts(frag_start, 1),
            edge_connectors: selected_instructions::LiveRangeSlice::EMPTY,
        });
        let upper = (id + clique_width).min(register_count);
        for other in (id + 1)..upper {
            interference.push(selected_instructions::VirtualInterference {
                lower: VirtualRegisterId(id),
                higher: VirtualRegisterId(other),
            });
        }
        if id >= clique_width {
            copy_affinities.push(CopyAffinity {
                block: SelectedBlockId(0),
                instruction: SelectedInstructionId(id),
                source: VirtualRegisterId(id - clique_width),
                destination: VirtualRegisterId(id),
            });
        }
    }
    (
        FunctionAllocationLegality::from_register_spans(machine, legality_regs),
        FunctionLiveRanges {
            machine,
            block_domains: Vec::new(),
            virtual_occurrences: Box::new([]),
            virtual_fixed_constraints: Box::new([]),
            virtual_fragments: frag_slab.into_boxed_slice(),
            virtual_edge_connectors: Box::new([]),
            arch_actions: Box::new([]),
            arch_fragments: Box::new([]),
            arch_edge_connectors: Box::new([]),
            virtual_registers: range_regs,
            architectural_units: Vec::new(),
            interference: interference.into(),
            tied_pairs: Vec::new(),
            edge_transfers: Vec::new(),
            copy_affinities,
            consecutive_tuples: Vec::new(),
            early_clobbers: Vec::new(),
        },
    )
}

#[test]
fn aarch64_entry_copy_chain_keeps_the_argument_view_unless_it_interferes() {
    use selected_instructions::{VirtualRegister, VirtualRegisterOrigin};
    use semantic_vocabulary::{IntegerSign, IntegerType, PlaceId, ScalarType};

    let environment = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
    let physical = environment.physical();
    let view = |name| physical.model().view_named(name).unwrap().id;
    let mut scratch = PlacementScratch::default();
    for with_vectors in [false, true] {
        // The index (4) has the most conflicts and gets placed first.
        // The loop argument (3) follows, before its two transport copies.
        let (mut legality, mut ranges) = build_synthetic_function(&environment, 1, 8, 8, 1);
        ranges.interference = [(3, 4), (3, 5), (4, 5), (4, 6)]
            .map(|(lower, higher)| VirtualInterference {
                lower: VirtualRegisterId(lower),
                higher: VirtualRegisterId(higher),
            })
            .to_vec()
            .into();
        ranges.copy_affinities = vec![copy(0, 0, 1), copy(1, 1, 2), copy(2, 2, 3)];
        if with_vectors {
            // A high Q view exercises the slice allocator used by NEON kernels.
            let vector = view("q29");
            let class = physical.model().view(vector).unwrap().class;
            legality.virtual_registers[7].class = class;
            let span_index = legality.virtual_registers[7].spans.start as usize;
            let vec_cands: std::sync::Arc<[RegisterViewId]> = [vector].into();
            legality.spans[span_index].candidates_id =
                FunctionAllocationLegality::intern_candidate_set(
                    &mut legality.candidate_sets,
                    &vec_cands,
                );
            ranges.virtual_registers[7].class = class;
        }
        for (name, blocked) in [("x5", false), ("x0", false), ("x0", true)] {
            let incoming = view(name);
            let in_cands: std::sync::Arc<[RegisterViewId]> = [incoming].into();
            let in_id = FunctionAllocationLegality::intern_candidate_set(
                &mut legality.candidate_sets,
                &in_cands,
            );
            let s0 = legality.virtual_registers[0].spans.start as usize;
            legality.spans[s0].candidates_id = in_id;
            if blocked {
                let s4 = legality.virtual_registers[4].spans.start as usize;
                legality.spans[s4].candidates_id = in_id;
            }
            let mut function = synthetic_selected_function(Vec::new());
            function.virtual_registers.push(VirtualRegister {
                id: VirtualRegisterId(0),
                class: legality.virtual_registers[0].class,
                scalar_type: ScalarType::Integer(
                    IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
                ),
                origin: VirtualRegisterOrigin::StructuralParameter {
                    place: PlaceId::new(1).unwrap(),
                    parameter_index: 0,
                },
                definition_site: None,
                entry_fixed_view: Some(incoming),
            });
            let result = place_function(
                PlacementInputs {
                    function: 0,
                    legality: &legality,
                    ranges: &ranges,
                    selected: Some(&function),
                    physical,
                    avoid_mask: RegisterMask::EMPTY,
                    avoid_views: &[],
                },
                None,
                &mut scratch,
            )
            .unwrap();
            let homes = &result.assignments;
            assert_ne!(homes[3].view, homes[4].view);
            if blocked {
                assert_eq!(homes[4].view, incoming);
            } else {
                assert!(homes[..4].iter().all(|home| home.view == incoming));
            }
        }
    }
}

fn set_candidate_views(
    legality: &mut FunctionAllocationLegality,
    ranges: &mut FunctionLiveRanges,
    physical: &ValidatedPhysicalRegisterModel,
    register: usize,
    views: &[RegisterViewId],
) {
    let class = physical.model().view(views[0]).unwrap().class;
    let span = legality.virtual_registers[register].spans.start as usize;
    legality.virtual_registers[register].class = class;
    ranges.virtual_registers[register].class = class;
    let mut candidates = views.to_vec();
    candidates.sort_unstable();
    legality.spans[span].candidates_id = FunctionAllocationLegality::intern_candidate_set(
        &mut legality.candidate_sets,
        &candidates.into(),
    );
}

fn incoming_argument(
    physical: &ValidatedPhysicalRegisterModel,
    parameter_index: usize,
    view: RegisterViewId,
) -> selected_instructions::VirtualRegister {
    use selected_instructions::{VirtualRegister, VirtualRegisterOrigin};
    use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType, ValueId};
    let register = physical.model().view(view).unwrap();
    VirtualRegister {
        id: VirtualRegisterId(parameter_index as u32),
        class: register.class,
        scalar_type: ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, register.bits).unwrap(),
        ),
        origin: VirtualRegisterOrigin::EntryParameter {
            source_value: ValueId::new(parameter_index as u64 + 1).unwrap(),
            parameter_index,
        },
        definition_site: None,
        entry_fixed_view: Some(view),
    }
}

#[test]
fn entry_snapshots_coalesce_across_permuted_loop_parameters_and_vector_aliases() {
    let windows = NativeTarget::windows_x64();
    let system_v = &["rdi", "rsi", "rdx", "rcx", "r8", "r9", "r10"][..];
    let xmm = &["xmm0", "xmm1", "xmm2", "xmm3", "xmm4"][..];
    let ymm = &["ymm0", "ymm1", "ymm2", "ymm3", "ymm4"][..];
    let native = &["rcx", "rdx", "r8", "r9", "r10"][..];
    let neon = &["q0", "q1", "q2", "q3", "q4"][..];
    let mut scratch = PlacementScratch::default();
    // The last view is scratch. A temporary interferes with all loop
    // parameters and wins the first MRV tie, before either snapshot.
    for (target, bank, temporary_bank) in [
        (windows, native, native),
        (windows, system_v, system_v),
        (NativeTarget::linux_x64(), system_v, system_v),
        (windows, xmm, ymm),
        (NativeTarget::linux_x64(), ymm, xmm),
        (NativeTarget::linux_arm64(), neon, neon),
    ] {
        let environment = baseline_target_register_environment(target).unwrap();
        let physical = environment.physical();
        let views = |names: &[&str]| {
            names
                .iter()
                .map(|name| physical.model().view_named(name).unwrap().id)
                .collect::<Vec<_>>()
        };
        let candidates = views(bank);
        let temporaries = views(temporary_bank);
        let count = candidates.len() - 1;
        let temporary = 3 * count;
        let total = temporary + 1 + count;
        let (mut legality, mut ranges) =
            build_synthetic_function(&environment, 1, total as u32, 8, 1);
        let mut function = synthetic_selected_function(Vec::new());
        for (index, &incoming) in candidates[..count].iter().enumerate() {
            function
                .virtual_registers
                .push(incoming_argument(physical, index, incoming));
            set_candidate_views(&mut legality, &mut ranges, physical, index, &[incoming]);
        }
        for index in count..total {
            let pool = if index == temporary {
                &temporaries
            } else {
                &candidates
            };
            set_candidate_views(&mut legality, &mut ranges, physical, index, pool);
        }
        for lower in temporary..total {
            for higher in lower + 1..total {
                ranges.interference.push(VirtualInterference {
                    lower: VirtualRegisterId(lower as u32),
                    higher: VirtualRegisterId(higher as u32),
                });
            }
        }
        for rotation in 0..count {
            ranges.copy_affinities.clear();
            for index in 0..count {
                let parameter = temporary + 1 + (index + rotation) % count;
                let chain = [index, count + index, 2 * count + index, parameter];
                for pair in chain.windows(2) {
                    ranges.copy_affinities.push(copy(
                        ranges.copy_affinities.len() as u32,
                        pair[0] as u32,
                        pair[1] as u32,
                    ));
                }
            }
            let homes = place_function(
                PlacementInputs {
                    function: 0,
                    legality: &legality,
                    ranges: &ranges,
                    selected: Some(&function),
                    physical,
                    avoid_mask: RegisterMask::EMPTY,
                    avoid_views: &[],
                },
                None,
                &mut scratch,
            )
            .unwrap()
            .assignments;
            assert_eq!(
                homes[temporary].view, temporaries[count],
                "{target:?}, {bank:?}"
            );
            for edge in &ranges.copy_affinities {
                assert_eq!(
                    homes[edge.source.0 as usize].view, homes[edge.destination.0 as usize].view,
                    "{target:?}, {bank:?}, rotation {rotation}"
                );
            }
        }
    }
}

#[test]
fn windows_leaf_temporaries_prefer_volatile_gp_and_vector_views() {
    let environment = baseline_target_register_environment(NativeTarget::windows_x64()).unwrap();
    let physical = environment.physical();
    let view = |name| physical.model().view_named(name).unwrap().id;
    for (volatile, preserved) in [
        ("r10", "rbx"),
        ("r11", "rbp"),
        ("r10", "rdi"),
        ("r11", "rsi"),
        ("xmm5", "xmm6"),
        ("xmm5", "xmm15"),
    ] {
        let (mut legality, mut ranges) = build_synthetic_function(&environment, 1, 1, 2, 1);
        set_candidate_views(
            &mut legality,
            &mut ranges,
            physical,
            0,
            &[view(preserved), view(volatile)],
        );
        let homes = compute_function(0, &legality, &ranges, None, physical, None).unwrap();
        assert_eq!(
            homes.assignments[0].view,
            view(volatile),
            "{volatile} vs {preserved}"
        );
    }
}

#[test]
fn x86_entry_hint_stops_at_ipra_avoidance_call_clobbers_and_interference() {
    let environment = baseline_target_register_environment(NativeTarget::windows_x64()).unwrap();
    let physical = environment.physical();
    let view = |name| physical.model().view_named(name).unwrap().id;
    let incoming = view("rcx");
    let saved = view("rbx");
    let mut scratch = PlacementScratch::default();
    let (mut legality, mut ranges) = build_synthetic_function(&environment, 1, 4, 8, 1);
    let mut function = synthetic_selected_function(Vec::new());
    function
        .virtual_registers
        .push(incoming_argument(physical, 0, incoming));
    set_candidate_views(&mut legality, &mut ranges, physical, 0, &[incoming]);
    for index in 1..4 {
        set_candidate_views(
            &mut legality,
            &mut ranges,
            physical,
            index,
            &[incoming, saved, view("r10")],
        );
    }
    let place = |legality: &FunctionAllocationLegality,
                 ranges: &FunctionLiveRanges,
                 avoid_mask,
                 scratch: &mut PlacementScratch| {
        place_function(
            PlacementInputs {
                function: 0,
                legality,
                ranges,
                selected: Some(&function),
                physical,
                avoid_mask,
                avoid_views: &[],
            },
            None,
            scratch,
        )
        .unwrap()
        .assignments
    };
    let protected = RegisterMask::bit(usize::from(incoming.0));
    let homes = place(&legality, &ranges, protected, &mut scratch);
    assert_eq!(homes[0].view, incoming);
    assert!((0..4).all(|domain| scratch.affinities.entry_view(domain).is_none()));
    // A call crossing the second snapshot excludes every volatile home.
    set_candidate_views(&mut legality, &mut ranges, physical, 2, &[saved]);
    let homes = place(&legality, &ranges, RegisterMask::EMPTY, &mut scratch);
    assert_eq!(homes[2].view, saved);
    assert_eq!(scratch.affinities.entry_view(1), Some(incoming));
    assert_eq!(scratch.affinities.entry_view(3), None);
    set_candidate_views(
        &mut legality,
        &mut ranges,
        physical,
        2,
        &[incoming, saved, view("r10")],
    );
    ranges.interference.push(VirtualInterference {
        lower: VirtualRegisterId(1),
        higher: VirtualRegisterId(2),
    });
    let homes = place(&legality, &ranges, RegisterMask::EMPTY, &mut scratch);
    assert_ne!(homes[1].view, homes[2].view);
    assert_eq!(homes[2].view, view("r10"));
    assert_eq!(scratch.affinities.entry_view(3), None);
}

#[test]
fn placement_scratch_reuse_matches_fresh_across_heterogeneous_functions() {
    let env = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    let cases = [
        build_synthetic_function(&env, 1, 6, 8, 3),
        build_synthetic_function(&env, 2, 48, 12, 6),
        build_synthetic_function(&env, 3, 0, 8, 1),
        // High pressure failure (clique 5 into 3 candidates) followed by valid functions.
        build_synthetic_function(&env, 4, 8, 3, 5),
        build_synthetic_function(&env, 5, 12, 8, 4),
        // Exceeds any small fixed cap (160 registers) to verify zero hard caps.
        build_synthetic_function(&env, 6, 160, 12, 5),
        build_synthetic_function(&env, 7, 10, 8, 3),
    ];
    let mut scratch = PlacementScratch::default();
    for (index, (legality, ranges)) in cases.iter().enumerate() {
        let fresh = compute_function(index, legality, ranges, None, env.physical(), None);
        let reused = place_function(
            PlacementInputs {
                function: index,
                legality,
                ranges,
                selected: None,
                physical: env.physical(),
                avoid_mask: RegisterMask::EMPTY,
                avoid_views: &[],
            },
            None,
            &mut scratch,
        );
        assert_eq!(reused, fresh, "mismatch on synthetic function {index}");
    }
    assert!(scratch.domain_of.capacity() >= 160);
    assert!(scratch.homes.capacity() >= 160);
}

fn run_base_copy_allocation_case(redefine_base_while_copy_live: bool) -> (bool, bool) {
    use register_homes::AllocatorAvailabilityPolicy;
    use register_model::RegisterOperandAccess;
    use selected_instruction_analyses::{
        analyze_allocation_legality, analyze_live_ranges, analyze_liveness,
        materialize_allocator_availability,
    };
    use selected_instructions::{
        SelectedBlock, SelectedBlockOrigin, SelectedFunctionContracts, SelectedInstruction,
        SelectedInstructionKind, SelectedInstructionPlan, SelectedInstructionProvenance,
        SelectedOperand, SelectedTerminator, VirtualRegister, VirtualRegisterOrigin,
    };
    use semantic_vocabulary::{
        BlockId, EdgeId, IntegerSign, IntegerType, PlaceId, ScalarType, ValueId,
        WorkScheduleIdentity,
    };
    use std::sync::Arc;
    use terminal_psi::{SemanticFingerprint, TerminalPsiIdentity, VocabularyMarker};

    struct TestSelectedView {
        plan: Arc<SelectedInstructionPlan>,
    }

    impl selected_instruction_analyses::SelectedProgramView for TestSelectedView {
        fn selected_plan(&self) -> &SelectedInstructionPlan {
            &self.plan
        }

        fn shared_selected_plan(&self) -> Arc<SelectedInstructionPlan> {
            Arc::clone(&self.plan)
        }

        fn optimization_unit_identity(&self) -> optimization_core::OptimizationUnitIdentity {
            optimization_core::OptimizationUnitIdentity::from_bytes([3; 32])
        }

        fn work_schedule_identity(&self) -> WorkScheduleIdentity {
            WorkScheduleIdentity::new(1).unwrap()
        }
    }

    let target = NativeTarget::linux_x64();
    let environment = baseline_target_register_environment(target).unwrap();
    let physical = environment.physical();
    let keys = environment.selected_keys();
    let rdi = physical.model().view_named("rdi").unwrap().id;
    let rsi = physical.model().view_named("rsi").unwrap().id;
    let gpr_class = physical.model().view(rdi).unwrap().class;
    let u64_type = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let machine = MachineId::new(1).unwrap();
    let block_id = SelectedBlockId(0);

    let make_op = |operand: u16, reg_id: u32, access: RegisterOperandAccess| SelectedOperand {
        operand,
        virtual_register: VirtualRegisterId(reg_id),
        access,
        class: gpr_class,
        fixed_view: None,
        tied_to: None,
        early_clobber: false,
    };
    let make_inst = |id: u32,
                     kind: SelectedInstructionKind,
                     constraint: register_model::RegisterConstraintKey,
                     operands: Vec<SelectedOperand>| {
        SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint,
            operands: operands.into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        }
    };

    let load64_key = keys.load64.unwrap();
    let mut instructions = vec![
        // v2 = CopyI64(v0)  (base pointer copy while v0 remains live)
        make_inst(
            0,
            SelectedInstructionKind::CopyI64,
            keys.copy_i64,
            vec![
                make_op(0, 0, RegisterOperandAccess::Use),
                make_op(1, 2, RegisterOperandAccess::Def),
            ],
        ),
        // v3 = Load64 [v2 + 0]
        make_inst(
            1,
            SelectedInstructionKind::Load64 { byte_offset: 0 },
            load64_key,
            vec![
                make_op(0, 2, RegisterOperandAccess::Use),
                make_op(1, 3, RegisterOperandAccess::Def),
            ],
        ),
    ];
    if redefine_base_while_copy_live {
        // Redefine v0 while v2 is still live for the subsequent memory ops!
        instructions.push(make_inst(
            2,
            SelectedInstructionKind::WrappingAddI64,
            keys.add_i64,
            vec![
                make_op(0, 0, RegisterOperandAccess::Use),
                make_op(1, 1, RegisterOperandAccess::Use),
                make_op(2, 0, RegisterOperandAccess::Def),
            ],
        ));
    }
    // v4 = Load64 [v2 + 8]
    instructions.push(make_inst(
        3,
        SelectedInstructionKind::Load64 { byte_offset: 8 },
        load64_key,
        vec![
            make_op(0, 2, RegisterOperandAccess::Use),
            make_op(1, 4, RegisterOperandAccess::Def),
        ],
    ));
    // v5 = Load64 [v2 + 16]
    instructions.push(make_inst(
        4,
        SelectedInstructionKind::Load64 { byte_offset: 16 },
        load64_key,
        vec![
            make_op(0, 2, RegisterOperandAccess::Use),
            make_op(1, 5, RegisterOperandAccess::Def),
        ],
    ));
    // v6 = Load64 [v0 + 24]  (keeps original base v0 live across all [v2+off] ops!)
    instructions.push(make_inst(
        5,
        SelectedInstructionKind::Load64 { byte_offset: 24 },
        load64_key,
        vec![
            make_op(0, 0, RegisterOperandAccess::Use),
            make_op(1, 6, RegisterOperandAccess::Def),
        ],
    ));
    // v7 = WrappingAddI64(v3, v4); v8 = WrappingAddI64(v5, v6) so all loads stay live.
    instructions.push(make_inst(
        6,
        SelectedInstructionKind::WrappingAddI64,
        keys.add_i64,
        vec![
            make_op(0, 3, RegisterOperandAccess::Use),
            make_op(1, 4, RegisterOperandAccess::Use),
            make_op(2, 7, RegisterOperandAccess::Def),
        ],
    ));
    instructions.push(make_inst(
        7,
        SelectedInstructionKind::WrappingAddI64,
        keys.add_i64,
        vec![
            make_op(0, 5, RegisterOperandAccess::Use),
            make_op(1, 6, RegisterOperandAccess::Use),
            make_op(2, 8, RegisterOperandAccess::Def),
        ],
    ));

    let make_result_vreg = |id: u32, inst: u32, value: u64| VirtualRegister {
        id: VirtualRegisterId(id),
        scalar_type: u64_type,
        class: gpr_class,
        origin: VirtualRegisterOrigin::InstructionResult {
            instruction: SelectedInstructionId(inst),
            source_value: ValueId::new(value).unwrap(),
        },
        definition_site: None,
        entry_fixed_view: None,
    };

    let function = SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            machine,
            attachment: None,
            provenance: target_vocabulary::TerminalPsiProvenance::default(),
            structural: None,
            structural_block_parameters: Vec::new(),
            local_storage_slots: Vec::new(),
            outgoing_arguments: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            virtual_registers: vec![
                VirtualRegister {
                    id: VirtualRegisterId(0),
                    scalar_type: u64_type,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::StructuralParameter {
                        place: PlaceId::new(1).unwrap(),
                        parameter_index: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: Some(rdi),
                },
                VirtualRegister {
                    id: VirtualRegisterId(1),
                    scalar_type: u64_type,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::StructuralParameter {
                        place: PlaceId::new(2).unwrap(),
                        parameter_index: 1,
                    },
                    definition_site: None,
                    entry_fixed_view: Some(rsi),
                },
                make_result_vreg(2, 0, 1),
                make_result_vreg(3, 1, 2),
                make_result_vreg(4, 3, 3),
                make_result_vreg(5, 4, 4),
                make_result_vreg(6, 5, 5),
                make_result_vreg(7, 6, 6),
                make_result_vreg(8, 7, 7),
            ],
        }),
        entry_block: block_id,
        blocks: vec![SelectedBlock {
            id: block_id,
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions,
            terminator: SelectedTerminator::Return {
                psi_return_edge: EdgeId::new(1).unwrap(),
                instruction: make_inst(
                    8,
                    SelectedInstructionKind::ReturnUnit,
                    keys.return_unit,
                    Vec::new(),
                ),
            },
        }]
        .into(),
    };

    let plan = Arc::new(SelectedInstructionPlan {
        contracts: Arc::new(selected_instructions::SelectedProgramContracts::default()),
        psi: TerminalPsiIdentity {
            vocabulary_marker: VocabularyMarker::CURRENT,
            program_fingerprint: SemanticFingerprint::from_bytes([7; 32]),
        },
        work_schedule: WorkScheduleIdentity::new(1).unwrap(),
        target,
        entry: machine,
        functions: vec![function].into(),
    });
    let view = TestSelectedView {
        plan: Arc::clone(&plan),
    };
    let liveness = analyze_liveness(&view).unwrap();
    let ranges = analyze_live_ranges(&view, &liveness).unwrap();
    let availability = materialize_allocator_availability(
        environment.identity(),
        environment.target(),
        environment.physical(),
        environment.constraints(),
        environment.reservations(),
        &environment.allocation_constraint_keys(),
        AllocatorAvailabilityPolicy::AllEnvironmentAllocatableViewsV1,
    )
    .unwrap();
    let legality = analyze_allocation_legality(
        &ranges,
        &availability,
        environment.identity(),
        environment.physical(),
        environment.constraints(),
        environment.reservations(),
        &environment.allocation_constraint_keys(),
    )
    .unwrap();

    let fn_ranges = &ranges.plan().functions[0];
    let fn_legality = &legality.plan().functions[0];
    let homes = compute_function(
        0,
        fn_legality,
        fn_ranges,
        Some(&plan.functions[0]),
        physical,
        None,
    )
    .unwrap();
    let home_of = |reg_id: u32| {
        homes
            .assignments
            .iter()
            .find(|entry| entry.virtual_register == VirtualRegisterId(reg_id))
            .unwrap()
            .view
    };
    let interferes = fn_ranges
        .interference
        .binary_search(&VirtualInterference {
            lower: VirtualRegisterId(0),
            higher: VirtualRegisterId(2),
        })
        .is_ok();
    let coalesced = home_of(0) == home_of(2);
    (interferes, coalesced)
}

#[test]
fn base_pointer_copy_feeding_memory_stores_coalesces_while_source_remains_live() {
    let (interferes, coalesced) = run_base_copy_allocation_case(false);
    assert!(
        !interferes,
        "pure base-pointer copy must not falsely interfere with unmodified live source"
    );
    assert!(
        coalesced,
        "base-pointer copy feeding multiple stores must coalesce into source register"
    );
}

#[test]
fn base_pointer_copy_never_coalesces_when_source_is_redefined_while_copy_is_live() {
    let (interferes, coalesced) = run_base_copy_allocation_case(true);
    assert!(
        interferes,
        "redefining source while copy is live must remain a true interference edge"
    );
    assert!(
        !coalesced,
        "allocator must never coalesce copy with source modified during copy live range"
    );
}

#[test]
fn x86_two_address_shift_left_immediate_only_ties_shift_four_or_more() {
    use selected_instructions::SelectedInstructionKind;

    let env = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    let gpr_class = env
        .constraint(env.selected_keys().copy_i64)
        .unwrap()
        .operands[0]
        .class;
    let gpr_views: Vec<RegisterViewId> = env
        .physical()
        .model()
        .class(gpr_class)
        .unwrap()
        .views
        .iter()
        .take(4)
        .copied()
        .collect();
    let source_view = gpr_views[0];
    let all_mask = gpr_views.iter().fold(RegisterMask::EMPTY, |mask, view| {
        mask | RegisterMask::bit(usize::from(view.0))
    });

    let legality: Vec<_> = (0..2)
        .map(|id| VirtualRegisterAllocationLegality {
            virtual_register: VirtualRegisterId(id),
            class: gpr_class,
            spans: register_homes::LegalitySpanSlice::EMPTY,
            early_clobber_points: Vec::new(),
            entry_transitions: Vec::new(),
        })
        .collect();
    let masks = [all_mask, all_mask];
    let domains = setup_domains(&legality, &masks);
    let domain_of = [0u32, 1u32];
    let ranges = FunctionLiveRanges {
        machine: MachineId::new(1).unwrap(),
        block_domains: Vec::new(),
        virtual_occurrences: Box::new([]),
        virtual_fixed_constraints: Box::new([]),
        virtual_fragments: Box::new([]),
        virtual_edge_connectors: Box::new([]),
        arch_actions: Box::new([]),
        arch_fragments: Box::new([]),
        arch_edge_connectors: Box::new([]),
        virtual_registers: Vec::new(),
        architectural_units: Vec::new(),
        interference: Vec::new().into(),
        tied_pairs: Vec::new(),
        edge_transfers: Vec::new(),
        copy_affinities: Vec::new(),
        consecutive_tuples: Vec::new(),
        early_clobbers: Vec::new(),
    };
    let affinities = PreparedAffinities::new(domains.len(), &domain_of, &ranges.copy_affinities);
    let conflicts = PreparedConflicts::new(
        0,
        &domains,
        &domain_of,
        &ranges,
        env.physical(),
        &affinities,
    )
    .unwrap();
    let viable_masks = [all_mask, all_mask];
    let active = [false, true];
    let homes = [Some(source_view), None];

    for shift in [1u8, 2, 3] {
        let selected = synthetic_selected_function(vec![synthetic_inst(
            0,
            SelectedInstructionKind::ShiftLeftI64Immediate { shift },
            gpr_class,
            &[0],
            1,
        )]);
        let two_address = PreparedTwoAddressPreferences::new(
            env.physical().model().architecture,
            domains.len(),
            &domain_of,
            Some(&selected),
            &conflicts,
        );
        assert_eq!(
            two_address.narrow_mask(1, all_mask, &viable_masks, &active, &homes, &[]),
            all_mask,
            "shift={shift} must not impose a two-address dst==src tie on x86-64"
        );
    }

    for shift in [4u8, 63] {
        let selected = synthetic_selected_function(vec![synthetic_inst(
            0,
            SelectedInstructionKind::ShiftLeftI64Immediate { shift },
            gpr_class,
            &[0],
            1,
        )]);
        let two_address = PreparedTwoAddressPreferences::new(
            env.physical().model().architecture,
            domains.len(),
            &domain_of,
            Some(&selected),
            &conflicts,
        );
        assert_eq!(
            two_address.narrow_mask(1, all_mask, &viable_masks, &active, &homes, &[]),
            RegisterMask::bit(usize::from(source_view.0)),
            "shift={shift} must keep its two-address dst==src tie on x86-64"
        );
    }
}
