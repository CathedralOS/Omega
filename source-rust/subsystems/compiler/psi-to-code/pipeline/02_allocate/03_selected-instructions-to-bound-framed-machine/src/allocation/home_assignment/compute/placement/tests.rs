use super::*;
use register_environment::{
    ValidatedTargetRegisterEnvironment, baseline_target_register_environment,
};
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

fn view_bit(view: RegisterViewId) -> RegisterMask {
    RegisterMask::bit(usize::from(view.0))
}

fn views_mask(views: &[RegisterViewId]) -> RegisterMask {
    views
        .iter()
        .fold(RegisterMask::EMPTY, |mask, &view| mask | view_bit(view))
}

fn class_views(
    environment: &ValidatedTargetRegisterEnvironment,
    class: register_model::RegisterClassId,
    count: usize,
) -> Vec<RegisterViewId> {
    environment
        .physical()
        .model()
        .class(class)
        .unwrap()
        .views
        .iter()
        .take(count)
        .copied()
        .collect()
}

fn uniform_legality(
    count: usize,
    class: register_model::RegisterClassId,
) -> Vec<VirtualRegisterAllocationLegality> {
    (0..count as u32)
        .map(|register_id| VirtualRegisterAllocationLegality {
            virtual_register: VirtualRegisterId(register_id),
            class,
            spans: register_homes::LegalitySpanSlice::EMPTY,
            early_clobber_points: Vec::new(),
            entry_transitions: Vec::new(),
        })
        .collect()
}

fn empty_ranges(machine_id: u64) -> FunctionLiveRanges {
    FunctionLiveRanges {
        machine: MachineId::new(machine_id).unwrap(),
        block_domains: Default::default(),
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
    }
}

fn interfering(pairs: &[(u32, u32)]) -> selected_instructions::VirtualInterferences {
    pairs
        .iter()
        .map(|&(lower, higher)| VirtualInterference {
            lower: VirtualRegisterId(lower),
            higher: VirtualRegisterId(higher),
        })
        .collect::<Vec<_>>()
        .into()
}

fn setup_domains(
    legality: &[VirtualRegisterAllocationLegality],
    masks: &[RegisterMask],
) -> Vec<AllocationDomain> {
    legality
        .iter()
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

struct PlacementFixture {
    environment: ValidatedTargetRegisterEnvironment,
    domains: Vec<AllocationDomain>,
    masks: Vec<RegisterMask>,
    affinities: PreparedAffinities,
    two_address: PreparedTwoAddressPreferences,
    consecutive: PreparedConsecutiveTuples,
    conflicts: PreparedConflicts,
    viable: ViableViewPool,
}

impl PlacementFixture {
    fn new(
        environment: ValidatedTargetRegisterEnvironment,
        class: register_model::RegisterClassId,
        masks: Vec<RegisterMask>,
        ranges: &FunctionLiveRanges,
        selected: Option<&SelectedFunction>,
        block_depths: Option<&[u32]>,
    ) -> Self {
        let count = masks.len();
        let legality = uniform_legality(count, class);
        let domains = setup_domains(&legality, &masks);
        let domain_of: Vec<u32> = (0..count as u32).collect();
        let affinities = match block_depths {
            Some(depths) => PreparedAffinities::new_weighted(
                domains.len(),
                &domain_of,
                &ranges.copy_affinities,
                depths,
            ),
            None => PreparedAffinities::new(domains.len(), &domain_of, &ranges.copy_affinities),
        };
        let consecutive =
            PreparedConsecutiveTuples::new(domains.len(), &domain_of, &ranges.consecutive_tuples);
        let conflicts = PreparedConflicts::new(
            0,
            &domains,
            &domain_of,
            ranges,
            environment.physical(),
            &affinities,
        )
        .unwrap();
        let two_address = match selected {
            Some(function) => PreparedTwoAddressPreferences::new(
                environment.physical().model().architecture,
                domains.len(),
                &domain_of,
                Some(function),
                &conflicts,
            ),
            None => PreparedTwoAddressPreferences::empty(),
        };
        let viable = ViableViewPool::from_domains(&domains);
        Self {
            environment,
            domains,
            masks,
            affinities,
            two_address,
            consecutive,
            conflicts,
            viable,
        }
    }

    fn tables(&self) -> PreparedPlacementTables<'_> {
        PreparedPlacementTables {
            affinities: &self.affinities,
            two_address: &self.two_address,
            consecutive: &self.consecutive,
            conflicts: &self.conflicts,
        }
    }

    fn read_state<'a>(
        &'a self,
        active: &'a [bool],
        homes: &'a [Option<RegisterViewId>],
    ) -> PlacementReadState<'a> {
        PlacementReadState {
            domains: &self.domains,
            active,
            homes,
            physical: self.environment.physical(),
        }
    }

    fn choose_mask(
        &self,
        domain: usize,
        assigned_partner_mask: &[RegisterMask],
        active: &[bool],
        homes: &[Option<RegisterViewId>],
    ) -> Option<RegisterViewId> {
        let read_state = self.read_state(active, homes);
        let prepared = self.tables();
        let metrics: Vec<DomainPlacementMetrics> = self
            .masks
            .iter()
            .map(|mask| DomainPlacementMetrics {
                degree: 0,
                viable_count: mask.count_ones(),
            })
            .collect();
        preferred_view_mask(
            domain,
            &self.masks,
            &metrics,
            assigned_partner_mask,
            &read_state,
            &prepared,
            ViewChoice::neutral(),
        )
    }

    fn choose_fallback(
        &self,
        domain: usize,
        active: &[bool],
        homes: &[Option<RegisterViewId>],
    ) -> Option<RegisterViewId> {
        let read_state = self.read_state(active, homes);
        let prepared = self.tables();
        preferred_view(
            domain,
            &self.viable,
            &read_state,
            &prepared,
            ViewChoice::neutral(),
        )
    }

    fn assert_both(
        &self,
        domain: usize,
        assigned_partner_mask: &[RegisterMask],
        active: &[bool],
        homes: &[Option<RegisterViewId>],
        expected: Option<RegisterViewId>,
    ) {
        assert_eq!(
            self.choose_mask(domain, assigned_partner_mask, active, homes),
            expected
        );
        assert_eq!(self.choose_fallback(domain, active, homes), expected);
    }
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
    let first = physical.model().view_named("xmm31").unwrap();
    let second = physical.model().view_named("xmm30").unwrap();
    assert!(first.id.0 >= 128 && second.id.0 >= 128);
    let shared = view_bit(first.id);
    let mut ranges = empty_ranges(1);
    ranges.copy_affinities = vec![copy(0, 0, 1)];
    let fixture = PlacementFixture::new(
        environment.clone(),
        first.class,
        vec![shared, shared | view_bit(second.id)],
        &ranges,
        None,
        None,
    );
    assert!(fixture.conflicts.uses_bitmasks());
    let preference = PreservationPreference::with_avoided_views(
        environment.physical(),
        RegisterMask::EMPTY,
        &[],
    );
    let mut colors = [first.id, second.id];
    recolor::exchange::refine(
        &fixture.domains,
        &fixture.conflicts,
        &fixture.affinities,
        &preference,
        &mut colors,
        128,
    );
    assert_eq!(colors, [first.id, first.id]);
}

#[test]
fn two_hop_copy_chain_coalesces_into_higher_assigned_target() {
    let environment = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
    let class = environment.physical().model().views[0].class;
    let gpr_views = class_views(&environment, class, 8);
    let (low, high) = (gpr_views[0], gpr_views[5]);
    assert_ne!(low, high);
    let all_mask = views_mask(&gpr_views);
    let mut ranges = empty_ranges(1);
    ranges.copy_affinities = vec![copy(0, 1, 2), copy(1, 2, 0)];
    let fixture = PlacementFixture::new(
        environment,
        class,
        vec![view_bit(high), all_mask, all_mask],
        &ranges,
        None,
        None,
    );
    let assigned_partner_mask = [RegisterMask::EMPTY, RegisterMask::EMPTY, view_bit(high)];
    fixture.assert_both(
        1,
        &assigned_partner_mask,
        &[false, false, true],
        &[Some(high), None, None],
        Some(high),
    );
}

#[test]
fn multi_partner_votes_prefer_net_gain_view_over_zero_gain_lower_view() {
    let environment = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
    let class = environment.physical().model().views[0].class;
    let gpr_views = class_views(&environment, class, 8);
    let high = gpr_views[5];
    let all_mask = views_mask(&gpr_views);
    let mut ranges = empty_ranges(1);
    ranges.copy_affinities = vec![copy(0, 1, 2), copy(1, 2, 0), copy(2, 1, 3)];
    let fixture = PlacementFixture::new(
        environment,
        class,
        vec![view_bit(high), all_mask, all_mask, all_mask],
        &ranges,
        None,
        None,
    );
    let assigned_partner_mask = [
        RegisterMask::EMPTY,
        RegisterMask::EMPTY,
        view_bit(high),
        RegisterMask::EMPTY,
    ];
    fixture.assert_both(
        1,
        &assigned_partner_mask,
        &[false, false, true, true],
        &[Some(high), None, None, None],
        Some(high),
    );
}

#[test]
fn unreachable_partner_peak_preserves_neighbor_affinity_avoidance() {
    let environment = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
    let class = environment.physical().model().views[0].class;
    let gpr_views = class_views(&environment, class, 8);
    let (low, next, high) = (gpr_views[0], gpr_views[1], gpr_views[5]);
    let all_mask = views_mask(&gpr_views);
    let without_high = all_mask & !view_bit(high);
    let mut ranges = empty_ranges(1);
    ranges.interference = interfering(&[(1, 3)]);
    ranges.copy_affinities = vec![copy(0, 1, 2), copy(1, 2, 0), copy(2, 3, 4)];
    let fixture = PlacementFixture::new(
        environment,
        class,
        vec![
            view_bit(high),
            without_high,
            all_mask,
            all_mask,
            view_bit(low),
        ],
        &ranges,
        None,
        None,
    );
    assert!(fixture.conflicts.uses_bitmasks());
    let assigned_partner_mask = [
        RegisterMask::EMPTY,
        RegisterMask::EMPTY,
        view_bit(high),
        view_bit(low),
        RegisterMask::EMPTY,
    ];
    assert_eq!(
        fixture.choose_mask(
            1,
            &assigned_partner_mask,
            &[false, false, true, true, false],
            &[Some(high), None, None, None, Some(low)],
        ),
        Some(next)
    );
}

#[test]
fn consecutive_tuple_steers_slot3_to_v3_and_partners_to_v0_v1_v2() {
    let environment = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
    let vec_class = environment
        .constraint(environment.selected_keys().packed_add_i16x8_reg.unwrap())
        .unwrap()
        .operands[2]
        .class;
    let vec_views = class_views(&environment, vec_class, 8);
    let all_mask = views_mask(&vec_views);
    let mut ranges = empty_ranges(1);
    ranges.consecutive_tuples = vec![ConsecutiveRegisterTuple {
        count: 4,
        registers: [0, 1, 2, 3].map(VirtualRegisterId),
    }];
    let fixture = PlacementFixture::new(
        environment,
        vec_class,
        vec![all_mask; 4],
        &ranges,
        None,
        None,
    );
    let assigned_partner_mask = [RegisterMask::EMPTY; 4];
    let mut homes = [None; 4];

    let slot3 = fixture.choose_mask(
        3,
        &assigned_partner_mask,
        &[true, true, true, false],
        &homes,
    );
    assert_eq!(slot3, Some(vec_views[3]));
    homes[3] = slot3;

    let slot0 = fixture.choose_mask(
        0,
        &assigned_partner_mask,
        &[false, true, true, false],
        &homes,
    );
    assert_eq!(slot0, Some(vec_views[0]));
}

pub(super) fn synthetic_selected_function(
    instructions: Vec<selected_instructions::SelectedInstruction>,
) -> SelectedFunction {
    use selected_instructions::{
        SelectedBlock, SelectedBlockOrigin, SelectedFunctionContracts, SelectedInstruction,
        SelectedInstructionKind, SelectedInstructionProvenance, SelectedTerminator,
    };
    let block = SelectedBlockId(0);
    SelectedFunction {
        contracts: std::sync::Arc::new(SelectedFunctionContracts {
            payloads: Default::default(),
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
    let make_op = |operand, register, access| SelectedOperand {
        operand,
        virtual_register: VirtualRegisterId(register),
        access,
        class,
        fixed_view: None,
        tied_to: None,
        early_clobber: false,
    };
    let mut operands: Vec<_> = uses
        .iter()
        .enumerate()
        .map(|(index, &register)| make_op(index as u16, register, RegisterOperandAccess::Use))
        .collect();
    operands.push(make_op(uses.len() as u16, def, RegisterOperandAccess::Def));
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

    let environment = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    let fp_class = environment
        .constraint(environment.selected_keys().scalar_float_binary_reg.unwrap())
        .unwrap()
        .operands[0]
        .class;
    let fp_views = class_views(&environment, fp_class, 4);
    let (xmm0, xmm1) = (fp_views[0], fp_views[1]);
    let all_mask = views_mask(&fp_views);

    let mut ranges = empty_ranges(1);
    ranges.interference = interfering(&[(0, 1), (2, 3)]);
    ranges.copy_affinities = vec![copy(2, 4, 5)];
    let selected = synthetic_selected_function(vec![
        synthetic_inst(
            0,
            SelectedInstructionKind::ScalarFloatBinaryReg {
                form: IeeeFloatArithmeticForm {
                    format: IeeeFloatFormat::Binary64,
                    operation: IeeeFloatArithmeticOperation::Multiply,
                },
            },
            fp_class,
            &[0, 1],
            2,
        ),
        synthetic_inst(
            1,
            SelectedInstructionKind::ScalarFloatBinaryReg {
                form: IeeeFloatArithmeticForm {
                    format: IeeeFloatFormat::Binary64,
                    operation: IeeeFloatArithmeticOperation::Add,
                },
            },
            fp_class,
            &[3, 2],
            4,
        ),
    ]);
    let fixture = PlacementFixture::new(
        environment,
        fp_class,
        vec![
            all_mask,
            all_mask,
            all_mask,
            all_mask,
            all_mask,
            view_bit(xmm0),
        ],
        &ranges,
        Some(&selected),
        None,
    );
    let mut homes = [None, None, None, None, None, Some(xmm0)];
    let assigned_partner_mask = [
        RegisterMask::EMPTY,
        RegisterMask::EMPTY,
        RegisterMask::EMPTY,
        RegisterMask::EMPTY,
        view_bit(xmm0),
        RegisterMask::EMPTY,
    ];

    fixture.assert_both(
        0,
        &assigned_partner_mask,
        &[false, true, true, true, true, false],
        &homes,
        Some(xmm1),
    );
    homes[0] = Some(xmm1);
    fixture.assert_both(
        2,
        &assigned_partner_mask,
        &[false, true, false, true, true, false],
        &homes,
        Some(xmm1),
    );
    homes[2] = Some(xmm1);
    fixture.assert_both(
        3,
        &assigned_partner_mask,
        &[false, true, false, false, true, false],
        &homes,
        Some(xmm0),
    );
}

#[test]
fn x86_select_i64_coalesces_dst_with_when_false_or_when_true() {
    use selected_instructions::{SelectI64Condition, SelectedInstructionKind};

    let environment = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    let gpr_class = environment.physical().model().views[0].class;
    let gpr_views = class_views(&environment, gpr_class, 4);
    let (r1, r2) = (gpr_views[1], gpr_views[2]);
    let all_mask = views_mask(&gpr_views);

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
    let fixture = PlacementFixture::new(
        environment,
        gpr_class,
        vec![all_mask; 6],
        &empty_ranges(1),
        Some(&selected),
        None,
    );
    let assigned_partner_mask = [RegisterMask::EMPTY; 6];
    let homes = [None, Some(r2), None, Some(r1), None, None];
    let active = [true, false, false, false, true, false];
    assert_eq!(
        fixture.choose_mask(2, &assigned_partner_mask, &active, &homes),
        Some(r2)
    );
    assert_eq!(
        fixture.choose_mask(5, &assigned_partner_mask, &active, &homes),
        Some(r1)
    );
}

#[test]
fn x86_two_address_integer_ops_match_commutative_avoid_sub_rhs_and_skip_interfering() {
    use selected_instructions::SelectedInstructionKind;

    let environment = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    let gpr_class = environment.physical().model().views[0].class;
    let gpr_views = class_views(&environment, gpr_class, 4);
    let (r0, r1, r2) = (gpr_views[0], gpr_views[1], gpr_views[2]);
    let all_mask = views_mask(&gpr_views);

    let mut ranges = empty_ranges(1);
    ranges.interference = interfering(&[(6, 8)]);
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
    let fixture = PlacementFixture::new(
        environment,
        gpr_class,
        vec![all_mask; 9],
        &ranges,
        Some(&selected),
        None,
    );
    let assigned_partner_mask = [RegisterMask::EMPTY; 9];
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
    fixture.assert_both(2, &assigned_partner_mask, &active, &homes, Some(r2));
    fixture.assert_both(5, &assigned_partner_mask, &active, &homes, Some(r1));
    assert_eq!(
        fixture.choose_mask(8, &assigned_partner_mask, &active, &homes),
        Some(r0)
    );
}

fn assert_aarch64_three_src_acc_coalescing(
    first_kind: selected_instructions::SelectedInstructionKind,
    second_kind: selected_instructions::SelectedInstructionKind,
) {
    let environment = baseline_target_register_environment(NativeTarget::macos_arm64()).unwrap();
    let vec_class = environment
        .physical()
        .model()
        .view_named("q0")
        .unwrap()
        .class;
    let views = class_views(&environment, vec_class, 3);
    let (v0, v1, v2) = (views[0], views[1], views[2]);
    let all_mask = views_mask(&views);

    let mut ranges = empty_ranges(1);
    ranges.interference = interfering(&[(6, 7)]);
    let selected = synthetic_selected_function(vec![
        synthetic_inst(0, first_kind, vec_class, &[0, 1, 2], 3),
        synthetic_inst(1, second_kind, vec_class, &[4, 5, 6], 7),
    ]);
    let fixture = PlacementFixture::new(
        environment,
        vec_class,
        vec![all_mask; 8],
        &ranges,
        Some(&selected),
        None,
    );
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
    fixture.assert_both(3, &assigned_partner_mask, &active, &homes, Some(v2));
    fixture.assert_both(7, &assigned_partner_mask, &active, &homes, Some(v2));
}

#[test]
fn aarch64_mla_and_umlal_coalesce_accumulator_and_avoid_source_aliasing() {
    use selected_instructions::SelectedInstructionKind;
    assert_aarch64_three_src_acc_coalescing(
        SelectedInstructionKind::PackedWidenMulAddU8x8ToU16x8Reg,
        SelectedInstructionKind::PackedMulAddI16x8Reg,
    );
}

#[test]
fn aarch64_udot_and_sdot_add_coalesce_accumulator_and_avoid_source_aliasing() {
    use selected_instructions::SelectedInstructionKind;
    assert_aarch64_three_src_acc_coalescing(
        SelectedInstructionKind::PackedUdotAddU8x16ToU32x4Reg,
        SelectedInstructionKind::PackedSdotAddI8x16ToI32x4Reg,
    );
}

#[test]
fn partner_votes_inline_spill_and_consecutive_unmapped_agree_with_fallback() {
    let environment = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
    let class = environment.physical().model().views[0].class;
    let gpr_views = class_views(&environment, class, 8);
    let (target_a, target_b) = (gpr_views[4], gpr_views[6]);
    let all_mask = views_mask(&gpr_views);

    let count = 21usize;
    let mut masks = vec![all_mask; count];
    masks[0] = view_bit(target_a);
    masks[1] = view_bit(target_b);
    let mut copy_affinities = Vec::new();
    let mut next_copy_id = 0u32;
    for partner in 3..count as u32 {
        copy_affinities.push(copy(next_copy_id, 2, partner));
        next_copy_id += 1;
        if (11..15).contains(&partner) {
            copy_affinities.push(copy(next_copy_id, partner, 0));
            next_copy_id += 1;
        } else if partner >= 15 {
            copy_affinities.push(copy(next_copy_id, partner, 1));
            next_copy_id += 1;
        }
    }
    let domain_of: Vec<u32> = (0..count as u32).collect();
    let unmapped_tuple = ConsecutiveRegisterTuple {
        count: 2,
        registers: [999, 1000, 0, 0].map(VirtualRegisterId),
    };
    assert!(PreparedConsecutiveTuples::new(count, &domain_of, &[unmapped_tuple]).is_empty());

    let mut ranges = empty_ranges(1);
    ranges.copy_affinities = copy_affinities;
    let fixture = PlacementFixture::new(environment.clone(), class, masks, &ranges, None, None);

    let mut active = vec![true; count];
    active[..3].fill(false);
    let mut homes = vec![None; count];
    homes[0] = Some(target_a);
    homes[1] = Some(target_b);
    let mut assigned_partner_mask = vec![RegisterMask::EMPTY; count];
    assigned_partner_mask[11..15].fill(view_bit(target_a));
    assigned_partner_mask[15..].fill(view_bit(target_b));
    fixture.assert_both(2, &assigned_partner_mask, &active, &homes, Some(target_b));

    let empty_leg = FunctionAllocationLegality {
        machine: MachineId::new(1).unwrap(),
        virtual_registers: Vec::new(),
        spans: Box::new([]),
        candidate_sets: Vec::new(),
    };
    let empty_homes = compute_function(
        0,
        &empty_leg,
        &empty_ranges(1),
        None,
        environment.physical(),
        None,
    )
    .unwrap();
    assert!(empty_homes.assignments.is_empty());
}

#[test]
fn loop_depth_weighted_affinities_prefer_inner_loop_partner_over_outer_loop() {
    let environment = baseline_target_register_environment(NativeTarget::linux_x64())
        .expect("x86_64 baseline environment");
    let class = environment.physical().model().views[0].class;
    let gpr_views: Vec<RegisterViewId> = environment
        .physical()
        .model()
        .views
        .iter()
        .filter(|view| view.allocatable && view.class == class)
        .map(|view| view.id)
        .take(4)
        .collect();
    let (view_outer, view_inner) = (gpr_views[0], gpr_views[1]);
    let all_mask = views_mask(&gpr_views);

    let mut ranges = empty_ranges(1);
    ranges.copy_affinities = vec![
        copy(0, 0, 2),
        copy(1, 0, 2),
        CopyAffinity {
            instruction: SelectedInstructionId(2),
            block: SelectedBlockId(1),
            source: VirtualRegisterId(1),
            destination: VirtualRegisterId(2),
        },
    ];
    let fixture = PlacementFixture::new(
        environment.clone(),
        class,
        vec![view_bit(view_outer), view_bit(view_inner), all_mask],
        &ranges,
        None,
        Some(&[0u32, 2u32]),
    );
    fixture.assert_both(
        2,
        &[RegisterMask::EMPTY; 3],
        &[false; 3],
        &[Some(view_outer), Some(view_inner), None],
        Some(view_inner),
    );

    let mut colored = [Some(view_outer), Some(view_inner), Some(view_outer)];
    let preference = PreservationPreference::with_avoided_views(
        environment.physical(),
        RegisterMask::EMPTY,
        &[],
    );
    recolor::exchange::improve(
        &fixture.domains,
        &fixture.conflicts,
        &mut colored,
        &fixture.affinities,
        &preference,
    );
    assert_eq!(
        colored,
        [Some(view_outer), Some(view_inner), Some(view_inner)]
    );
}

fn build_synthetic_function(
    environment: &ValidatedTargetRegisterEnvironment,
    machine_id: u64,
    register_count: u32,
    max_candidates: usize,
    clique_width: u32,
) -> (FunctionAllocationLegality, FunctionLiveRanges) {
    use selected_instructions::{LiveRangeFragment, VirtualLiveRange};
    use std::sync::Arc;
    let model = environment.physical().model();
    let gpr_class = model.views[0].class;
    let views: Arc<[RegisterViewId]> = class_views(environment, gpr_class, max_candidates).into();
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
            interference.push(VirtualInterference {
                lower: VirtualRegisterId(id),
                higher: VirtualRegisterId(other),
            });
        }
        if id >= clique_width {
            copy_affinities.push(copy(id, id - clique_width, id));
        }
    }
    let mut ranges = empty_ranges(machine_id);
    ranges.virtual_fragments = frag_slab.into_boxed_slice();
    ranges.virtual_registers = range_regs;
    ranges.interference = interference.into();
    ranges.copy_affinities = copy_affinities;
    (
        FunctionAllocationLegality::from_register_spans(machine, legality_regs),
        ranges,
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
        let (mut legality, mut ranges) = build_synthetic_function(&environment, 1, 8, 8, 1);
        ranges.interference = interfering(&[(3, 4), (3, 5), (4, 5), (4, 6)]);
        ranges.copy_affinities = vec![copy(0, 0, 1), copy(1, 1, 2), copy(2, 2, 3)];
        if with_vectors {
            set_candidate_views(&mut legality, &mut ranges, physical, 7, &[view("q29")]);
        }
        for (name, blocked) in [("x5", false), ("x0", false), ("x0", true)] {
            let incoming = view(name);
            set_candidate_views(&mut legality, &mut ranges, physical, 0, &[incoming]);
            if blocked {
                set_candidate_views(&mut legality, &mut ranges, physical, 4, &[incoming]);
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
            let homes = place_function(
                PlacementInputs {
                    function: 0,
                    legality: &legality,
                    ranges: &ranges,
                    selected: Some(&function),
                    physical,
                    callee_saved: None,
                    avoid_mask: RegisterMask::EMPTY,
                    avoid_views: &[],
                },
                None,
                &mut scratch,
            )
            .unwrap()
            .assignments;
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
                    callee_saved: None,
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
    let (incoming, saved, r10) = (view("rcx"), view("rbx"), view("r10"));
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
            &[incoming, saved, r10],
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
                callee_saved: None,
                avoid_mask,
                avoid_views: &[],
            },
            None,
            scratch,
        )
        .unwrap()
        .assignments
    };
    let homes = place(&legality, &ranges, view_bit(incoming), &mut scratch);
    assert_eq!(homes[0].view, incoming);
    assert!((0..4).all(|domain| scratch.entry_view(domain).is_none()));

    set_candidate_views(&mut legality, &mut ranges, physical, 2, &[saved]);
    let homes = place(&legality, &ranges, RegisterMask::EMPTY, &mut scratch);
    assert_eq!(homes[2].view, saved);
    assert_eq!(scratch.entry_view(1), Some(incoming));
    assert_eq!(scratch.entry_view(3), None);

    set_candidate_views(
        &mut legality,
        &mut ranges,
        physical,
        2,
        &[incoming, saved, r10],
    );
    ranges.interference.push(VirtualInterference {
        lower: VirtualRegisterId(1),
        higher: VirtualRegisterId(2),
    });
    let homes = place(&legality, &ranges, RegisterMask::EMPTY, &mut scratch);
    assert_ne!(homes[1].view, homes[2].view);
    assert_eq!(homes[2].view, r10);
    assert_eq!(scratch.entry_view(3), None);
}

#[test]
fn placement_scratch_reuse_matches_fresh_across_heterogeneous_functions() {
    let environment = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    let cases = [
        build_synthetic_function(&environment, 1, 6, 8, 3),
        build_synthetic_function(&environment, 2, 48, 12, 6),
        build_synthetic_function(&environment, 3, 0, 8, 1),
        build_synthetic_function(&environment, 4, 8, 3, 5),
        build_synthetic_function(&environment, 5, 12, 8, 4),
        build_synthetic_function(&environment, 6, 160, 12, 5),
        build_synthetic_function(&environment, 7, 10, 8, 3),
    ];
    let mut scratch = PlacementScratch::default();
    for (index, (legality, ranges)) in cases.iter().enumerate() {
        let fresh = compute_function(index, legality, ranges, None, environment.physical(), None);
        let reused = place_function(
            PlacementInputs {
                function: index,
                legality,
                ranges,
                selected: None,
                physical: environment.physical(),
                callee_saved: None,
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

#[test]
fn active_abi_preservation_ranks_rdi_rsi_caller_saved_for_sysv_and_private_win64() {
    let win_env = baseline_target_register_environment(NativeTarget::windows_x64()).unwrap();
    let physical = win_env.physical();
    let view = |name| physical.model().view_named(name).unwrap().id;
    let rbx = view("rbx");
    let rdi = view("rdi");
    let rsi = view("rsi");
    let r10 = view("r10");

    let private_saved =
        super::super::preservation_preference::active_callee_saved_for_private(&win_env, true);
    let public_saved =
        super::super::preservation_preference::active_callee_saved_for_private(&win_env, false);

    for candidate_saved in [rdi, rsi] {
        let (mut legality, mut ranges) = build_synthetic_function(&win_env, 1, 2, 2, 1);
        ranges.copy_affinities.clear();
        set_candidate_views(&mut legality, &mut ranges, physical, 0, &[rbx]);
        set_candidate_views(
            &mut legality,
            &mut ranges,
            physical,
            1,
            &[rbx, candidate_saved],
        );
        let mut scratch = PlacementScratch::default();
        let private_homes = place_function(
            PlacementInputs {
                function: 0,
                legality: &legality,
                ranges: &ranges,
                selected: None,
                physical,
                callee_saved: private_saved,
                avoid_mask: RegisterMask::EMPTY,
                avoid_views: &[],
            },
            None,
            &mut scratch,
        )
        .unwrap();
        assert_eq!(private_homes.assignments[1].view, candidate_saved);

        let public_homes = place_function(
            PlacementInputs {
                function: 0,
                legality: &legality,
                ranges: &ranges,
                selected: None,
                physical,
                callee_saved: public_saved,
                avoid_mask: RegisterMask::EMPTY,
                avoid_views: &[],
            },
            None,
            &mut scratch,
        )
        .unwrap();
        assert_eq!(public_homes.assignments[1].view, rbx);
    }

    let (mut legality, mut ranges) = build_synthetic_function(&win_env, 1, 1, 2, 1);
    set_candidate_views(&mut legality, &mut ranges, physical, 0, &[rdi, r10]);
    let mut scratch = PlacementScratch::default();
    let public_homes = place_function(
        PlacementInputs {
            function: 0,
            legality: &legality,
            ranges: &ranges,
            selected: None,
            physical,
            callee_saved: public_saved,
            avoid_mask: RegisterMask::EMPTY,
            avoid_views: &[],
        },
        None,
        &mut scratch,
    )
    .unwrap();
    assert_eq!(public_homes.assignments[0].view, r10);
}

fn run_base_copy_allocation_case(redefine_base_while_copy_live: bool) -> (bool, bool) {
    use register_homes::AllocatorAvailabilityPolicy;
    use selected_instruction_analyses::{
        analyze_allocation_legality, analyze_live_ranges, analyze_liveness,
        materialize_allocator_availability,
    };
    use selected_instructions::{
        SelectedInstructionKind, SelectedInstructionPlan, VirtualRegister, VirtualRegisterOrigin,
    };
    use semantic_vocabulary::{
        IntegerSign, IntegerType, PlaceId, ScalarType, ValueId, WorkScheduleIdentity,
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
    let load64_key = keys.load64.unwrap();

    let with_key = |mut inst: selected_instructions::SelectedInstruction, key| {
        inst.constraint = key;
        inst
    };
    let mut instructions = vec![
        with_key(
            synthetic_inst(0, SelectedInstructionKind::CopyI64, gpr_class, &[0], 2),
            keys.copy_i64,
        ),
        with_key(
            synthetic_inst(
                1,
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                gpr_class,
                &[2],
                3,
            ),
            load64_key,
        ),
    ];
    if redefine_base_while_copy_live {
        instructions.push(with_key(
            synthetic_inst(
                2,
                SelectedInstructionKind::WrappingAddI64,
                gpr_class,
                &[0, 1],
                0,
            ),
            keys.add_i64,
        ));
    }
    instructions.extend([
        with_key(
            synthetic_inst(
                3,
                SelectedInstructionKind::Load64 { byte_offset: 8 },
                gpr_class,
                &[2],
                4,
            ),
            load64_key,
        ),
        with_key(
            synthetic_inst(
                4,
                SelectedInstructionKind::Load64 { byte_offset: 16 },
                gpr_class,
                &[2],
                5,
            ),
            load64_key,
        ),
        with_key(
            synthetic_inst(
                5,
                SelectedInstructionKind::Load64 { byte_offset: 24 },
                gpr_class,
                &[0],
                6,
            ),
            load64_key,
        ),
        with_key(
            synthetic_inst(
                6,
                SelectedInstructionKind::WrappingAddI64,
                gpr_class,
                &[3, 4],
                7,
            ),
            keys.add_i64,
        ),
        with_key(
            synthetic_inst(
                7,
                SelectedInstructionKind::WrappingAddI64,
                gpr_class,
                &[5, 6],
                8,
            ),
            keys.add_i64,
        ),
    ]);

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
    let make_param_vreg = |id: u32, parameter_index: usize, place_id: u64, view| VirtualRegister {
        id: VirtualRegisterId(id),
        scalar_type: u64_type,
        class: gpr_class,
        origin: VirtualRegisterOrigin::StructuralParameter {
            place: PlaceId::new(place_id).unwrap(),
            parameter_index,
        },
        definition_site: None,
        entry_fixed_view: Some(view),
    };

    let mut function = synthetic_selected_function(instructions);
    if let selected_instructions::SelectedTerminator::Return { instruction, .. } =
        &mut function.blocks[0].terminator
    {
        instruction.id = SelectedInstructionId(8);
        instruction.constraint = keys.return_unit;
    }
    Arc::make_mut(&mut function.contracts).virtual_registers = vec![
        make_param_vreg(0, 0, 1, rdi),
        make_param_vreg(1, 1, 2, rsi),
        make_result_vreg(2, 0, 1),
        make_result_vreg(3, 1, 2),
        make_result_vreg(4, 3, 3),
        make_result_vreg(5, 4, 4),
        make_result_vreg(6, 5, 5),
        make_result_vreg(7, 6, 6),
        make_result_vreg(8, 7, 7),
    ];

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
    let allocation_keys = environment.allocation_constraint_keys();
    let availability = materialize_allocator_availability(
        environment.identity(),
        environment.target(),
        environment.physical(),
        environment.constraints(),
        environment.reservations(),
        &allocation_keys,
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
        &allocation_keys,
    )
    .unwrap();

    let fn_ranges = &ranges.plan().functions[0];
    let homes = compute_function(
        0,
        &legality.plan().functions[0],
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
    (interferes, home_of(0) == home_of(2))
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

    let environment = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    let gpr_class = environment
        .constraint(environment.selected_keys().copy_i64)
        .unwrap()
        .operands[0]
        .class;
    let gpr_views = class_views(&environment, gpr_class, 4);
    let source_view = gpr_views[0];
    let all_mask = views_mask(&gpr_views);
    let ranges = empty_ranges(1);
    let viable_masks = [all_mask, all_mask];
    let active = [false, true];
    let homes = [Some(source_view), None];

    for (shift, expected_mask) in [
        (1u8, all_mask),
        (2, all_mask),
        (3, all_mask),
        (4, view_bit(source_view)),
        (63, view_bit(source_view)),
    ] {
        let selected = synthetic_selected_function(vec![synthetic_inst(
            0,
            SelectedInstructionKind::ShiftLeftI64Immediate { shift },
            gpr_class,
            &[0],
            1,
        )]);
        let fixture = PlacementFixture::new(
            environment.clone(),
            gpr_class,
            vec![all_mask, all_mask],
            &ranges,
            Some(&selected),
            None,
        );
        assert_eq!(
            fixture
                .two_address
                .narrow_mask(1, all_mask, &viable_masks, &active, &homes, &[]),
            expected_mask,
            "shift={shift} two-address narrowing mismatch"
        );
    }
}

#[test]
fn tree_scan_handles_fixed_tied_edge_usedef_and_early_clobber_and_defers_pressure() {
    use crate::allocation::invariants::verify_function_register_homes;
    use register_model::RegisterOperandAccess;
    use selected_instructions::{
        BlockPointDomain, DistinctUseDefTie, EarlyClobberConstraint, EarlyClobberUse,
        EdgeRegisterTransfer, LiveRangeSlice, LivenessPosition, SelectedInstructionKind,
        VirtualFixedConstraint, VirtualFixedConstraintSite, VirtualOccurrence, VirtualRegister,
        VirtualRegisterOrigin,
    };
    use semantic_vocabulary::{ScalarType, ValueId};

    let environment = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
    let physical = environment.physical();
    let (mut legality, mut ranges) = build_synthetic_function(&environment, 1, 2, 2, 2);
    let class = legality.virtual_registers[0].class;
    let views = [
        physical.model().view_named("x0").unwrap().id,
        physical.model().view_named("x1").unwrap().id,
    ];
    for register in 0..2 {
        set_candidate_views(&mut legality, &mut ranges, physical, register, &views);
    }
    let mut function = synthetic_selected_function(
        (0..2)
            .map(|id| synthetic_inst(id, SelectedInstructionKind::ReturnUnit, class, &[], id))
            .collect(),
    );
    std::sync::Arc::make_mut(&mut function.contracts).virtual_registers = (0..2)
        .map(|id| VirtualRegister {
            id: VirtualRegisterId(id),
            scalar_type: ScalarType::boolean_storage_type(64).unwrap(),
            class,
            origin: if id == 0 {
                VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 0,
                }
            } else {
                VirtualRegisterOrigin::BlockParameter {
                    block: SelectedBlockId(0),
                    source_value: ValueId::new(2).unwrap(),
                    parameter_index: 0,
                }
            },
            definition_site: None,
            entry_fixed_view: (id == 0).then_some(views[0]),
        })
        .collect();
    ranges.block_domains = vec![BlockPointDomain {
        block: SelectedBlockId(0),
        source_block: semantic_vocabulary::BlockId::new(1).unwrap(),
        start: LiveRangePoint(0),
        end: LiveRangePoint(6),
    }]
    .into();
    ranges.virtual_occurrences = (0..2)
        .map(|id| VirtualOccurrence {
            position: LivenessPosition(id),
            point: LiveRangePoint(id * 2 + 1),
            instruction: SelectedInstructionId(id),
            operand: 0,
            access: RegisterOperandAccess::Def,
        })
        .collect();
    for (index, register) in ranges.virtual_registers.iter_mut().enumerate() {
        register.occurrences = LiveRangeSlice::from_parts(index, 1);
    }
    let mut scratch = PlacementScratch::default();
    let mut run = |func: &SelectedFunction,
                   legality: &FunctionAllocationLegality,
                   ranges: &FunctionLiveRanges,
                   tree: bool| {
        let result = place_function(
            PlacementInputs {
                function: 0,
                legality,
                ranges,
                selected: Some(func),
                physical,
                callee_saved: None,
                avoid_mask: RegisterMask::EMPTY,
                avoid_views: &[],
            },
            None,
            &mut scratch,
        )
        .unwrap();
        assert_eq!(scratch.used_tree, tree);
        verify_function_register_homes(func, ranges, &result, &environment).unwrap();
        result.assignments
    };

    // 1. Entry parameter + block parameter without extra constraints -> handled by TreeScan.
    let homes = run(&function, &legality, &ranges, true);
    assert_ne!(homes[0].view, homes[1].view);

    // 2. Non-uniform singleton fixed view (`fixed_view` / `entry_fixed_view`): v1 fixed to x0,
    //    v0 gets x1 in TreeScan directly via precolored root propagation.
    let mut narrow = legality.clone();
    set_candidate_views(&mut narrow, &mut ranges, physical, 1, &views[..1]);
    let mut fixed = ranges.clone();
    fixed.virtual_fixed_constraints = Box::new([VirtualFixedConstraint {
        site: VirtualFixedConstraintSite::Entry,
        view: views[0],
    }]);
    fixed.virtual_registers[1].fixed_constraints = LiveRangeSlice::from_parts(0, 1);
    let homes = run(&function, &narrow, &fixed, true);
    assert_eq!(homes[1].view, views[0]);
    assert_eq!(homes[0].view, views[1]);

    // 3. UseDef occurrence -> handled cleanly by widened TreeScan.
    let mut usedef_ranges = ranges.clone();
    usedef_ranges.virtual_occurrences[0].access = RegisterOperandAccess::UseDef;
    let homes = run(&function, &legality, &usedef_ranges, true);
    assert_ne!(homes[0].view, homes[1].view);

    // 4. `tied_pairs` -> collapsed into one AllocationDomain and colored cleanly by TreeScan.
    let mut tied = ranges.clone();
    tied.interference = interfering(&[]);
    tied.tied_pairs.push(DistinctUseDefTie {
        block: SelectedBlockId(0),
        position: LivenessPosition(1),
        instruction: SelectedInstructionId(1),
        use_operand: 0,
        use_virtual_register: VirtualRegisterId(0),
        use_point: LiveRangePoint(2),
        def_operand: 1,
        def_virtual_register: VirtualRegisterId(1),
        def_point: LiveRangePoint(3),
        class,
    });
    let homes = run(&function, &legality, &tied, true);
    assert_eq!(homes[0].view, homes[1].view);

    // 5. `BlockParameter` + `edge_transfers` -> collapsed and colored cleanly by TreeScan.
    let mut edge = ranges.clone();
    edge.interference = interfering(&[]);
    edge.edge_transfers.push(EdgeRegisterTransfer {
        source: SelectedBlockId(0),
        target: SelectedBlockId(0),
        psi_edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
        argument: VirtualRegisterId(0),
        parameter: VirtualRegisterId(1),
        class,
    });
    let homes = run(&function, &legality, &edge, true);
    assert_eq!(homes[0].view, homes[1].view);

    // 6. Early definitions conflict with dying inputs even without ordinary interference.
    let mut early_instruction = synthetic_inst(1, SelectedInstructionKind::CopyI64, class, &[0], 1);
    early_instruction.operands[1].early_clobber = true;
    let mut early_function = synthetic_selected_function(vec![
        function.blocks[0].instructions[0].clone(),
        early_instruction,
    ]);
    early_function.contracts = function.contracts.clone();
    let mut directional = ranges.clone();
    directional.interference = interfering(&[]);
    directional.early_clobbers.push(EarlyClobberConstraint {
        block: SelectedBlockId(0),
        position: LivenessPosition(1),
        instruction: SelectedInstructionId(1),
        early_point: LiveRangePoint(2),
        def_operand: 1,
        def_virtual_register: VirtualRegisterId(1),
        def_class: class,
        def_point: LiveRangePoint(3),
        uses: vec![EarlyClobberUse {
            operand: 0,
            virtual_register: VirtualRegisterId(0),
            class,
        }],
    });
    let mut homes = run(&early_function, &legality, &directional, true);
    assert_ne!(homes[0].view, homes[1].view);

    homes[1].view = homes[0].view;
    let invalid = FunctionRegisterHomes {
        machine: early_function.machine,
        assignments: homes,
    };
    assert!(matches!(verify_function_register_homes(&early_function, &directional, &invalid, &environment),
        Err(crate::allocation::invariants::PostAllocationInvariantError::OverlappingPhysicalRegister { .. })));

    // 7. Register-pressure overflow (3-clique with only 2 candidate views) ->
    //    TreeScan rejects cleanly and defers to MRV, which reports recoverable pressure.
    let (mut pressure_legality, mut pressure_ranges) =
        build_synthetic_function(&environment, 1, 3, 2, 2);
    for register in 0..3 {
        set_candidate_views(
            &mut pressure_legality,
            &mut pressure_ranges,
            physical,
            register,
            &views,
        );
    }
    pressure_ranges.interference = interfering(&[(0, 2), (1, 2)]);
    pressure_ranges.early_clobbers = directional.early_clobbers;
    let mut pressure_errors = Vec::new();
    let overflow = place_function(
        PlacementInputs {
            function: 0,
            legality: &pressure_legality,
            ranges: &pressure_ranges,
            selected: Some(&function),
            physical,
            callee_saved: None,
            avoid_mask: RegisterMask::EMPTY,
            avoid_views: &[],
        },
        Some(&mut pressure_errors),
        &mut scratch,
    );
    assert!(!scratch.used_tree);
    assert!(overflow.is_err());
    assert!(!pressure_errors.is_empty());

    // 8. TreeScan scratch resets cleanly and succeeds on the next valid function.
    let reset_homes = place_function(
        PlacementInputs {
            function: 0,
            legality: &legality,
            ranges: &ranges,
            selected: Some(&function),
            physical,
            callee_saved: None,
            avoid_mask: RegisterMask::EMPTY,
            avoid_views: &[],
        },
        None,
        &mut scratch,
    )
    .expect("TreeScan must succeed again after pressure deferral");
    assert!(scratch.used_tree);
    assert_eq!(reset_homes.assignments.len(), 2);
}
