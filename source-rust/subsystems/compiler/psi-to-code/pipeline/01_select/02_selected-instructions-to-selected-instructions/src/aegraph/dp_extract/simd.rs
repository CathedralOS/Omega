// Score native SIMD schedules and measure placed scalar pressure with
// the same backward dependency and liveness walk.

#[cfg(test)]
use super::super::{RegFileClass, pure::PureOp};
use super::{
    AeGraph, DpExtraction, EClassId, ENode, OpCost, PortPressure, ScheduleEntry, TargetCostModel,
};
use selected_instructions::{SelectedInstruction, SelectedInstructionKind, VirtualRegisterId};

#[derive(Default)]
struct Schedule {
    critical_path: u32, // Longest dependency chain in cycles from any input to a live output.
    port_pressure: PortPressure, // Per-port Q12 execution pressure and total uops (each producer counted once).
    live: usize,                 // Currently live values during the backward walk.
    peak: usize,                 // High-water mark of `live`, fed into the vector spill estimate.
    gpr_inputs: u16,             // Broadcast sources are live-ins, outside the vector bank.
}

impl Schedule {
    // Zero means dead. A live value stores one plus the remaining latency,
    // so a required output with no local consumers is already live at exit.
    fn require(&mut self, tail: &mut u32, latency: u32) {
        if *tail == 0 {
            self.live += 1;
            self.peak = self.peak.max(self.live);
        }
        *tail = (*tail).max(latency.saturating_add(1));
    }

    fn require_source(&mut self, tail: &mut u32, latency: u32, gpr_input: bool) {
        if gpr_input {
            // All scalar inputs of a SIMD region are live simultaneously at entry.
            if *tail == 0 {
                self.gpr_inputs = self.gpr_inputs.saturating_add(1);
                *tail = 1;
            }
        } else {
            self.require(tail, latency);
        }
    }

    fn producer(&mut self, tail: &mut u32, operation: ScheduleEntry) -> u32 {
        let remaining = std::mem::take(tail);
        self.live -= usize::from(remaining != 0);
        let latency = remaining
            .saturating_sub(1)
            .saturating_add(u32::from(operation.latency_cycles));
        self.critical_path = self.critical_path.max(latency);
        self.port_pressure.add_entry(operation);
        latency
    }

    fn score(&self, model: &TargetCostModel) -> u32 {
        model.register_budget().bottleneck_quarter_cycles(
            self.critical_path.saturating_mul(4),
            model
                .table
                .simd
                .port_issue_quarter_cycles(&self.port_pressure),
            self.gpr_inputs,
            u16::try_from(self.peak).unwrap_or(u16::MAX),
        )
    }

    fn scalar_score(&self, model: &TargetCostModel) -> u32 {
        model.register_budget().bottleneck_quarter_cycles(
            self.critical_path.saturating_mul(4),
            model
                .table
                .simd
                .port_issue_quarter_cycles(&self.port_pressure),
            u16::try_from(self.peak).unwrap_or(u16::MAX),
            0,
        )
    }
}

const INLINE_TAIL_CAPACITY: usize = 64;

pub(super) fn vector_roots(
    graph: &AeGraph,
    plan: &DpExtraction,
    model: &TargetCostModel,
    roots: &[EClassId],
) -> bool {
    model.prices_simd()
        && !roots.is_empty()
        && roots.iter().all(|&root| {
            plan.class_cost(graph, root)
                .is_some_and(|cost| cost.vec_regs_needed != 0)
        })
}

pub(super) fn hot_scalar_roots(
    graph: &AeGraph,
    plan: &DpExtraction,
    model: &TargetCostModel,
    roots: &[EClassId],
) -> bool {
    model.prices_hot_scalar()
        && !roots.is_empty()
        && roots.iter().all(|&root| {
            plan.class_cost(graph, root)
                .is_some_and(|cost| cost.vec_regs_needed == 0)
        })
}

pub(super) fn graph_score(
    graph: &AeGraph,
    plan: &DpExtraction,
    model: &TargetCostModel,
    schedule: &[EClassId],
    roots: &[EClassId],
) -> u32 {
    let is_vector = vector_roots(graph, plan, model, roots);
    let is_hot_scalar = !is_vector && hot_scalar_roots(graph, plan, model, roots);
    if !is_vector && !is_hot_scalar {
        return 0;
    }
    let class_count = graph.class_count();
    let mut inline_tails = [0u32; INLINE_TAIL_CAPACITY];
    let mut spill_tails = Vec::new();
    let tails: &mut [u32] = if class_count <= INLINE_TAIL_CAPACITY {
        &mut inline_tails[..class_count]
    } else {
        spill_tails.resize(class_count, 0);
        &mut spill_tails
    };
    let mut work = Schedule::default();
    for &root in roots {
        work.require(&mut tails[graph.find_const(root).0 as usize], 0);
    }
    for &class in schedule.iter().rev() {
        let cost = plan.class_cost(graph, class).expect("scheduled producer");
        let node = graph.node(cost.best_node);
        if matches!(
            node,
            ENode::External(_) | ENode::ExternalVec(_) | ENode::ExternalBank(..)
        ) {
            continue;
        }
        let latency = work.producer(
            &mut tails[class.0 as usize],
            model.node_schedule_entry(node),
        );
        let (children, count) = node.children();

        for &child in &children[..count] {
            let from_gpr = is_vector
                && matches!(
                    graph.node(
                        plan.class_cost(graph, child)
                            .expect("scheduled input")
                            .best_node
                    ),
                    ENode::External(_)
                );
            work.require_source(
                &mut tails[graph.find_const(child).0 as usize],
                latency,
                from_gpr,
            );
        }
    }
    if is_vector {
        work.score(model)
    } else {
        work.scalar_score(model)
    }
}

/// Graph construction and emission record each arithmetic cost in order.
/// Placement may insert copies anywhere, so charge them at their actual
/// positions and count their scratch registers through the last use.
/// Reject any increase in estimated YMM spills before comparing cycle costs.
pub(in super::super) fn placed_score(
    model: &TargetCostModel,
    instructions: &[SelectedInstruction],
    arithmetic: &[OpCost],
    outputs: &[(VirtualRegisterId, usize)],
    tails: &mut [u32],
) -> Option<((u16, u32), usize)> {
    if instructions.len() < arithmetic.len() {
        return None;
    }
    let mut costs = arithmetic.iter().rev();
    let work = placed_schedule(instructions, outputs, tails, |instruction| {
        let base = model.table.simd.instruction_entry(instruction.kind);
        let cost = if matches!(
            instruction.kind,
            SelectedInstructionKind::PackedCopy128Reg
                | SelectedInstructionKind::PackedCopy256Reg
                | SelectedInstructionKind::PackedCopy512Reg
        ) {
            model.table.simd.copy
        } else {
            costs.next().copied()?
        };
        Some(ScheduleEntry::fused(
            cost.latency as u16,
            cost.cycles_per_issue_quarter_cycles,
            base.uops,
            base.execution_port_mask,
            base.secondary_port_mask,
        ))
    })?;
    costs.next().is_none().then(|| {
        let excess = if model.wide_region {
            u16::try_from(work.peak)
                .unwrap_or(u16::MAX)
                .saturating_sub(model.target_vec_reg_budget)
        } else {
            0
        };
        ((excess, work.score(model)), work.peak)
    })
}

pub(in super::super) fn placed_gpr_pressure(
    model: &TargetCostModel,
    instructions: &[SelectedInstruction],
    outputs: &[(VirtualRegisterId, usize)],
    tails: &mut [u32],
) -> Option<u16> {
    // Only liveness matters here. A zero latency still marks a required input.
    let work = placed_schedule(instructions, outputs, tails, |_| Some(ScheduleEntry::ZERO))?;
    Some(model.scalar_pressure(u16::try_from(work.peak).unwrap_or(u16::MAX)))
}

/// Score a placed hot scalar pure region using `SimdProfile` critical-path
/// latency, execution-port pressure, and peak GPR spill excess.
pub(in super::super) fn placed_scalar_score(
    model: &TargetCostModel,
    instructions: &[SelectedInstruction],
    outputs: &[(VirtualRegisterId, usize)],
    tails: &mut [u32],
) -> Option<((u16, u32), usize)> {
    let work = placed_schedule(instructions, outputs, tails, |instruction| {
        let base = model.table.simd.instruction_entry(instruction.kind);
        if let SelectedInstructionKind::MaterializeI64 { value } = instruction.kind {
            let raw = match value.into_integer_value() {
                semantic_vocabulary::IntegerValue::Unsigned(number) => number as u64,
                semantic_vocabulary::IntegerValue::Signed(number) => number as i64 as u64,
            };
            let latency = model.const_materialize_cost(raw);
            return Some(ScheduleEntry::new(
                latency as u16,
                (latency as u16).saturating_mul(2),
                base.uops,
                base.execution_port_mask,
            ));
        }
        Some(base)
    })?;
    let excess_gprs = model.scalar_pressure(u16::try_from(work.peak).unwrap_or(u16::MAX));
    Some(((excess_gprs, work.scalar_score(model)), work.peak))
}

fn placed_schedule(
    instructions: &[SelectedInstruction],
    outputs: &[(VirtualRegisterId, usize)],
    tails: &mut [u32],
    mut operation_cost: impl FnMut(&SelectedInstruction) -> Option<ScheduleEntry>,
) -> Option<Schedule> {
    let mut work = Schedule::default();
    for &(output, _) in outputs {
        work.require(&mut tails[output.0 as usize], 0);
    }
    let complete = instructions.iter().rev().try_for_each(|instruction| {
        let operation = operation_cost(instruction)?;
        let (destination, sources) = instruction.operands.split_last()?;
        let latency = work.producer(
            &mut tails[destination.virtual_register.0 as usize],
            operation,
        );
        let from_gpr = matches!(
            instruction.kind,
            SelectedInstructionKind::PackedBroadcastGpr256 { .. }
                | SelectedInstructionKind::PackedBroadcastGpr512 { .. }
        );
        for source in sources {
            work.require_source(
                &mut tails[source.virtual_register.0 as usize],
                latency,
                from_gpr,
            );
        }
        Some(())
    });
    // Keep this buffer reusable after a refused proposal as well. A
    // destination can also be read, so clearing just live-ins is insufficient.
    for instruction in instructions {
        for operand in &instruction.operands {
            tails[operand.virtual_register.0 as usize] = 0;
        }
    }
    for &(output, _) in outputs {
        tails[output.0 as usize] = 0;
    }
    complete.map(|()| work)
}

#[cfg(test)]
mod tests {
    use super::*;
    use target::Architecture;

    fn fixed_width_bytes(node: ENode) -> Option<u32> {
        Some(
            if matches!(node, ENode::ExternalVec(_) | ENode::ExternalBank(..)) {
                0
            } else {
                4
            },
        )
    }

    #[test]
    fn unpriced_avx2_alternative_uses_the_simd_bottleneck() {
        let mut graph = AeGraph::with_capacity(4);
        let input = graph.add(ENode::ExternalBank(
            VirtualRegisterId(0),
            RegFileClass::Vec256,
        ));
        let xor = graph
            .pure_node(
                SelectedInstructionKind::PackedXorU8x32Reg,
                RegFileClass::Vec256,
                &[input, input],
            )
            .unwrap();
        let result = graph.add(xor);
        let zero = ENode::PureOp(PureOp::ZERO256, [EClassId(0); 3]);
        assert!(graph.add_equivalent(result, zero));
        let model = TargetCostModel::for_architecture(Architecture::X86_64).for_wide_region();
        let mut route = Err("unreported");
        let plan = DpExtraction::solve_recorded(
            &graph,
            &model,
            &[result],
            |_| true,
            |node| (node != zero).then_some(0),
            Some(&mut route),
        )
        .unwrap();
        assert_eq!(route, Err("simd_bottleneck"));
        assert_eq!(
            graph.node(plan.class_cost(&graph, result).unwrap().best_node),
            zero
        );
    }

    #[test]
    fn broadcast_sources_use_the_gpr_bank_and_live_vectors_share_one_budget() {
        let mut graph = AeGraph::with_capacity(6);
        let scalar = graph.add(ENode::External(VirtualRegisterId(0)));
        let narrow = graph.add(ENode::ExternalVec(VirtualRegisterId(1)));
        let form = graph
            .pure_node(
                SelectedInstructionKind::PackedBroadcastGpr256 { lane_bytes: 4 },
                RegFileClass::Vec256,
                &[scalar],
            )
            .unwrap();
        let broadcast = graph.add(form);
        let roots = [narrow, broadcast];
        let mut model = TargetCostModel::for_architecture(Architecture::X86_64).for_wide_region();
        let plan = DpExtraction::solve_roots(&graph, &model, &roots);
        let schedule = plan.schedule_roots(&graph, &roots);
        let cycles = model
            .table
            .simd
            .instruction_entry(SelectedInstructionKind::PackedBroadcastGpr256 { lane_bytes: 4 })
            .op_cost()
            .latency;
        model.target_vec_reg_budget = 2;
        model.target_reg_budget = 1;
        assert_eq!(
            graph_score(&graph, &plan, &model, &schedule, &roots),
            cycles * 4
        );
        model.target_reg_budget = 0;
        assert_eq!(
            graph_score(&graph, &plan, &model, &schedule, &roots),
            (cycles + model.spill_penalty_per_reg) * 4
        );
        model.target_reg_budget = 1;
        model.target_vec_reg_budget = 1;
        assert_eq!(
            graph_score(&graph, &plan, &model, &schedule, &roots),
            (cycles + model.vec_spill_penalty_per_reg) * 4
        );
    }

    #[test]
    fn pre_fused_integer_rows_can_split_only_when_both_rows_are_legal() {
        use crate::aegraph::{EmitRows, RegionContext, RegionScratch};
        use register_environment::baseline_target_register_environment;
        use selected_instructions::{SelectedInstructionId, SelectedInstructionProvenance};
        use target::NativeTarget;

        let target = NativeTarget::macos_arm64();
        let environment = baseline_target_register_environment(target).unwrap();
        let keys = environment.selected_keys();
        let mut rows = EmitRows::resolve(&environment, &keys, target.architecture).unwrap();
        let gpr = environment
            .constraint(keys.materialize_i64)
            .unwrap()
            .operands[0]
            .class;
        let model = TargetCostModel::for_architecture(target.architecture);
        let region = [
            ENode::VecMulI32x4(EClassId(0), EClassId(1)),
            ENode::VecMulAddI32x4 {
                lhs: EClassId(2),
                rhs: EClassId(3),
                addend: EClassId(4),
            },
        ]
        .into_iter()
        .enumerate()
        .map(|(index, node)| {
            rows.build_instruction(
                node,
                VirtualRegisterId(4 + index as u32),
                SelectedInstructionId(index as u32),
                SelectedInstructionProvenance::default(),
                |child| Some(VirtualRegisterId(child.0)),
            )
            .unwrap()
        })
        .collect::<Vec<_>>();
        let mut scratch = RegionScratch::new(6);
        let mut tails = [0; 6];
        let outputs = [(VirtualRegisterId(5), 1)];
        // Refuse a partial price after recording the last instruction's
        // inputs. No stale liveness may leak into the next comparison.
        assert_eq!(
            placed_score(
                &model,
                &region,
                &[OpCost::M4_VECTOR_MLA],
                &outputs,
                &mut tails
            ),
            None
        );
        assert_eq!(tails, [0; 6]);
        let copy = rows
            .build_vec_copy(
                VirtualRegisterId(5),
                VirtualRegisterId(5),
                SelectedInstructionId(2),
                SelectedInstructionProvenance::default(),
            )
            .unwrap();
        assert_eq!(
            placed_score(&model, &[copy], &[], &outputs, &mut tails),
            Some(((0, 4), 1))
        );
        assert_eq!(tails, [0; 6]);
        let add = rows.vec.add_u32x4;
        for available in [true, false, true] {
            rows.vec.add_u32x4 = if available { add } else { None };
            let mut next_instruction = 2;
            let mut next_register = 6;
            let candidate = scratch.optimize_pure_region(
                &region,
                RegionContext {
                    known_flags: None,
                    virtual_register_capacity: 6,
                    total_uses: &[1; 6],
                    known_consts: &[None; 6],
                    entry_ranges: &[None; 6],
                    entry_range_lanes: None,
                    is_vec128: &[true; 6],
                    banks: &[Some(crate::aegraph::RegFileClass::Vec128); 6],
                    features: selected_instruction_analyses::AvailableFeatures::Aarch64(
                        target::Aarch64FeatureSet::BASELINE_AARCH64,
                    ),
                    emit_rows: &rows,
                    model: &model,
                    gpr64_class: gpr,
                },
                (&mut next_instruction, &mut next_register),
                &mut Vec::new(),
                #[cfg(feature = "dag-bytes")]
                None,
            );
            // Pre-fused integer MLA rows stay fused instead of splitting into
            // separate multiply and add instructions that double vector pipe
            // pressure across accumulation chains.
            assert!(candidate.is_none());
            assert_eq!((next_instruction, next_register), (2, 6));
        }
    }

    #[test]
    fn x86_scores_parallel_products_without_introducing_an_integer_mla() {
        use crate::aegraph::{EmitRows, byte_cost};
        use register_environment::baseline_target_register_environment;
        use target::NativeTarget;

        let mut graph = AeGraph::with_capacity(8);
        let [left, right, scale, bias] =
            [0, 1, 2, 3].map(|index| graph.add(ENode::ExternalVec(VirtualRegisterId(index))));
        let first = graph.add(ENode::VecMulI32x4(left, right));
        let second = graph.add(ENode::VecMulI32x4(scale, bias));
        let sum = ENode::VecAddU32x4(first, second);
        let root = graph.add(sum);
        let fused = ENode::VecMulAddI32x4 {
            lhs: left,
            rhs: right,
            addend: second,
        };
        assert!(graph.add_equivalent(root, fused));
        for target in [
            NativeTarget::linux_x64(),
            NativeTarget::macos_x64(),
            NativeTarget::windows_x64(),
        ] {
            let mut model = TargetCostModel::for_target(target);
            let environment = baseline_target_register_environment(target).unwrap();
            let rows = EmitRows::resolve(
                &environment,
                &environment.selected_keys(),
                target.architecture,
            )
            .unwrap();
            let caps = rows.rewrite_caps(&[], None);
            assert!(!caps.has_vec_mul_add_i16x8 && !caps.has_vec_mul_add_i32x4);
            assert!(!rows.can_emit_node(fused, &[]));
            let plan = DpExtraction::solve_legal_roots(
                &graph,
                &model,
                &[root],
                |node| rows.can_emit_node(node, &[]),
                |node| byte_cost::node_bytes(&graph, &rows, node),
            )
            .unwrap();
            let cost = plan.class_cost(&graph, root).unwrap();
            assert_eq!(graph.node(cost.best_node), sum);
            assert_eq!(cost.cycle_cost, 4);
            assert_eq!(cost.throughput_quarter_cycles, 5);
            let schedule = plan.schedule_roots(&graph, &[root]);
            assert_eq!(graph_score(&graph, &plan, &model, &schedule, &[root]), 16);
            // Four inputs are simultaneously live at entry.
            model.target_vec_reg_budget = 3;
            assert_eq!(graph_score(&graph, &plan, &model, &schedule, &[root]), 40);
        }
    }

    #[test]
    fn x86_shared_product_must_pay_for_every_live_output_copy() {
        use crate::aegraph::{EmitRows, RegionContext, RegionScratch};
        use register_environment::baseline_target_register_environment;
        use selected_instructions::{SelectedInstructionId, SelectedInstructionProvenance};
        use target::NativeTarget;

        let target = NativeTarget::linux_x64();
        let environment = baseline_target_register_environment(target).unwrap();
        let keys = environment.selected_keys();
        let rows = EmitRows::resolve(&environment, &keys, target.architecture).unwrap();
        let gpr = environment
            .constraint(keys.materialize_i64)
            .unwrap()
            .operands[0]
            .class;
        // Skylake takes ten cycles for a product and one for a copy.
        // Independent products take max(10, count) cycles. Sharing costs
        // eleven cycles, so only the twelve-output case wins on throughput.
        // Zen 4 eliminates the copy latency and needs half a cycle per
        // product, so sharing two products already wins on encoded size.
        use selected_instruction_analyses::simd_cost::SimdProfile;
        for (profile, count, share) in [
            (SimdProfile::X86_64_SKYLAKE, 2u32, false),
            (SimdProfile::X86_64_SKYLAKE, 12, true),
            (SimdProfile::X86_64_ZEN4, 2, true),
            (SimdProfile::X86_64_ZEN4, 5, true),
        ] {
            let mut model = TargetCostModel::for_target(target);
            model.table.simd = profile;
            model.vec_spill_penalty_per_reg = profile.registers.vector_spill_cycles;
            let region = (0..count)
                .map(|index| {
                    rows.build_instruction(
                        ENode::VecMulI32x4(EClassId(0), EClassId(1)),
                        VirtualRegisterId(2 + index),
                        SelectedInstructionId(index),
                        SelectedInstructionProvenance::default(),
                        |child| Some(VirtualRegisterId(child.0)),
                    )
                    .unwrap()
                })
                .collect::<Vec<_>>();
            let capacity = count as usize + 2;
            let mut uses = vec![1; capacity];
            uses[..2].fill(count);
            let mut next_instruction = count;
            let mut next_register = count + 2;
            let result = RegionScratch::new(capacity).optimize_pure_region(
                &region,
                RegionContext {
                    known_flags: None,
                    virtual_register_capacity: capacity,
                    total_uses: &uses,
                    known_consts: &vec![None; capacity],
                    entry_ranges: &vec![None; capacity],
                    entry_range_lanes: None,
                    is_vec128: &vec![true; capacity],
                    banks: &vec![Some(crate::aegraph::RegFileClass::Vec128); capacity],
                    features: selected_instruction_analyses::AvailableFeatures::Aarch64(
                        target::Aarch64FeatureSet::BASELINE_AARCH64,
                    ),
                    emit_rows: &rows,
                    model: &model,
                    gpr64_class: gpr,
                },
                (&mut next_instruction, &mut next_register),
                &mut Vec::new(),
                #[cfg(feature = "dag-bytes")]
                None,
            );
            if !share {
                assert!(result.is_none());
                assert_eq!((next_instruction, next_register), (2, 4));
            } else {
                let (emitted, _) = result.unwrap();
                assert_eq!(emitted.len(), count as usize);
                assert_eq!(emitted[0].kind, SelectedInstructionKind::PackedMulI32x4Reg);
                assert!(
                    emitted[1..]
                        .iter()
                        .all(|row| row.kind == SelectedInstructionKind::PackedCopy128Reg)
                );
            }
        }
    }

    #[test]
    fn removing_one_vector_copy_reports_the_deployment_latency() {
        use crate::aegraph::{EmitRows, RegionContext, RegionScratch};
        use register_environment::baseline_target_register_environment;
        use selected_instructions::{SelectedInstructionId, SelectedInstructionProvenance};
        use target::NativeTarget;

        for (target, saved_cycles) in [
            (NativeTarget::macos_arm64(), 1),
            (NativeTarget::linux_arm64(), 2),
            (NativeTarget::linux_x64(), 0),
        ] {
            let environment = baseline_target_register_environment(target).unwrap();
            let keys = environment.selected_keys();
            let rows = EmitRows::resolve(&environment, &keys, target.architecture).unwrap();
            let gpr = environment.constraint(keys.copy_i64).unwrap().operands[0].class;
            let region = [0, 1].map(|index| {
                rows.build_vec_copy(
                    VirtualRegisterId(index),
                    VirtualRegisterId(index + 1),
                    SelectedInstructionId(index),
                    SelectedInstructionProvenance::default(),
                )
                .unwrap()
            });
            let mut next_instruction = 2;
            let mut next_register = 3;
            let (selected, saving) = RegionScratch::new(3)
                .optimize_pure_region(
                    &region,
                    RegionContext {
                        known_flags: None,
                        virtual_register_capacity: 3,
                        total_uses: &[1; 3],
                        known_consts: &[None; 3],
                        entry_ranges: &[None; 3],
                        entry_range_lanes: None,
                        is_vec128: &[true; 3],
                        banks: &[Some(crate::aegraph::RegFileClass::Vec128); 3],
                        features: selected_instruction_analyses::AvailableFeatures::Aarch64(
                            target::Aarch64FeatureSet::BASELINE_AARCH64,
                        ),
                        emit_rows: &rows,
                        model: &TargetCostModel::for_target(target),
                        gpr64_class: gpr,
                    },
                    (&mut next_instruction, &mut next_register),
                    &mut Vec::new(),
                    #[cfg(feature = "dag-bytes")]
                    None,
                )
                .expect("a single copy issues less work");
            assert_eq!(selected.len(), 1);
            assert_eq!(saving, saved_cycles, "{target:?}");
        }
    }

    #[test]
    fn parallel_products_beat_a_smaller_serial_multiply_accumulate() {
        use target::NativeTarget;

        let mut graph = AeGraph::with_capacity(8);
        let [left, right, scale, bias] =
            [0, 1, 2, 3].map(|index| graph.add(ENode::ExternalVec(VirtualRegisterId(index))));
        let product = graph.add(ENode::VecMulI32x4(left, right));
        let addend = graph.add(ENode::VecMulI32x4(scale, bias));
        let sum = ENode::VecAddU32x4(product, addend);
        let root = graph.add(sum);
        assert!(graph.add_equivalent(
            root,
            ENode::VecMulAddI32x4 {
                lhs: left,
                rhs: right,
                addend,
            }
        ));
        for (target, cycles, issue, spill) in [
            (NativeTarget::macos_arm64(), 5, 3, 7),
            (NativeTarget::linux_arm64(), 6, 5, 8),
            (NativeTarget::windows_arm64(), 6, 5, 8),
            (NativeTarget::linux_x64(), 4, 5, 6),
        ] {
            let mut model = TargetCostModel::for_target(target);
            // Both multiplies can start together. The fused alternative
            // must wait for the addend. Do not admit a fused x86 opcode.
            let plan = DpExtraction::solve_legal_roots(
                &graph,
                &model,
                &[root],
                |node| {
                    model.arch == Architecture::Aarch64
                        || !matches!(node, ENode::VecMulAddI32x4 { .. })
                },
                fixed_width_bytes,
            )
            .unwrap();
            let cost = plan.class_cost(&graph, root).unwrap();
            assert_eq!(graph.node(cost.best_node), sum);
            assert_eq!(cost.throughput_quarter_cycles, issue);
            let schedule = plan.schedule_roots(&graph, &[root]);
            assert_eq!(
                graph_score(&graph, &plan, &model, &schedule, &[root]),
                cycles * 4
            );
            // All four live inputs need homes, even though the tree can be
            // evaluated with three temporaries when leaves arrive on demand.
            model.target_vec_reg_budget = 3;
            assert_eq!(
                graph_score(&graph, &plan, &model, &schedule, &[root]),
                (cycles + spill) * 4
            );
        }
    }

    #[test]
    fn issue_pressure_can_reject_the_certified_shortest_shared_cover() {
        let mut graph = AeGraph::with_capacity(8);
        let [lhs, rhs, first, second] =
            [0, 1, 2, 3].map(|index| graph.add(ENode::ExternalVec(VirtualRegisterId(index))));
        let product = graph.add(ENode::VecMulI32x4(lhs, rhs));
        let roots = [first, second].map(|addend| {
            let root = graph.add(ENode::VecAddU32x4(product, addend));
            assert!(graph.add_equivalent(root, ENode::VecMulAddI32x4 { lhs, rhs, addend }));
            root
        });
        let mut model = TargetCostModel::for_architecture(Architecture::Aarch64);
        for (issue_quarter_cycles, expected_quarter_cycles, expected_words) in
            [(2, 12, 2), (14, 20, 3)]
        {
            // The second, synthetic rate still favors one MLA in isolation.
            // Two MLAs then need 28 quarter cycles, versus 20 for a shared
            // product feeding two independent adds.
            model.table.simd.mla_i32.cycles_per_issue_quarter_cycles = issue_quarter_cycles;
            let mut route = Err("unreported");
            let plan = DpExtraction::solve_recorded(
                &graph,
                &model,
                &roots,
                |_| true,
                fixed_width_bytes,
                Some(&mut route),
            )
            .unwrap();
            let schedule = plan.schedule_roots(&graph, &roots);
            assert_eq!(schedule.len() - 4, expected_words);
            assert_eq!(
                graph_score(&graph, &plan, &model, &schedule, &roots),
                expected_quarter_cycles
            );
            if expected_words == 3 {
                assert_eq!(route, Err("simd_bottleneck"));
            } else {
                assert!(matches!(route, Ok(Some(_))));
            }
        }
    }

    #[test]
    fn empty_roots_fast_reject_and_large_graph_spill_match_schedule_rules() {
        let model = TargetCostModel::for_architecture(Architecture::Aarch64);

        // Fast-reject when fewer instructions than arithmetic costs leaves `tails` untouched.
        let mut tails = [7u32; 4];
        assert_eq!(
            placed_score(
                &model,
                &[],
                &[OpCost::M4_VECTOR_ALU],
                &[(VirtualRegisterId(0), 1)],
                &mut tails,
            ),
            None
        );
        assert_eq!(tails, [7u32; 4]);

        // Empty root slice must not vacuously report `vector_roots == true`.
        let mut small = AeGraph::with_capacity(8);
        let first_input = small.add(ENode::ExternalVec(VirtualRegisterId(0)));
        let second_input = small.add(ENode::ExternalVec(VirtualRegisterId(1)));
        let sum = small.add(ENode::VecAddU32x4(first_input, second_input));
        let small_plan =
            DpExtraction::solve_legal_roots(&small, &model, &[sum], |_| true, fixed_width_bytes)
                .unwrap();
        assert!(!vector_roots(&small, &small_plan, &model, &[]));
        assert_eq!(graph_score(&small, &small_plan, &model, &[], &[]), 0);

        // Graph with > INLINE_TAIL_CAPACITY (64) classes exercises the heap-spill path.
        let mut large = AeGraph::with_capacity(INLINE_TAIL_CAPACITY + 16);
        let mut leaves = Vec::with_capacity(INLINE_TAIL_CAPACITY + 2);
        for index in 0..(INLINE_TAIL_CAPACITY + 2) {
            leaves.push(large.add(ENode::ExternalVec(VirtualRegisterId(index as u32))));
        }
        let large_root = large.add(ENode::VecAddU32x4(leaves[0], leaves[1]));
        let large_plan = DpExtraction::solve_legal_roots(
            &large,
            &model,
            &[large_root],
            |_| true,
            fixed_width_bytes,
        )
        .unwrap();
        let small_schedule = small_plan.schedule_roots(&small, &[sum]);
        let large_schedule = large_plan.schedule_roots(&large, &[large_root]);
        assert_eq!(
            graph_score(&large, &large_plan, &model, &large_schedule, &[large_root]),
            graph_score(&small, &small_plan, &model, &small_schedule, &[sum]),
        );
    }

    #[test]
    fn port_vectors_differentiate_contention_and_remain_monotone_and_deterministic() {
        use selected_instruction_analyses::simd_cost::SimdProfile;
        use target::NativeTarget;

        // Build 4 independent narrowing ops + 2 independent i16 multiplies so port
        // contention dominates latency on Skylake (Port 5) while Zen 4 executes
        // multiplies (FP0|FP3) and narrows (FP1|FP2) on disjoint vector pipes.
        let mut graph = AeGraph::with_capacity(32);
        let inputs: Vec<_> = (0..8)
            .map(|index| graph.add(ENode::ExternalVec(VirtualRegisterId(index))))
            .collect();
        let narrows: Vec<_> = (0..4)
            .map(|index| graph.add(ENode::VecNarrowI16x8ToU8x8Sat(inputs[index])))
            .collect();
        let mul_a = graph.add(ENode::VecMulI16x8(inputs[4], inputs[5]));
        let mul_b = graph.add(ENode::VecMulI16x8(inputs[6], inputs[7]));
        let subset_roots = [narrows[0], narrows[1], narrows[2], narrows[3]];
        let full_roots = [narrows[0], narrows[1], narrows[2], narrows[3], mul_a, mul_b];

        let score_for = |profile: SimdProfile, roots: &[EClassId]| {
            let mut model = TargetCostModel::for_target(NativeTarget::linux_x64());
            model.table.simd = profile;
            let plan =
                DpExtraction::solve_legal_roots(&graph, &model, roots, |_| true, fixed_width_bytes)
                    .unwrap();
            let schedule = plan.schedule_roots(&graph, roots);
            let score = graph_score(&graph, &plan, &model, &schedule, roots);
            // Determinism check: identical inputs produce identical schedule and score.
            let repeat_plan =
                DpExtraction::solve_legal_roots(&graph, &model, roots, |_| true, fixed_width_bytes)
                    .unwrap();
            let repeat_schedule = repeat_plan.schedule_roots(&graph, roots);
            assert_eq!(schedule, repeat_schedule);
            assert_eq!(
                score,
                graph_score(&graph, &repeat_plan, &model, &repeat_schedule, roots)
            );
            score
        };

        let skylake_narrows = score_for(SimdProfile::X86_64_SKYLAKE, &subset_roots);
        let zen4_narrows = score_for(SimdProfile::X86_64_ZEN4, &subset_roots);
        // 4 narrows saturate Skylake Port 5 (16 q4) vs Zen 4 2-pipe FP1|FP2 (8 q4).
        assert_eq!(skylake_narrows, 16);
        assert_eq!(zen4_narrows, 8);
        assert!(skylake_narrows > zen4_narrows);

        // Monotonicity: adding 2 independent multiplies never reduces score.
        let skylake_full = score_for(SimdProfile::X86_64_SKYLAKE, &full_roots);
        let zen4_full = score_for(SimdProfile::X86_64_ZEN4, &full_roots);
        assert!(skylake_full >= skylake_narrows);
        assert!(zen4_full >= zen4_narrows);
        // On Zen 4, adding 2 multiplies (FP0|FP3, latency 3 -> 12 q4) exceeds 4 narrows (8 q4)
        // only by critical path (12 q4), not by summing port pressure on the same pipe.
        assert_eq!(zen4_full, 12);
    }

    #[test]
    fn hot_scalar_prefers_low_latency_strength_reduction_while_cold_keeps_compact_imul() {
        use crate::aegraph::rewrites::{TargetRewriteCaps, saturate};
        use target::NativeTarget;

        let mut graph = AeGraph::with_capacity(16);
        let input = graph.add(ENode::External(VirtualRegisterId(0)));
        let root = graph.add(ENode::MulImm(input, 24));
        let caps = TargetRewriteCaps {
            max_add_shifted_left: 3,
            has_madd: false,
            has_shifted_alu: false,
            has_select_transform: false,
            has_materialize_boolean: false,
            architecture: Architecture::X86_64,
            has_add_imm: true,
            has_mul_imm: true,
            has_sub_imm: true,
            can_introduce_shift_or_mask: true,
            has_vec_mul_add_i16x8: false,
            has_vec_mul_add_i32x4: false,
            has_vec_sra_narrow_u8x8: false,
            has_vec_zero: false,
            has_sse_zero: false,
            has_wide_zero: false,
            has_zmm_zero: false,
            has_vec_add_i16x8: false,
            has_vec_sub_i16x8: false,
            has_vec_mul_i16x8: false,
            has_vec_sra_i16x8: false,
            has_vec_pack_i32x4_to_i16x8: false,
            known_flags: None,
        };
        saturate(&mut graph, caps, 4);

        // Price `MulImm` as compact 4 B and `AddShiftedLeft` + `ShlImm` as 4 + 4 = 8 B.
        let byte_price = |node: ENode| {
            if matches!(node, ENode::External(_)) {
                Some(0)
            } else if matches!(
                node,
                ENode::MulImm(_, _) | ENode::AddShiftedLeft { .. } | ENode::ShlImm(_, _)
            ) {
                Some(4)
            } else {
                Some(8)
            }
        };

        let cold_model = TargetCostModel::for_target_and_profile(
            NativeTarget::linux_x64(),
            target::MicroarchProfile::X86_64Zen4,
        );
        let cold_plan =
            DpExtraction::solve_legal_roots(&graph, &cold_model, &[root], |_| true, byte_price)
                .unwrap();
        assert!(
            matches!(
                graph.node(cold_plan.class_cost(&graph, root).unwrap().best_node),
                ENode::MulImm(_, 24)
            ),
            "cold scalar block must keep compact 4-byte MulImm(24)"
        );

        let hot_model = cold_model.for_hot_scalar(true);
        let hot_plan =
            DpExtraction::solve_legal_roots(&graph, &hot_model, &[root], |_| true, byte_price)
                .unwrap();
        assert!(
            matches!(
                graph.node(hot_plan.class_cost(&graph, root).unwrap().best_node),
                ENode::ShlImm(_, 3)
            ),
            "hot scalar block must choose 2-cycle ShlImm(AddShiftedLeft(x, x, 1), 3) over 3-cycle MulImm"
        );
        let hot_schedule = hot_plan.schedule_roots(&graph, &[root]);
        assert_eq!(
            graph_score(&graph, &hot_plan, &hot_model, &hot_schedule, &[root]),
            8
        );
    }

    #[test]
    fn hot_scalar_balances_multiply_chain_unless_gpr_budget_would_spill() {
        use crate::aegraph::rewrites::{TargetRewriteCaps, saturate};
        use target::NativeTarget;

        let mut graph = AeGraph::with_capacity(16);
        let [v0, v1, v2, v3] =
            [0, 1, 2, 3].map(|index| graph.add(ENode::External(VirtualRegisterId(index))));
        let m01 = graph.add(ENode::Mul(v0, v1));
        let m012 = graph.add(ENode::Mul(m01, v2));
        let root = graph.add(ENode::Mul(m012, v3));
        let caps = TargetRewriteCaps {
            max_add_shifted_left: 3,
            has_madd: false,
            has_shifted_alu: false,
            has_select_transform: false,
            has_materialize_boolean: false,
            architecture: Architecture::X86_64,
            has_add_imm: true,
            has_mul_imm: true,
            has_sub_imm: true,
            can_introduce_shift_or_mask: true,
            has_vec_mul_add_i16x8: false,
            has_vec_mul_add_i32x4: false,
            has_vec_sra_narrow_u8x8: false,
            has_vec_zero: false,
            has_sse_zero: false,
            has_wide_zero: false,
            has_zmm_zero: false,
            has_vec_add_i16x8: false,
            has_vec_sub_i16x8: false,
            has_vec_mul_i16x8: false,
            has_vec_sra_i16x8: false,
            has_vec_pack_i32x4_to_i16x8: false,
            known_flags: None,
        };
        saturate(&mut graph, caps, 4);

        let byte_price = |node: ENode| {
            if matches!(node, ENode::External(_)) {
                Some(0)
            } else {
                Some(4)
            }
        };

        let hot_model = TargetCostModel::for_target_and_profile(
            NativeTarget::linux_x64(),
            target::MicroarchProfile::X86_64Zen4,
        )
        .for_hot_scalar(true);
        let hot_plan =
            DpExtraction::solve_legal_roots(&graph, &hot_model, &[root], |_| true, byte_price)
                .unwrap();
        let hot_root = graph.node(hot_plan.class_cost(&graph, root).unwrap().best_node);
        let ENode::Mul(left_child, right_child) = hot_root else {
            panic!("expected Mul root");
        };
        assert_ne!(
            graph.find_const(right_child),
            graph.find_const(v3),
            "hot scalar block with spare GPRs should balance (((v0*v1)*v2)*v3) into (v0*v1)*(v2*v3)"
        );
        assert_eq!(graph.find_const(left_child), graph.find_const(m01));
        let hot_schedule = hot_plan.schedule_roots(&graph, &[root]);
        // Balanced tree cuts critical path from 9 cycles (36 q4) to 6 cycles (24 q4).
        assert_eq!(
            graph_score(&graph, &hot_plan, &hot_model, &hot_schedule, &[root]),
            24
        );

        // With tight GPR budget (2 registers), balanced tree (Ershov need 3) would spill,
        // while serial chain (Ershov need 2) fits without spilling and must win.
        let mut tight_model = hot_model;
        tight_model.target_reg_budget = 2;
        let tight_plan =
            DpExtraction::solve_legal_roots(&graph, &tight_model, &[root], |_| true, byte_price)
                .unwrap();
        let tight_root = graph.node(tight_plan.class_cost(&graph, root).unwrap().best_node);
        let ENode::Mul(tight_left, tight_right) = tight_root else {
            panic!("expected Mul root under tight GPR budget");
        };
        let (canonical_left, canonical_right) =
            (graph.find_const(tight_left), graph.find_const(tight_right));
        assert!(
            (canonical_left == graph.find_const(m012) && canonical_right == graph.find_const(v3))
                || (canonical_left == graph.find_const(v3)
                    && canonical_right == graph.find_const(m012)),
            "tight GPR budget must refuse balanced tree that would introduce GPR spills, got {tight_root:?}"
        );
    }

    #[test]
    fn hot_scalar_port_pressure_distinguishes_skylake_disjoint_lea_shift_from_zen4() {
        use target::{MicroarchProfile, NativeTarget};

        let mut graph = AeGraph::with_capacity(24);
        let inputs: Vec<_> = (0..8)
            .map(|index| graph.add(ENode::External(VirtualRegisterId(index))))
            .collect();
        let mut roots = Vec::new();
        for index in 0..4 {
            roots.push(graph.add(ENode::AddShiftedLeft {
                base: inputs[index],
                index: inputs[index + 4],
                shift: 1,
            }));
            roots.push(graph.add(ENode::ShlImm(inputs[index], 3)));
        }

        let score_for = |profile: MicroarchProfile| {
            let model = TargetCostModel::for_target_and_profile(NativeTarget::linux_x64(), profile)
                .for_hot_scalar(true);
            let plan = DpExtraction::solve_legal_roots(
                &graph,
                &model,
                &roots,
                |_| true,
                fixed_width_bytes,
            )
            .unwrap();
            let schedule = plan.schedule_roots(&graph, &roots);
            graph_score(&graph, &plan, &model, &schedule, &roots)
        };

        let skylake = score_for(MicroarchProfile::X86_64Skylake);
        let zen4 = score_for(MicroarchProfile::X86_64Zen4);
        // Skylake runs LEA on p15 and shifts on p06 (disjoint -> 2 cycles = 8 q4);
        // Zen 4 shares alu01 across LEA and shifts (4+4 ops / 2 pipes -> 4 cycles = 16 q4).
        assert_eq!(skylake, 8);
        assert_eq!(zen4, 16);
        assert!(skylake < zen4);
    }
}
