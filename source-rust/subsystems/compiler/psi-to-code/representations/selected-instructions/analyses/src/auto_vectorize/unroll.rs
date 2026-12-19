// Selects and emits an unrolled steady-state vector group loop ahead of the single-vector cleanup body, pricing issue pressure, recurrences, and register spills.

use super::*;
use crate::simd_cost::{OpCost, SimdProfile};
use selected_instructions::PackedDifferenceOp;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Layout {
    vectors: u32, // Unroll factor: 1, 2, or 4 vectors per group iteration.
    paired: bool, // True when AArch64 LDP/STP pairs two adjacent 128-bit transfers.
}

#[derive(Debug, Clone, Copy)]
struct Demand {
    x86: bool,
    wide: bool, // True for 256-bit AVX2 YMM registers; false for 128-bit XMM/Q.
    profile: &'static SimdProfile,
    loads: u32,
    // Narrow streams cover two or four result vectors per Q load.
    half_loads: u32,
    quarter_loads: u32,
    shared_extensions: u32, // Low/high widen pairs that share one 128-bit input across two slots.
    reused_addresses: u32, // Widening transfers that reuse a base+offset already computed in this group.
    arithmetic: u32,
    arithmetic_q4: u32, // Quarter-cycles (`4 * recip_throughput`) summed across one vector's DAG ops.
    reduction: Option<OpCost>,
    invariant_vectors: u16, // Broadcasts hoisted to the preheader that occupy vector regs across the loop.
    peak_vectors: u16,      // Peak simultaneous live vector temps within one copy of the DAG.
    live_gprs: u16, // Distinct bases, IV, step, bounds, and GPR broadcasts live across the loop.
    register_cutoff: bool, // True when the single-vector cutoff lives in a GPR rather than an immediate.
}

impl Demand {
    fn for_loop(group: &GroupLoop<'_>) -> Option<Self> {
        let candidate = group.candidate;
        let x86 = group.memory.x86;
        let profile = group.memory.profile;
        match candidate.domain {
            ElementDomain::Int {
                elem_size: 1 | 2 | 4,
            }
            | ElementDomain::Float32 => {}
            _ => return None,
        }
        // Last uses, not total DAG size, determine simultaneous results.
        // The emitter visits every copy of a node before its consumers.
        let last_use = group.last_use;
        let mut demand = Self {
            x86,
            wide: group.memory.wide,
            profile,
            loads: 0,
            half_loads: 0,
            quarter_loads: 0,
            shared_extensions: 0,
            reused_addresses: 0,
            arithmetic: 0,
            arithmetic_q4: 0,
            reduction: None,
            invariant_vectors: 0,
            peak_vectors: 0,
            // Count distinct bases, the induction variable, single-vector step,
            // and any original bound or materialized single-vector cutoff.
            live_gprs: u16::try_from(group.bases.entries.len()).ok()?.checked_add(
                2 + u16::from(matches!(candidate.limit, LoopLimit::Register(_)))
                    + u16::from(matches!(group.cutoff, LoopLimit::Register(_))),
            )?,
            register_cutoff: matches!(group.cutoff, LoopLimit::Register(_)),
        };
        for node in &candidate.dag {
            match *node {
                VecDagNode::Load { lane_bytes, .. } => {
                    demand.loads += 1;
                    if !x86 && candidate.widening {
                        match candidate.domain.elem_size() / lane_bytes {
                            1 => {}
                            2 => demand.half_loads += 1,
                            4 => demand.quarter_loads += 1,
                            _ => return None,
                        }
                    }
                }
                VecDagNode::Widening(operation) if candidate.widening => {
                    use widening::{Extension, Operation};
                    let cost = match operation {
                        Operation::Extend(..) => {
                            if !x86 && operation.output_span(candidate.domain.elem_size()) == 2 {
                                demand.shared_extensions += 1;
                            }
                            profile.widen
                        }
                        Operation::Product(Extension::UnsignedByte, _) => profile.mul_i16,
                        Operation::Product(Extension::SignedHalfword, _) => profile.mul_i32,
                        Operation::Accumulate(Extension::UnsignedByte, _) => profile.mla_i16,
                        Operation::Accumulate(Extension::SignedHalfword, _) => profile.mla_i32,
                        Operation::Product(Extension::UnsignedByteToWord, _)
                        | Operation::Accumulate(Extension::UnsignedByteToWord, _) => return None,
                    };
                    demand.arithmetic += 1;
                    demand.arithmetic_q4 += u32::from(cost.recip_throughput_q4);
                }
                VecDagNode::Broadcast(source) => {
                    demand.invariant_vectors = demand.invariant_vectors.saturating_add(1);
                    // The original source stays live for the scalar tail.
                    // Only the DUP result survives a literal materialization.
                    match source {
                        UniformScalar::Gpr(_) => {
                            demand.live_gprs = demand.live_gprs.saturating_add(1)
                        }
                        UniformScalar::Float32(_) => {
                            demand.invariant_vectors = demand.invariant_vectors.saturating_add(1)
                        }
                        UniformScalar::Literal(_) => {}
                    }
                }
                VecDagNode::SignExtend { .. } if x86 => {
                    demand.arithmetic += 2;
                    demand.arithmetic_q4 += 2 * u32::from(profile.shift.recip_throughput_q4);
                }
                VecDagNode::Binary { op, .. } => {
                    let cost = match op {
                        VectorBinaryOp::MulI16x8 => profile.mul_i16,
                        VectorBinaryOp::MulI32x4 if x86 && !group.memory.wide => {
                            profile.sse_mul_i32?
                        }
                        VectorBinaryOp::MulI32x4 => profile.mul_i32,
                        VectorBinaryOp::Difference { operation, .. } => {
                            if x86 && !x86::is_u8_sad(candidate, op) {
                                if matches!(
                                    operation,
                                    absolute_difference::Operation::WrappedHalfwords
                                        | absolute_difference::Operation::WrappedWords
                                ) {
                                    demand.arithmetic += 1;
                                    demand.arithmetic_q4 +=
                                        u32::from(profile.int_alu.recip_throughput_q4);
                                } else {
                                    demand.arithmetic += 2;
                                    demand.arithmetic_q4 +=
                                        2 * u32::from(profile.int_alu.recip_throughput_q4);
                                }
                            } else if !x86
                                && matches!(
                                    operation,
                                    absolute_difference::Operation::WrappedHalfwords
                                        | absolute_difference::Operation::WrappedWords
                                )
                            {
                                demand.arithmetic += 1;
                                demand.arithmetic_q4 +=
                                    u32::from(profile.int_alu.recip_throughput_q4);
                            }
                            profile.int_alu
                        }
                        VectorBinaryOp::AddU8x16
                        | VectorBinaryOp::AddI16x8
                        | VectorBinaryOp::AddU32x4
                        | VectorBinaryOp::SubU8x16
                        | VectorBinaryOp::SubI16x8
                        | VectorBinaryOp::SubI32x4
                        | VectorBinaryOp::BitAndU8x16
                        | VectorBinaryOp::BitOrU8x16
                        | VectorBinaryOp::BitXorU8x16
                        | VectorBinaryOp::BitAndU32x4
                        | VectorBinaryOp::BitOrU32x4
                        | VectorBinaryOp::BitXorU32x4 => profile.int_alu,
                        VectorBinaryOp::MulF32x4 => profile.f32_mul,
                        VectorBinaryOp::AddF32x4 | VectorBinaryOp::SubF32x4 => profile.f32_alu,
                    };
                    demand.arithmetic += 1;
                    demand.arithmetic_q4 += u32::from(cost.recip_throughput_q4);
                }
                VecDagNode::Widening(_) | VecDagNode::SignExtend { .. } => return None,
            }
        }
        if let LoopOutput::Reduce(sum) = candidate.output {
            let operation = if group.pair_accumulation().is_some() {
                profile.recurrent_pairwise_add?
            } else if sum.multiplier.is_some() {
                profile.recurrent_mla_i32()
            } else {
                profile.int_alu
            };
            demand.reduction = Some(operation);
            demand.arithmetic += 1;
            demand.arithmetic_q4 += u32::from(operation.recip_throughput_q4);
            // The seed survives the loop until the vector exit.
            demand.live_gprs = demand.live_gprs.saturating_add(1);
        }
        if !x86 && candidate.widening {
            demand.reused_addresses =
                (demand.loads + 1).checked_sub(group.bases.entries.len() as u32)?;
        }
        if demand.arithmetic == 0 || demand.loads == 0 {
            return None;
        }
        let mut live = 0u16;
        for (position, node) in candidate.dag.iter().enumerate() {
            if matches!(node, VecDagNode::Broadcast(_)) {
                continue;
            }
            if let VecDagNode::Widening(mut operation) = *node {
                let inputs = operation.operands();
                for (slot, &input) in inputs.iter().enumerate() {
                    if last_use[input] == position
                        && !inputs[..slot].contains(&input)
                        && !matches!(candidate.dag[input], VecDagNode::Broadcast(_))
                    {
                        live -= 1;
                    }
                }
            }
            if let VecDagNode::Binary { lhs, rhs, .. } = *node {
                for input in [Some(lhs), (lhs != rhs).then_some(rhs)]
                    .into_iter()
                    .flatten()
                {
                    if last_use[input] == position
                        && !matches!(candidate.dag[input], VecDagNode::Broadcast(_))
                    {
                        live -= 1;
                    }
                }
            }
            if let VecDagNode::SignExtend { input, .. } = *node
                && last_use[input] == position
                && !matches!(candidate.dag[input], VecDagNode::Broadcast(_))
            {
                live -= 1;
            }
            if last_use[position] > position {
                live = live.checked_add(1)?;
            }
            demand.peak_vectors = demand.peak_vectors.max(live);
        }
        Some(demand)
    }

    fn cost(self, layout: Layout) -> Score {
        let width = layout.vectors;
        let full_loads = self.loads - self.half_loads - self.quarter_loads;
        let loads = full_loads * width + self.half_loads * width.div_ceil(2) + self.quarter_loads;
        let saved_extensions = self.shared_extensions * (width / 2);
        let stores = u32::from(self.reduction.is_none());
        let transfers = loads + stores * width;
        let addresses = if self.x86 || width == 1 {
            0
        } else {
            self.loads + stores - self.reused_addresses
        };
        // Pair within a stream only. A single Q from each of two
        // independent bases still requires two loads.
        let memory_instructions = if layout.paired {
            (full_loads + stores) * width.div_ceil(2) + self.half_loads + self.quarter_loads
        } else {
            transfers
        };
        let instructions =
            memory_instructions + self.arithmetic * width - saved_extensions + addresses + 3;
        // Each accumulator recurs once per group. Doubling the width
        // doubles the issue demand but leaves that dependency length fixed.
        // Invariant splats occupy registers and execute outside the group.
        let pressure_q4 = self
            .profile
            .loop_issue_q4(loads, stores * width, instructions)
            .max(
                self.arithmetic_q4 * width
                    - saved_extensions * u32::from(self.profile.widen.recip_throughput_q4),
            );
        // Only the Arm cover needs an address scratch. x86-64 encodes
        // the scaled index directly. Both may need a group-sized cutoff.
        let gprs = self.live_gprs.saturating_add(if width > 1 {
            u16::from(!self.x86) + u16::from(self.register_cutoff)
        } else {
            0
        });
        let vectors = self
            .peak_vectors
            .saturating_add(u16::from(self.reduction.is_some()))
            .saturating_mul(width as u16)
            .saturating_add(self.invariant_vectors);
        let recurrence_q4 = self.reduction.map_or(4, |operation| operation.latency * 4);
        Score {
            cycles_q4: self.profile.loop_registers(self.wide).bottleneck_q4(
                recurrence_q4,
                pressure_q4,
                gprs,
                vectors,
            ),
            instructions,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Score {
    cycles_q4: u32,    // Quarter-cycles per group; primary sort key in `Ord`.
    instructions: u32, // Static instruction count per group; breaks throughput ties.
}

impl Score {
    fn twice(self) -> Self {
        Self {
            cycles_q4: self.cycles_q4.saturating_mul(2),
            instructions: self.instructions.saturating_mul(2),
        }
    }
}

fn select(demand: Demand, max_vectors: u64, pairs: bool) -> Layout {
    let mut best = Layout {
        vectors: 1,
        paired: false,
    };
    if max_vectors < 2 {
        return best;
    }
    let mut cost = demand.cost(best);
    for vectors in [2, 4] {
        if max_vectors < u64::from(vectors) {
            break;
        }
        cost = cost.twice();
        for paired in [false, true] {
            if paired && !pairs {
                continue;
            }
            let candidate = Layout { vectors, paired };
            let score = demand.cost(candidate);
            if score < cost {
                cost = score;
                best = candidate;
            }
        }
    }
    best
}

/// Widening streams scale the same group counter by different byte counts.
/// The preheader assigns a distinct adjusted base to each (pointer, stride).
/// Reuse the resulting address for all reads and writes of that stream.
struct GroupTransfers {
    element_index: bool,
    layout: Layout,
    addresses: SmallMap<VirtualRegisterId, VirtualRegisterId>,
}

pub(super) struct GroupLoop<'a> {
    pub(super) memory: VectorMemory,
    pub(super) candidate: &'a VectorizableLoop,
    pub(super) bases: &'a SmallMap<(BasePointerSource, u8), VirtualRegisterId>,
    pub(super) dag_vregs: &'a [VirtualRegisterId],
    pub(super) last_use: &'a [usize],
    pub(super) place_index: &'a MemoryPlaceIndex,
    pub(super) counter: VirtualRegisterId,
    pub(super) cutoff: LoopLimit, // First invalid start in `counter`'s units (elements, bytes, or groups).
    pub(super) preheader: SelectedBlockId,
    pub(super) tail: SelectedBlockId,
    pub(super) tail_update: usize, // Instruction index in `tail` before the IV increment, where reductions splice in.
    pub(super) exit: SelectedBlockId,
    pub(super) overlap_entry: Option<(SelectedBlockId, SelectedBlockId)>, // `(vec_guard, scalar_header)` when a write-only map may rewind `iv` to `end - width`.
    pub(super) remaining: Option<VirtualRegisterId>,
}

// Only reachable after at least one complete group. The recovered scalar
// index is at most end, and end - width is at least the original start.
// A second visit must have index == end, so there is no third visit.
pub(super) fn finish_map(
    emit: &mut Emitter<'_>,
    candidate: &VectorizableLoop,
    mut recovery: Vec<SelectedInstruction>,
    width: u64,
    check: SelectedBlockId,
    entry: SelectedSuccessor,
    done: SelectedSuccessor,
    origin: SelectedBlockOrigin,
) -> Result<(), VectorizationError> {
    let LoopLimit::Register(end) = candidate.limit else {
        return Err(VectorizationError::MalformedLoop);
    };
    if check.0 as usize != emit.function.blocks.len() {
        return Err(VectorizationError::MalformedLoop);
    }
    let next = next_block_id(emit.function)?;
    let rewind = SelectedBlockId(
        next.max(
            check
                .0
                .checked_add(1)
                .ok_or(VectorizationError::MalformedLoop)?,
        ),
    );
    let keys = &emit.constraints.keys;
    recovery.push(emit.compare(candidate.iv, candidate.limit)?);
    let branch = emit.instruction(
        SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual,
        keys.conditional_branch,
        &[],
    )?;
    emit.function.blocks.push(SelectedBlock {
        id: check,
        origin,
        instructions: recovery,
        terminator: SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
            instruction: branch,
            when_less: SelectedSuccessor {
                block: rewind,
                ..entry.clone()
            },
            when_not_less: done,
        },
    });
    let subtract = emit.instruction(
        SelectedInstructionKind::WrappingSubtractI64Immediate {
            immediate: IntegerValue::Unsigned(width.into()),
        },
        keys.subtract_i64_immediate,
        &[end, candidate.iv],
    )?;
    let jump = emit.instruction(SelectedInstructionKind::Jump, keys.jump, &[])?;
    emit.function.blocks.push(SelectedBlock {
        id: rewind,
        origin,
        instructions: vec![subtract],
        terminator: SelectedTerminator::Jump {
            instruction: jump,
            successor: entry,
        },
    });
    Ok(())
}

pub(super) struct Emitter<'a> {
    pub(super) function: &'a mut SelectedFunction,
    pub(super) constraints: &'a SelectedSelectionConstraints,
    pub(super) catalog: &'a PreparedRegisterConstraintCatalog,
    pub(super) next_id: &'a mut u32,
    pub(super) provenance: SelectedInstructionProvenance,
}

impl Emitter<'_> {
    // Skip edges keep the original index. Only a completed vector body
    // converts the byte counter or adds the distance from a biased base.
    pub(super) fn recover_index(
        &mut self,
        candidate: &VectorizableLoop,
        counter: VirtualRegisterId,
        counts_elements: bool,
    ) -> Result<Vec<SelectedInstruction>, VectorizationError> {
        let keys = &self.constraints.keys;
        let index = candidate.iv;
        let shift = candidate.domain.index_shift();
        let mut recovery = Vec::new();
        if candidate.widening || candidate.narrow.is_some() {
            let kind = if counts_elements {
                SelectedInstructionKind::WrappingAddI64
            } else {
                SelectedInstructionKind::AddShiftedLeftI64 {
                    shift: candidate.domain.vector_lanes().trailing_zeros() as u8,
                }
            };
            recovery.push(self.instruction(kind, keys.add_i64, &[index, counter, index])?);
        } else if shift != 0 {
            recovery.push(self.instruction(
                SelectedInstructionKind::ShiftRightU64Immediate { shift },
                keys.extend_integer_word,
                &[counter, index],
            )?);
        }
        Ok(recovery)
    }

    pub(super) fn scratch(
        &mut self,
        like: VirtualRegisterId,
        operand: u16,
    ) -> Result<VirtualRegisterId, VectorizationError> {
        let template = self
            .function
            .virtual_register(like)
            .ok_or(VectorizationError::MalformedLoop)?;
        let class = template.class;
        let scalar_type = template.scalar_type;
        push_vreg(
            self.function,
            class,
            scalar_type,
            SelectedInstructionId(*self.next_id),
            operand,
        )
    }

    pub(super) fn instruction(
        &mut self,
        kind: SelectedInstructionKind,
        key: RegisterConstraintKey,
        operands: &[VirtualRegisterId],
    ) -> Result<SelectedInstruction, VectorizationError> {
        build_inst(
            alloc_inst(self.next_id),
            kind,
            key,
            operands,
            self.catalog,
            self.provenance.clone(),
        )
    }

    pub(super) fn finish_binary(
        &mut self,
        operation: VectorBinaryOp,
        result: VirtualRegisterId,
        memory: VectorMemory,
        body: &mut Vec<SelectedInstruction>,
    ) -> Result<VirtualRegisterId, VectorizationError> {
        if let VectorBinaryOp::Difference { operation, .. } = operation {
            let abs_op = if memory.x86 {
                x86::absolute_instruction(operation, memory.wide, self.constraints)
            } else {
                operation.absolute(self.constraints)
            };
            if let Some((kind, key)) = abs_op {
                let magnitude = self.scratch(result, 1)?;
                body.push(self.instruction(kind, key, &[result, magnitude])?);
                return Ok(magnitude);
            }
        }
        Ok(result)
    }

    fn accumulate(
        &mut self,
        memory: VectorMemory,
        accumulator: VirtualRegisterId,
        input: VirtualRegisterId,
        input_is_broadcast: bool,
        multiplier: Option<VirtualRegisterId>,
        pairs: Option<PackedDifferenceOp>,
        out: &mut Vec<SelectedInstruction>,
    ) -> Result<(), VectorizationError> {
        let keys = &self.constraints.keys;
        if memory.x86 {
            let term = if let Some(factor) = multiplier {
                if memory.wide {
                    let product = self.scratch(input, 2)?;
                    out.push(
                        self.instruction(
                            SelectedInstructionKind::PackedMulI32x8Reg,
                            keys.packed_add_f32x8_reg
                                .ok_or(VectorizationError::MalformedLoop)?,
                            &[input, factor, product],
                        )?,
                    );
                    product
                } else {
                    let lhs = if input_is_broadcast {
                        let scratch = self.scratch(input, 1)?;
                        out.push(
                            self.instruction(
                                SelectedInstructionKind::PackedCopy128Reg,
                                keys.packed_copy_128_reg
                                    .ok_or(VectorizationError::MalformedLoop)?,
                                &[input, scratch],
                            )?,
                        );
                        scratch
                    } else {
                        input
                    };
                    let product = self.scratch(lhs, 2)?;
                    out.push(self.instruction(
                        SelectedInstructionKind::PackedSseBinary128Reg {
                            operation:
                                selected_instructions::instructions::SseIntegerOp::MulLowDoublewords,
                        },
                        keys.packed_binary_128_tied_left_reg
                            .ok_or(VectorizationError::MalformedLoop)?,
                        &[lhs, factor, product],
                    )?);
                    product
                }
            } else {
                input
            };
            if memory.wide {
                out.push(
                    self.instruction(
                        SelectedInstructionKind::PackedAddI32x8Reg,
                        keys.packed_add_f32x8_reg
                            .ok_or(VectorizationError::MalformedLoop)?,
                        &[accumulator, term, accumulator],
                    )?,
                );
            } else {
                let next_acc = self.scratch(accumulator, 2)?;
                out.push(
                    self.instruction(
                        SelectedInstructionKind::PackedSseBinary128Reg {
                            operation:
                                selected_instructions::instructions::SseIntegerOp::AddDoublewords,
                        },
                        keys.packed_binary_128_tied_left_reg
                            .ok_or(VectorizationError::MalformedLoop)?,
                        &[accumulator, term, next_acc],
                    )?,
                );
                out.push(
                    self.instruction(
                        SelectedInstructionKind::PackedCopy128Reg,
                        keys.packed_copy_128_reg
                            .ok_or(VectorizationError::MalformedLoop)?,
                        &[next_acc, accumulator],
                    )?,
                );
            }
            return Ok(());
        }
        let instruction = if let Some(op) = pairs {
            self.instruction(
                SelectedInstructionKind::PackedDifferenceReg { op },
                keys.packed_difference_reg
                    .ok_or(VectorizationError::MalformedLoop)?,
                &[input, accumulator, accumulator],
            )?
        } else if let Some(factor) = multiplier {
            // Integer MLA shares the four-register FMA constraint. The
            // destination is also the addend, so no copy is needed.
            self.instruction(
                SelectedInstructionKind::PackedMulAddI32x4Reg,
                keys.packed_fma_f32x4_reg
                    .ok_or(VectorizationError::MalformedLoop)?,
                &[input, factor, accumulator, accumulator],
            )?
        } else {
            self.instruction(
                SelectedInstructionKind::PackedAddU32x4Reg,
                keys.packed_add_u32x4_reg
                    .ok_or(VectorizationError::MalformedLoop)?,
                &[input, accumulator, accumulator],
            )?
        };
        out.push(instruction);
        Ok(())
    }

    pub(super) fn compare(
        &mut self,
        index: VirtualRegisterId,
        limit: LoopLimit,
    ) -> Result<SelectedInstruction, VectorizationError> {
        match limit {
            LoopLimit::Register(bound) => self.instruction(
                SelectedInstructionKind::CompareI64,
                self.constraints.keys.compare_i64,
                &[index, bound],
            ),
            LoopLimit::Constant(value) => self.instruction(
                SelectedInstructionKind::CompareI64Immediate {
                    immediate: IntegerValue::Unsigned(value.into()),
                },
                self.constraints.keys.compare_i64_immediate,
                &[index],
            ),
        }
    }
}

impl GroupLoop<'_> {
    pub(super) fn prepend(
        self,
        function: &mut SelectedFunction,
        constraints: &SelectedSelectionConstraints,
        catalog: &PreparedRegisterConstraintCatalog,
        next_id: &mut u32,
        provenance: SelectedInstructionProvenance,
    ) -> Result<(), VectorizationError> {
        let Some(demand) = Demand::for_loop(&self) else {
            return match self.candidate.output {
                LoopOutput::Reduce(_) => Err(VectorizationError::MalformedLoop),
                LoopOutput::Store { .. } => Ok(()),
            };
        };
        let keys = &constraints.keys;
        let available = |key: Option<RegisterConstraintKey>| {
            key.and_then(|key| catalog.constraint(key))
                .is_some_and(|row| row.operands.len() == 3)
        };
        let pairs = !self.memory.x86
            && available(keys.packed_load128_pair)
            && (demand.reduction.is_some() || available(keys.packed_store128_pair));
        // Widening counts output vectors. Other NEON loops count bytes
        // and x86 SIB addressing scales an element index.
        let lanes = self.candidate.domain.vector_lanes() * if self.memory.wide { 2 } else { 1 };
        let mut step = if !self.memory.x86 && self.candidate.widening {
            1
        } else if self.memory.x86 {
            lanes
        } else {
            16
        };
        let max_vectors = match self.candidate.limit {
            LoopLimit::Constant(end) => end / lanes,
            LoopLimit::Register(_) => u64::MAX,
        };
        let layout = select(demand, max_vectors, pairs);
        if !self.memory.x86 && self.candidate.widening && layout.vectors > 1 {
            // The cleanup remains legal even if the target lacks a high half
            // or the two-vector byte load.
            let missing_high = self.candidate.dag.iter().any(|node| {
                let VecDagNode::Widening(operation) = node else {
                    return false;
                };
                layout.vectors as usize > operation.output_span(self.candidate.domain.elem_size())
                    && operation.half_instruction(constraints, true).is_none()
            });
            if missing_high
                || (layout.vectors == 2
                    && demand.quarter_loads > 0
                    && keys.packed_load_64_zero_extend.is_none())
            {
                return Ok(());
            }
        }
        let mut emit = Emitter {
            function,
            constraints,
            catalog,
            next_id,
            provenance,
        };
        let accumulators = match self.candidate.output {
            LoopOutput::Reduce(sum) => self.prepare_reduction(&mut emit, sum, layout)?,
            LoopOutput::Store { .. } => Vec::new(),
        };
        if layout.vectors == 1 {
            return Ok(());
        }

        let guard = SelectedBlockId(next_block_id(emit.function)?);
        let main = SelectedBlockId(
            guard
                .0
                .checked_add(1)
                .ok_or(VectorizationError::MalformedLoop)?,
        );
        let cleanup = SelectedBlockId(
            guard
                .0
                .checked_add(2)
                .ok_or(VectorizationError::MalformedLoop)?,
        );
        let preheader = emit
            .function
            .block_mut(self.preheader)
            .ok_or(VectorizationError::MalformedLoop)?;
        let origin = preheader.origin;
        let SelectedTerminator::Jump { successor, .. } = &mut preheader.terminator else {
            return Err(VectorizationError::MalformedLoop);
        };
        successor.block = guard;
        let continuation = successor.clone();
        let edge = |block| SelectedSuccessor {
            block,
            ..continuation.clone()
        };
        let mut instructions = Vec::new();
        // With a full Q of byte inputs, count elements so the Q load
        // encodes [base, index] directly. Smaller loops count vectors.
        let element_index = !self.memory.x86
            && self.candidate.widening
            && self.memory.indexed
            && layout.vectors == 4
            && demand.quarter_loads != 0;
        let (bound, extra) = if element_index {
            step = lanes;
            (
                LoopLimit::Register(self.remaining.ok_or(VectorizationError::MalformedLoop)?),
                u64::from(layout.vectors) * lanes - 1,
            )
        } else {
            (self.cutoff, u64::from(layout.vectors - 1) * step)
        };
        // Cutoff is the first invalid start in the chosen induction units. Entry already
        // proved counter < cutoff. For short runtime ranges the wider
        // cutoff may wrap, so test the *remaining distance* first. Only
        // the passing edge can ever use the subtracted cutoff.
        let (group_cutoff, terminator) = match bound {
            LoopLimit::Constant(bound) => {
                let cutoff = LoopLimit::Constant(
                    bound
                        .checked_sub(extra)
                        .ok_or(VectorizationError::MalformedLoop)?,
                );
                instructions.push(emit.compare(self.counter, cutoff)?);
                (
                    cutoff,
                    SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
                        instruction: emit.instruction(
                            SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual,
                            keys.conditional_branch,
                            &[],
                        )?,
                        when_not_less: edge(self.tail),
                        when_less: edge(main),
                    },
                )
            }
            LoopLimit::Register(bound) => {
                let cutoff = emit.scratch(bound, 1)?;
                instructions.push(emit.instruction(
                    SelectedInstructionKind::WrappingSubtractI64Immediate {
                        immediate: IntegerValue::Unsigned(extra.into()),
                    },
                    keys.subtract_i64_immediate,
                    &[bound, cutoff],
                )?);
                let remaining = if !self.memory.x86 && self.candidate.widening {
                    // The preheader biases every base by start and initializes
                    // the vector counter to zero. The bound is already a distance.
                    bound
                } else {
                    let distance = emit.scratch(bound, 2)?;
                    instructions.push(emit.instruction(
                        SelectedInstructionKind::WrappingSubtractI64,
                        keys.subtract_i64,
                        &[bound, self.counter, distance],
                    )?);
                    distance
                };
                instructions.push(emit.compare(remaining, LoopLimit::Constant(extra + 1))?);
                (
                    LoopLimit::Register(cutoff),
                    SelectedTerminator::ConditionalBranchU64LessThan {
                        instruction: emit.instruction(
                            SelectedInstructionKind::ConditionalBranchU64LessThan,
                            keys.conditional_branch,
                            &[],
                        )?,
                        when_less: edge(self.tail),
                        when_not_less: edge(main),
                    },
                )
            }
        };
        emit.function.blocks.push(SelectedBlock {
            id: guard,
            origin,
            instructions,
            terminator,
        });
        let mut body = self.body(&mut emit, layout, element_index, &accumulators)?;
        let next = emit.scratch(self.counter, 1)?;
        body.push(emit.instruction(
            SelectedInstructionKind::WrappingAddI64Immediate {
                offset: layout.vectors as i32 * step as i32,
            },
            keys.add_i64_immediate,
            &[self.counter, next],
        )?);
        body.push(emit.instruction(
            SelectedInstructionKind::CopyI64,
            keys.copy_i64,
            &[next, self.counter],
        )?);
        body.push(emit.compare(self.counter, group_cutoff)?);
        let branch = emit.instruction(
            SelectedInstructionKind::ConditionalBranchU64LessThan,
            keys.conditional_branch,
            &[],
        )?;
        emit.function.blocks.push(SelectedBlock {
            id: main,
            origin,
            instructions: body,
            terminator: SelectedTerminator::ConditionalBranchU64LessThan {
                instruction: branch,
                when_less: edge(main),
                when_not_less: edge(cleanup),
            },
        });
        if let Some((entry, done)) = self.overlap_entry {
            let recovery = emit.recover_index(self.candidate, self.counter, element_index)?;
            return finish_map(
                &mut emit,
                self.candidate,
                recovery,
                lanes * u64::from(layout.vectors),
                cleanup,
                edge(entry),
                edge(done),
                origin,
            );
        }
        // The single-vector backedge already falls through to the exit.
        // Each block can have only one physical fallthrough predecessor.
        let mut cleanup_instructions = Vec::new();
        if element_index {
            cleanup_instructions.push(emit.instruction(
                SelectedInstructionKind::ShiftRightU64Immediate {
                    shift: lanes.trailing_zeros() as u8,
                },
                keys.extend_integer_word,
                &[self.counter, self.counter],
            )?);
        }
        cleanup_instructions.push(emit.compare(self.counter, self.cutoff)?);
        let branch = emit.instruction(
            SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual,
            keys.conditional_branch,
            &[],
        )?;
        emit.function.blocks.push(SelectedBlock {
            id: cleanup,
            origin,
            instructions: cleanup_instructions,
            terminator: SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
                instruction: branch,
                when_less: edge(self.tail),
                when_not_less: edge(self.exit),
            },
        });
        Ok(())
    }

    fn pair_accumulation(&self) -> Option<PackedDifferenceOp> {
        if self.memory.x86 {
            return None;
        }
        match self.candidate.domain.elem_size() {
            1 => Some(PackedDifferenceOp::AccumulatePairsU8x16),
            2 if matches!(
                self.candidate.dag[self.candidate.root],
                VecDagNode::Binary {
                    op: VectorBinaryOp::Difference {
                        signed_term: true,
                        ..
                    },
                    ..
                }
            ) =>
            {
                Some(PackedDifferenceOp::AccumulatePairsI16x8)
            }
            2 => Some(PackedDifferenceOp::AccumulatePairsU16x8),
            _ => None,
        }
    }

    fn prepare_reduction(
        &self,
        emit: &mut Emitter<'_>,
        sum: reduction::Reduction,
        layout: Layout,
    ) -> Result<Vec<VirtualRegisterId>, VectorizationError> {
        use selected_instructions::{PackedIntReduceOp, SelectedInstructionKind as Kind};
        let keys = &emit.constraints.keys;
        let mut accumulators = Vec::with_capacity(layout.vectors as usize);
        let input = self.dag_vregs[self.candidate.root];
        let (zero_kind, zero_key) = if self.memory.wide {
            (
                Kind::PackedMaterializeZero256,
                keys.packed_materialize_zero_256,
            )
        } else if self.memory.x86 {
            (Kind::PackedSseMaterializeZero, keys.packed_materialize_zero)
        } else {
            (Kind::PackedMaterializeZero, keys.packed_materialize_zero)
        };
        for _ in 0..layout.vectors {
            let accumulator = emit.scratch(input, 0)?;
            let zero = emit.instruction(
                zero_kind,
                zero_key.ok_or(VectorizationError::MalformedLoop)?,
                &[accumulator],
            )?;
            emit.function
                .block_mut(self.preheader)
                .ok_or(VectorizationError::MalformedLoop)?
                .instructions
                .push(zero);
            accumulators.push(accumulator);
        }

        // Even when a short range bypasses the grouped loop the preheader
        // dominates this update. Unused accumulators retain the identity.
        let input_is_broadcast = matches!(
            self.candidate.dag[self.candidate.root],
            VecDagNode::Broadcast(_)
        );
        let mut tail_updates = Vec::with_capacity(3);
        emit.accumulate(
            self.memory,
            accumulators[0],
            input,
            input_is_broadcast,
            sum.multiplier.map(|node| self.dag_vregs[node]),
            self.pair_accumulation(),
            &mut tail_updates,
        )?;
        let tail_insts = &mut emit
            .function
            .block_mut(self.tail)
            .ok_or(VectorizationError::MalformedLoop)?
            .instructions;
        for (offset, inst) in tail_updates.into_iter().enumerate() {
            tail_insts.insert(self.tail_update + offset, inst);
        }

        // The byte batch bound applies across all accumulators together.
        // Even their final halfword sum fits before UADDLV widens it.
        let (add, key, horizontal_op) = if self.memory.wide {
            (
                Kind::PackedAddI32x8Reg,
                keys.packed_add_f32x8_reg,
                PackedIntReduceOp::AddI32x4,
            )
        } else if self.memory.x86 {
            (
                Kind::PackedSseBinary128Reg {
                    operation: selected_instructions::instructions::SseIntegerOp::AddDoublewords,
                },
                keys.packed_binary_128_tied_left_reg,
                PackedIntReduceOp::SseAddI32x4,
            )
        } else if self.candidate.domain.elem_size() == 1 {
            (
                Kind::PackedAddI16x8Reg,
                keys.packed_add_i16x8_reg,
                PackedIntReduceOp::WidenAddU16x8,
            )
        } else {
            (
                Kind::PackedAddU32x4Reg,
                keys.packed_add_u32x4_reg,
                PackedIntReduceOp::AddI32x4,
            )
        };
        let mut partials = [accumulators[0]; 4];
        let mut width = accumulators.len();
        partials[..width].copy_from_slice(&accumulators);
        let mut epilogue = Vec::with_capacity(width + 6);
        while width > 1 {
            width /= 2;
            for position in 0..width {
                let result = emit.scratch(input, 2)?;
                epilogue.push(emit.instruction(
                    add,
                    key.ok_or(VectorizationError::MalformedLoop)?,
                    &[partials[position], partials[position + width], result],
                )?);
                partials[position] = result;
            }
        }
        let horizontal = emit.scratch(self.counter, 1)?;
        if self.memory.wide {
            let xmm_class = row(
                emit.catalog,
                keys.packed_load_128
                    .ok_or(VectorizationError::MalformedLoop)?,
            )?
            .operands[1]
                .class;
            let vec128_ty = ScalarType::Integer(
                IntegerType::new(IntegerSign::Unsigned, 128)
                    .map_err(|_| VectorizationError::MalformedLoop)?,
            );
            let extract_key = keys
                .packed_extract_128_of_256_reg
                .ok_or(VectorizationError::MalformedLoop)?;
            let low = push_vreg(
                emit.function,
                xmm_class,
                vec128_ty,
                SelectedInstructionId(*emit.next_id),
                1,
            )?;
            epilogue.push(emit.instruction(
                Kind::PackedExtractLow128Of256Reg,
                extract_key,
                &[partials[0], low],
            )?);
            let high = push_vreg(
                emit.function,
                xmm_class,
                vec128_ty,
                SelectedInstructionId(*emit.next_id),
                1,
            )?;
            epilogue.push(emit.instruction(
                Kind::PackedExtractHigh128Of256Reg,
                extract_key,
                &[partials[0], high],
            )?);
            let sum128 = push_vreg(
                emit.function,
                xmm_class,
                vec128_ty,
                SelectedInstructionId(*emit.next_id),
                2,
            )?;
            epilogue.push(
                emit.instruction(
                    Kind::PackedAddU32x4Reg,
                    keys.packed_add_u32x4_reg
                        .ok_or(VectorizationError::MalformedLoop)?,
                    &[low, high, sum128],
                )?,
            );
            epilogue.push(
                emit.instruction(
                    Kind::PackedReduceIntReg { op: horizontal_op },
                    keys.packed_reduce_int_reg
                        .ok_or(VectorizationError::MalformedLoop)?,
                    &[sum128, horizontal],
                )?,
            );
        } else {
            epilogue.push(
                emit.instruction(
                    Kind::PackedReduceIntReg { op: horizontal_op },
                    keys.packed_reduce_int_reg
                        .ok_or(VectorizationError::MalformedLoop)?,
                    &[partials[0], horizontal],
                )?,
            );
        }
        let total = emit.scratch(self.counter, 2)?;
        epilogue.push(emit.instruction(
            Kind::WrappingAddI64,
            keys.add_i64,
            &[sum.accumulator, horizontal, total],
        )?);
        epilogue.push(emit.instruction(sum.normalize, keys.copy_i64, &[total, sum.accumulator])?);
        emit.function
            .block_mut(self.exit)
            .ok_or(VectorizationError::MalformedLoop)?
            .instructions
            .extend(epilogue);
        Ok(accumulators)
    }

    fn body(
        &self,
        emit: &mut Emitter<'_>,
        layout: Layout,
        element_index: bool,
        accumulators: &[VirtualRegisterId],
    ) -> Result<Vec<SelectedInstruction>, VectorizationError> {
        let width = layout.vectors as usize;
        let mut body = Vec::new();
        let mut transfers = GroupTransfers {
            element_index,
            layout,
            addresses: SmallMap::new(),
        };
        let mut results: Vec<[VirtualRegisterId; 4]> = Vec::with_capacity(self.candidate.dag.len());
        for (position, node) in self.candidate.dag.iter().enumerate() {
            let mut values = [self.dag_vregs[position]; 4];
            match *node {
                VecDagNode::Broadcast(_) => {}
                VecDagNode::Widening(mut operation) => {
                    if self.memory.x86 {
                        let widening::Operation::Extend(extension, input) = operation else {
                            return Err(VectorizationError::MalformedLoop);
                        };
                        let (kind, key) =
                            x86::widen_instruction(extension, self.memory.wide, emit.constraints)
                                .ok_or(VectorizationError::MalformedLoop)?;
                        for (copy, value) in values[..width].iter_mut().enumerate() {
                            *value = emit.scratch(*value, 1)?;
                            body.push(emit.instruction(
                                kind,
                                key,
                                &[results[input][copy], *value],
                            )?);
                        }
                    } else {
                        let span = operation.output_span(self.candidate.domain.elem_size());
                        for (part, slots) in values[..width].chunks_exact_mut(span).enumerate() {
                            let (kind, key) = operation
                                .half_instruction(emit.constraints, part % 2 != 0)
                                .ok_or(VectorizationError::MalformedLoop)?;
                            let inputs = operation.operands();
                            let result = emit.scratch(slots[0], inputs.len() as u16)?;
                            let mut operands = [result; 4];
                            for (operand, &input) in operands.iter_mut().zip(inputs.iter()) {
                                *operand = results[input][part * span];
                            }
                            body.push(emit.instruction(kind, key, &operands[..=inputs.len()])?);
                            slots.fill(result);
                        }
                    }
                }
                VecDagNode::Load {
                    base,
                    place,
                    instruction,
                    lane_bytes,
                } => {
                    let span = if !self.memory.x86 && self.candidate.widening {
                        usize::from(self.candidate.domain.elem_size() / lane_bytes).min(width)
                    } else {
                        1
                    };
                    self.transfer(
                        emit,
                        &mut body,
                        &mut transfers,
                        (base, place, instruction, lane_bytes),
                        &mut values[..width / span],
                        false,
                    )?;
                    // Expand backwards so aliases do not overwrite the next Q.
                    for copy in (0..width).rev() {
                        values[copy] = values[copy / span];
                    }
                }
                VecDagNode::SignExtend { input, shift } => {
                    for (copy, value) in values[..width].iter_mut().enumerate() {
                        let mut source = results[input][copy];
                        for (kind, key) in self.memory.sign_extension(shift, emit.constraints) {
                            *value = emit.scratch(*value, 1)?;
                            body.push(emit.instruction(
                                kind,
                                key.ok_or(VectorizationError::MalformedLoop)?,
                                &[source, *value],
                            )?);
                            source = *value;
                        }
                    }
                }
                VecDagNode::Binary { op, lhs, rhs } => {
                    if self.memory.x86 && x86::is_u8_sad(self.candidate, op) {
                        let (kind, key) = if self.memory.wide {
                            (
                                SelectedInstructionKind::PackedSadU8x32Reg,
                                emit.constraints
                                    .keys
                                    .packed_add_f32x8_reg
                                    .ok_or(VectorizationError::MalformedLoop)?,
                            )
                        } else {
                            (
                                SelectedInstructionKind::PackedSseBinary128Reg {
                                    operation:
                                        selected_instructions::instructions::SseIntegerOp::SadUnsignedBytes,
                                },
                                emit.constraints
                                    .keys
                                    .packed_binary_128_tied_left_reg
                                    .ok_or(VectorizationError::MalformedLoop)?,
                            )
                        };
                        let (left, right, preserve) = if !self.memory.wide {
                            x86::destructive_inputs(
                                self.candidate,
                                self.last_use,
                                position,
                                op,
                                lhs,
                                rhs,
                            )
                        } else {
                            (lhs, rhs, false)
                        };
                        for (copy, value) in values[..width].iter_mut().enumerate() {
                            let mut source = results[left][copy];
                            if preserve {
                                let scratch = emit.scratch(source, 1)?;
                                body.push(
                                    emit.instruction(
                                        SelectedInstructionKind::PackedCopy128Reg,
                                        emit.constraints
                                            .keys
                                            .packed_copy_128_reg
                                            .ok_or(VectorizationError::MalformedLoop)?,
                                        &[source, scratch],
                                    )?,
                                );
                                source = scratch;
                            }
                            *value = emit.scratch(*value, 2)?;
                            body.push(emit.instruction(
                                kind,
                                key,
                                &[source, results[right][copy], *value],
                            )?);
                        }
                        results.push(values);
                        continue;
                    }
                    if self.memory.x86
                        && let VectorBinaryOp::Difference { operation, .. } = op
                        && let Some(((max_kind, max_key), (min_kind, min_key), (sub_kind, sub_key))) =
                            x86::ordered_difference_ops(
                                operation,
                                self.memory.wide,
                                emit.constraints,
                            )
                    {
                        for (copy, value) in values[..width].iter_mut().enumerate() {
                            let vlhs = results[lhs][copy];
                            let vrhs = results[rhs][copy];
                            let max_val = if self.memory.wide {
                                let res = emit.scratch(*value, 2)?;
                                body.push(emit.instruction(
                                    max_kind,
                                    max_key,
                                    &[vlhs, vrhs, res],
                                )?);
                                res
                            } else {
                                let copy_reg = emit.scratch(vlhs, 1)?;
                                body.push(
                                    emit.instruction(
                                        SelectedInstructionKind::PackedCopy128Reg,
                                        emit.constraints
                                            .keys
                                            .packed_copy_128_reg
                                            .ok_or(VectorizationError::MalformedLoop)?,
                                        &[vlhs, copy_reg],
                                    )?,
                                );
                                let res = emit.scratch(*value, 2)?;
                                body.push(emit.instruction(
                                    max_kind,
                                    max_key,
                                    &[copy_reg, vrhs, res],
                                )?);
                                res
                            };
                            let min_val = if self.memory.wide {
                                let res = emit.scratch(*value, 2)?;
                                body.push(emit.instruction(
                                    min_kind,
                                    min_key,
                                    &[vlhs, vrhs, res],
                                )?);
                                res
                            } else {
                                let copy_reg = emit.scratch(vlhs, 1)?;
                                body.push(
                                    emit.instruction(
                                        SelectedInstructionKind::PackedCopy128Reg,
                                        emit.constraints
                                            .keys
                                            .packed_copy_128_reg
                                            .ok_or(VectorizationError::MalformedLoop)?,
                                        &[vlhs, copy_reg],
                                    )?,
                                );
                                let res = emit.scratch(*value, 2)?;
                                body.push(emit.instruction(
                                    min_kind,
                                    min_key,
                                    &[copy_reg, vrhs, res],
                                )?);
                                res
                            };
                            *value = emit.scratch(*value, 2)?;
                            body.push(emit.instruction(
                                sub_kind,
                                sub_key,
                                &[max_val, min_val, *value],
                            )?);
                        }
                        results.push(values);
                        continue;
                    }
                    let (kind, key) = self
                        .memory
                        .binary(op, emit.constraints)
                        .ok_or(VectorizationError::MalformedLoop)?;
                    let (left, right, preserve) =
                        if matches!(kind, SelectedInstructionKind::PackedSseBinary128Reg { .. }) {
                            x86::destructive_inputs(
                                self.candidate,
                                self.last_use,
                                position,
                                op,
                                lhs,
                                rhs,
                            )
                        } else {
                            (lhs, rhs, false)
                        };
                    for (copy, value) in values[..width].iter_mut().enumerate() {
                        let mut source = results[left][copy];
                        if preserve {
                            let scratch = emit.scratch(source, 1)?;
                            body.push(
                                emit.instruction(
                                    SelectedInstructionKind::PackedCopy128Reg,
                                    emit.constraints
                                        .keys
                                        .packed_copy_128_reg
                                        .ok_or(VectorizationError::MalformedLoop)?,
                                    &[source, scratch],
                                )?,
                            );
                            source = scratch;
                        }
                        *value = emit.scratch(*value, 2)?;
                        body.push(emit.instruction(
                            kind,
                            key,
                            &[source, results[right][copy], *value],
                        )?);
                        *value = emit.finish_binary(op, *value, self.memory, &mut body)?;
                    }
                }
            }
            results.push(values);
        }
        let root = self.candidate.root;
        match self.candidate.output {
            LoopOutput::Store {
                base,
                place,
                instruction,
            } => self.transfer(
                emit,
                &mut body,
                &mut transfers,
                (base, place, instruction, self.candidate.domain.elem_size()),
                &mut results[root][..width],
                true,
            )?,
            LoopOutput::Reduce(sum) => {
                let input_is_broadcast =
                    matches!(self.candidate.dag[root], VecDagNode::Broadcast(_));
                for (copy, &accumulator) in accumulators.iter().enumerate() {
                    emit.accumulate(
                        self.memory,
                        accumulator,
                        results[root][copy],
                        input_is_broadcast,
                        sum.multiplier.map(|node| results[node][copy]),
                        self.pair_accumulation(),
                        &mut body,
                    )?;
                }
            }
        }
        Ok(body)
    }

    fn transfer(
        &self,
        emit: &mut Emitter<'_>,
        body: &mut Vec<SelectedInstruction>,
        transfers: &mut GroupTransfers,
        (base, place, original, lane_bytes): (
            BasePointerSource,
            PlaceId,
            SelectedInstructionId,
            u8,
        ),
        values: &mut [VirtualRegisterId],
        store: bool,
    ) -> Result<(), VectorizationError> {
        let keys = &emit.constraints.keys;
        let base_register = *self
            .bases
            .get(&(base, lane_bytes))
            .ok_or(VectorizationError::MalformedLoop)?;
        if self.memory.x86 {
            let scale = lane_bytes;
            let lanes =
                self.candidate.domain.vector_lanes() as u32 * if self.memory.wide { 2 } else { 1 };
            let byte_count = u32::from(lane_bytes) * lanes;
            let displacement = self
                .place_index
                .access(emit.function, original)
                .map_or(0, |access| access.byte_offset);
            for (position, value) in values.iter_mut().enumerate() {
                let delta = position as u32 * byte_count;
                let byte_offset = base.sib_displacement() + delta as i32;
                use SelectedInstructionKind as Kind;
                let (kind, key) = match (byte_count, store) {
                    (4, false) => (
                        Kind::PackedLoad32ScaledIndexed { byte_offset, scale },
                        keys.packed_load32_indexed
                            .ok_or(VectorizationError::MalformedLoop)?,
                    ),
                    (8, false) => (
                        Kind::PackedLoad64ZeroExtendIndexed { byte_offset, scale },
                        keys.packed_load64_zero_extend_indexed
                            .ok_or(VectorizationError::MalformedLoop)?,
                    ),
                    (16, false) => (
                        Kind::PackedLoad128Indexed { byte_offset, scale },
                        keys.packed_load32_indexed
                            .ok_or(VectorizationError::MalformedLoop)?,
                    ),
                    (16, true) => (
                        Kind::PackedStore128Indexed { byte_offset, scale },
                        keys.packed_store32_indexed
                            .ok_or(VectorizationError::MalformedLoop)?,
                    ),
                    (32, false) => (
                        Kind::PackedLoad256Indexed { byte_offset, scale },
                        self.memory.load,
                    ),
                    (32, true) => (
                        Kind::PackedStore256Indexed { byte_offset, scale },
                        self.memory.store,
                    ),
                    _ => return Err(VectorizationError::MalformedLoop),
                };
                if !store {
                    *value = emit.scratch(*value, 2)?;
                }
                let instruction =
                    emit.instruction(kind, key, &[base_register, self.counter, *value])?;
                emit.function.memory_accesses.push(SelectedMemoryAccess {
                    instruction: instruction.id,
                    origin: SelectedMemoryAccessOrigin::Operation(self.candidate.owner_op),
                    place,
                    byte_offset: displacement
                        .checked_add(delta)
                        .ok_or(VectorizationError::MalformedLoop)?,
                    byte_count,
                    role: if store {
                        SelectedMemoryAccessRole::WritePlace
                    } else {
                        SelectedMemoryAccessRole::ReadPlace
                    },
                });
                body.push(instruction);
            }
            return Ok(());
        }
        let group_bytes = u32::from(lane_bytes) * self.candidate.domain.vector_lanes() as u32;
        let layout = transfers.layout;
        let element_index = transfers.element_index;
        let indexed_load = element_index && lane_bytes == 1 && !store;
        let address = if indexed_load {
            base_register
        } else if let Some(&address) = transfers.addresses.get(&base_register) {
            address
        } else {
            let address = emit.scratch(self.counter, 2)?;
            body.push(emit.instruction(
                if self.candidate.widening {
                    SelectedInstructionKind::AddShiftedLeftI64 {
                        shift: if element_index {
                            lane_bytes.trailing_zeros()
                        } else {
                            group_bytes.trailing_zeros()
                        } as u8,
                    }
                } else {
                    SelectedInstructionKind::WrappingAddI64
                },
                keys.add_i64,
                &[base_register, self.counter, address],
            )?);
            if self.candidate.widening {
                transfers.addresses.insert(base_register, address);
            }
            address
        };
        let paired = layout.paired && values.len() >= 2;
        let count = if paired { 2 } else { 1 };
        let bytes = (layout.vectors * group_bytes).min(16);
        let displacement = self
            .place_index
            .access(emit.function, original)
            .map_or(0, |access| access.byte_offset);
        for (chunk, registers) in values.chunks_exact_mut(count).enumerate() {
            let byte_offset = (chunk * count * 16) as u32;
            let (kind, key) = match (store, paired) {
                (false, false) if indexed_load => (
                    SelectedInstructionKind::PackedLoad128Indexed {
                        byte_offset: 0,
                        scale: 1,
                    },
                    Some(self.memory.load),
                ),
                (false, false) if bytes == 8 => (
                    SelectedInstructionKind::PackedLoad64ZeroExtend { byte_offset },
                    keys.packed_load_64_zero_extend,
                ),
                (false, false) => (
                    SelectedInstructionKind::PackedLoad128 { byte_offset },
                    keys.packed_load_128,
                ),
                (true, false) => (
                    SelectedInstructionKind::PackedStore128 { byte_offset },
                    keys.packed_store_128,
                ),
                (false, true) => (
                    SelectedInstructionKind::PackedLoad128Pair { byte_offset },
                    keys.packed_load128_pair,
                ),
                (true, true) => (
                    SelectedInstructionKind::PackedStore128Pair {
                        byte_offset,
                        streaming: false,
                    },
                    keys.packed_store128_pair,
                ),
            };
            let mut operands = [address; 3];
            let first_value = 1 + usize::from(indexed_load);
            if indexed_load {
                operands[1] = self.counter;
            }
            for (position, register) in registers.iter_mut().enumerate() {
                if !store {
                    *register = emit.scratch(*register, (position + first_value) as u16)?;
                }
                operands[position + first_value] = *register;
            }
            let instruction = emit.instruction(
                kind,
                key.ok_or(VectorizationError::MalformedLoop)?,
                &operands[..count + first_value],
            )?;
            emit.function.memory_accesses.push(SelectedMemoryAccess {
                instruction: instruction.id,
                origin: SelectedMemoryAccessOrigin::Operation(self.candidate.owner_op),
                place,
                byte_offset: displacement
                    .checked_add(byte_offset)
                    .ok_or(VectorizationError::MalformedLoop)?,
                byte_count: count as u32 * bytes,
                role: if store {
                    SelectedMemoryAccessRole::WritePlace
                } else {
                    SelectedMemoryAccessRole::ReadPlace
                },
            });
            body.push(instruction);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod score_tests {
    use super::*;

    #[test]
    fn score_twice_saturates_and_select_short_circuits_below_two_vectors() {
        let saturated = Score {
            cycles_q4: u32::MAX - 1,
            instructions: (u32::MAX / 2) + 10,
        }
        .twice();
        assert_eq!(
            saturated,
            Score {
                cycles_q4: u32::MAX,
                instructions: u32::MAX,
            }
        );
        let demand = Demand {
            x86: false,
            wide: false,
            profile: &SimdProfile::APPLE_M4,
            loads: 1,
            half_loads: 0,
            quarter_loads: 0,
            shared_extensions: 0,
            reused_addresses: 0,
            arithmetic: 1,
            arithmetic_q4: 1,
            reduction: None,
            invariant_vectors: 0,
            peak_vectors: 1,
            live_gprs: 4,
            register_cutoff: false,
        };
        assert_eq!(
            select(demand, 0, true),
            Layout {
                vectors: 1,
                paired: false
            }
        );
        assert_eq!(
            select(demand, 1, true),
            Layout {
                vectors: 1,
                paired: false
            }
        );
    }

    #[test]
    fn vectorize_rejects_non_contiguous_ids_without_mutation_and_keeps_overlap_edges_valid() {
        use super::super::tests::{TestLoopKind, build_loop_fixture};
        use std::collections::BTreeSet;
        use target::NativeTarget;

        // 1. Non-contiguous block IDs (gap before exit block) must fail closed
        //    without mutating the function or colliding with existing block IDs.
        let (mut sparse, structural, constraints, catalog) =
            build_loop_fixture(NativeTarget::macos_arm64(), TestLoopKind::F32Add);
        let exit_index = sparse.blocks.len() - 1;
        let old_exit = sparse.blocks[exit_index].id;
        let new_exit = SelectedBlockId(old_exit.0 + 1);
        sparse.blocks[exit_index].id = new_exit;
        for block in &mut sparse.blocks {
            for edge in selected_instructions::terminator_successors_mut(&mut block.terminator) {
                if edge.block == old_exit {
                    edge.block = new_exit;
                }
            }
        }
        let snapshot = sparse.clone();
        let err = vectorize_scalar_loops(
            &mut sparse,
            Some(&structural),
            LoopPass::Selection {
                allow_vector128_copy: true,
                isa: LoopIsa::Neon,
            },
            NativeTarget::macos_arm64(),
            &constraints,
            &catalog,
        );
        assert!(matches!(err, Err(VectorizationError::MalformedLoop)));
        assert_eq!(sparse, snapshot);

        // 2. Canonical dense F32Add loop exercises `transform_loop` + `GroupLoop` + `finish_map`
        //    while preserving unique dense IDs and resolving every successor edge.
        let (mut function, structural, constraints, catalog) =
            build_loop_fixture(NativeTarget::macos_arm64(), TestLoopKind::F32Add);
        let original_block_count = function.blocks.len();
        vectorize_scalar_loops(
            &mut function,
            Some(&structural),
            LoopPass::Selection {
                allow_vector128_copy: true,
                isa: LoopIsa::Neon,
            },
            NativeTarget::macos_arm64(),
            &constraints,
            &catalog,
        )
        .expect("canonical F32Add vectorization should succeed");

        assert!(function.blocks.len() > original_block_count);
        let mut block_ids = BTreeSet::new();
        for (index, block) in function.blocks.iter().enumerate() {
            assert_eq!(block.id.0 as usize, index);
            assert!(block_ids.insert(block.id));
        }
        let mut vreg_ids = BTreeSet::new();
        for (index, register) in function.virtual_registers.iter().enumerate() {
            assert_eq!(register.id.0 as usize, index);
            assert!(vreg_ids.insert(register.id));
        }
        for block in &function.blocks {
            for edge in terminator_successors(&block.terminator) {
                assert!(
                    function.block(edge.block).is_some(),
                    "block {:?} has dangling successor {:?}",
                    block.id,
                    edge.block
                );
            }
        }
    }
}
