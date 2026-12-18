//! Select a steady-state cover of unit-stride vector iterations. A map
//! carries only the byte counter. A sum also carries one independent vector
//! accumulator per copy. The original one-vector body handles cleanup,
//! including for nonzero starts.
//!
//! One state covers one vector. At each doubling, compare two repeats of
//! the best smaller body with a single wider body, using either individual
//! Q transfers or pairs. A pair saves a decode slot but still transfers two
//! Q registers. The same register budget and spill prices govern SIMD DAG
//! extraction in the selected rewrite stage.

use super::*;
use crate::simd_cost::{OpCost, RegisterBudget};
use selected_instructions::PackedDifferenceOp;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Layout {
    vectors: u32,
    paired: bool,
}

#[derive(Debug, Clone, Copy)]
struct Demand {
    loads: u32,
    arithmetic: u32,
    arithmetic_q4: u32,
    reduction: Option<OpCost>,
    broadcasts: u16,
    peak_vectors: u16,
    live_gprs: u16,
    register_cutoff: bool,
}

impl Demand {
    fn for_loop(group: &GroupLoop<'_>) -> Option<Self> {
        let candidate = group.candidate;
        if !matches!(
            candidate.domain,
            ElementDomain::Int {
                elem_size: 1 | 2 | 4
            }
        ) {
            return None;
        }
        // Last uses, not total DAG size, determine simultaneous results.
        // The emitter visits every copy of a node before its consumers.
        let mut last_use = vec![0; candidate.dag.len()];
        let mut demand = Self {
            loads: 0,
            arithmetic: 0,
            arithmetic_q4: 0,
            reduction: None,
            broadcasts: 0,
            peak_vectors: 0,
            // Count distinct bases, the byte counter, single-vector step,
            // and any original bound or materialized single-vector cutoff.
            live_gprs: u16::try_from(group.bases.entries.len()).ok()?.checked_add(
                2 + u16::from(matches!(candidate.limit, LoopLimit::Register(_)))
                    + u16::from(matches!(group.cutoff, LoopLimit::Register(_))),
            )?,
            register_cutoff: matches!(group.cutoff, LoopLimit::Register(_)),
        };
        for (position, node) in candidate.dag.iter().enumerate() {
            match *node {
                VecDagNode::Load { .. } => {
                    demand.loads += 1;
                }
                VecDagNode::Broadcast(source) => {
                    demand.broadcasts = demand.broadcasts.saturating_add(1);
                    if matches!(source, UniformInteger::Register(_)) {
                        demand.live_gprs = demand.live_gprs.saturating_add(1);
                    }
                }
                VecDagNode::Binary { op, lhs, rhs } => {
                    last_use[lhs] = position;
                    last_use[rhs] = position;
                    let cost = match op {
                        VectorBinaryOp::MulI16x8 | VectorBinaryOp::MulI32x4 => {
                            OpCost::M4_VECTOR_MUL
                        }
                        VectorBinaryOp::Difference { operation, .. } => {
                            if matches!(
                                operation,
                                absolute_difference::Operation::WrappedHalfwords
                                    | absolute_difference::Operation::WrappedWords
                            ) {
                                demand.arithmetic += 1;
                                demand.arithmetic_q4 +=
                                    u32::from(OpCost::M4_VECTOR_ALU.recip_throughput_q4);
                            }
                            OpCost::M4_VECTOR_ALU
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
                        | VectorBinaryOp::BitXorU32x4 => OpCost::M4_VECTOR_ALU,
                        _ => return None,
                    };
                    demand.arithmetic += 1;
                    demand.arithmetic_q4 += u32::from(cost.recip_throughput_q4);
                }
                _ => return None,
            }
        }
        if let LoopOutput::Reduce(sum) = candidate.output {
            let operation = if let Some(multiplier) = sum.multiplier {
                last_use[multiplier] = candidate.dag.len();
                OpCost::M4_VECTOR_MLA
            } else {
                OpCost::M4_VECTOR_ALU
            };
            demand.reduction = Some(operation);
            demand.arithmetic += 1;
            demand.arithmetic_q4 += u32::from(operation.recip_throughput_q4);
            // The seed survives the loop until the vector exit.
            demand.live_gprs = demand.live_gprs.saturating_add(1);
        }
        if demand.arithmetic == 0 || demand.loads == 0 {
            return None;
        }
        last_use[candidate.root] = candidate.dag.len();
        let mut live = 0u16;
        for (position, node) in candidate.dag.iter().enumerate() {
            if matches!(node, VecDagNode::Broadcast(_)) {
                continue;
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
            if last_use[position] > position {
                live = live.checked_add(1)?;
            }
            demand.peak_vectors = demand.peak_vectors.max(live);
        }
        Some(demand)
    }

    fn cost(self, layout: Layout) -> Score {
        let width = layout.vectors;
        let loads = self.loads * width;
        let stores = u32::from(self.reduction.is_none());
        let transfers = loads + stores * width;
        let addresses = if width == 1 { 0 } else { self.loads + stores };
        let memory_instructions = transfers / if layout.paired { 2 } else { 1 };
        let instructions = memory_instructions + self.arithmetic * width + addresses + 3;
        // M4 P-core, quarter cycles. Up to three loads, two stores,
        // four combined 16-byte transfers, ten decoded operations per cycle.
        // Each accumulator recurs once per group. Doubling the width
        // doubles the issue demand but leaves that dependency length fixed.
        let pressure_q4 = (loads * 4)
            .div_ceil(3)
            .max(stores * width * 2)
            .max(transfers)
            .max(self.arithmetic_q4 * width)
            .max((instructions * 4).div_ceil(10));
        // Grouped accesses share one address scratch. A register cutoff
        // also needs a second, group-sized limit across the backedge.
        let gprs = self.live_gprs.saturating_add(if width > 1 {
            1 + u16::from(self.register_cutoff)
        } else {
            0
        });
        let vectors = self
            .peak_vectors
            .saturating_add(u16::from(self.reduction.is_some()))
            .saturating_mul(width as u16)
            .saturating_add(self.broadcasts);
        let recurrence_q4 = self.reduction.map_or(4, |operation| operation.latency * 4);
        Score {
            cycles_q4: RegisterBudget::M4.bottleneck_q4(recurrence_q4, pressure_q4, gprs, vectors),
            instructions,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Score {
    cycles_q4: u32,
    instructions: u32,
}

impl Score {
    fn twice(self) -> Self {
        Self {
            cycles_q4: self.cycles_q4 * 2,
            instructions: self.instructions * 2,
        }
    }
}

fn select(demand: Demand, max_vectors: u64, pairs: bool) -> Layout {
    let mut best = Layout {
        vectors: 1,
        paired: false,
    };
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

pub(super) struct GroupLoop<'a> {
    pub(super) candidate: &'a VectorizableLoop,
    pub(super) bases: &'a SmallMap<BasePointerSource, VirtualRegisterId>,
    pub(super) dag_vregs: &'a [VirtualRegisterId],
    pub(super) place_index: &'a MemoryPlaceIndex,
    pub(super) counter: VirtualRegisterId,
    pub(super) cutoff: LoopLimit,
    pub(super) preheader: SelectedBlockId,
    pub(super) tail: SelectedBlockId,
    pub(super) tail_update: usize,
    pub(super) exit: SelectedBlockId,
}

pub(super) struct Emitter<'a> {
    pub(super) function: &'a mut SelectedFunction,
    pub(super) constraints: &'a SelectedSelectionConstraints,
    pub(super) catalog: &'a PreparedRegisterConstraintCatalog,
    pub(super) next_id: &'a mut u32,
    pub(super) provenance: SelectedInstructionProvenance,
}

impl Emitter<'_> {
    pub(super) fn scratch(
        &mut self,
        like: VirtualRegisterId,
        operand: u16,
    ) -> Result<VirtualRegisterId, VectorizationError> {
        let template = &self.function.virtual_registers[like.0 as usize];
        push_vreg(
            self.function,
            template.class,
            template.scalar_type,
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
        body: &mut Vec<SelectedInstruction>,
    ) -> Result<VirtualRegisterId, VectorizationError> {
        if let VectorBinaryOp::Difference { operation, .. } = operation
            && let Some((kind, key)) = operation.absolute(self.constraints)
        {
            let magnitude = self.scratch(result, 1)?;
            body.push(self.instruction(kind, key, &[result, magnitude])?);
            return Ok(magnitude);
        }
        Ok(result)
    }

    fn accumulate(
        &mut self,
        accumulator: VirtualRegisterId,
        input: VirtualRegisterId,
        multiplier: Option<VirtualRegisterId>,
        pairs: Option<PackedDifferenceOp>,
    ) -> Result<SelectedInstruction, VectorizationError> {
        let keys = &self.constraints.keys;
        if let Some(op) = pairs {
            self.instruction(
                SelectedInstructionKind::PackedDifferenceReg { op },
                keys.packed_difference_reg
                    .ok_or(VectorizationError::MalformedLoop)?,
                &[input, accumulator, accumulator],
            )
        } else if let Some(factor) = multiplier {
            // Integer MLA shares the four-register FMA constraint. The
            // destination is also the addend, so no copy is needed.
            self.instruction(
                SelectedInstructionKind::PackedMulAddI32x4Reg,
                keys.packed_fma_f32x4_reg
                    .ok_or(VectorizationError::MalformedLoop)?,
                &[input, factor, accumulator, accumulator],
            )
        } else {
            self.instruction(
                SelectedInstructionKind::PackedAddU32x4Reg,
                keys.packed_add_u32x4_reg
                    .ok_or(VectorizationError::MalformedLoop)?,
                &[input, accumulator, accumulator],
            )
        }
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
        let pairs = available(keys.packed_load128_pair)
            && (demand.reduction.is_some() || available(keys.packed_store128_pair));
        let max_vectors = match self.candidate.limit {
            LoopLimit::Constant(end) => end / self.candidate.domain.vector_lanes(),
            LoopLimit::Register(_) => u64::MAX,
        };
        let layout = select(demand, max_vectors, pairs);
        #[cfg(test)]
        eprintln!(
            "NEON {:?} {:?} {demand:?} => {layout:?} {:?}",
            self.candidate.domain,
            self.candidate.limit,
            demand.cost(layout)
        );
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

        let guard = SelectedBlockId(
            emit.function
                .blocks
                .len()
                .try_into()
                .map_err(|_| VectorizationError::MalformedLoop)?,
        );
        let main = SelectedBlockId(guard.0 + 1);
        let cleanup = SelectedBlockId(guard.0 + 2);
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
        let extra = u64::from(layout.vectors - 1) * 16;
        // cutoff = (end - lanes + 1) * element_bytes. Entry already
        // proved counter < cutoff. For short runtime ranges the wider
        // cutoff may wrap, so test the *remaining distance* first. Only
        // the passing edge can ever use the subtracted cutoff.
        let (group_cutoff, terminator) = match self.cutoff {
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
                let remaining = emit.scratch(bound, 2)?;
                instructions.push(emit.instruction(
                    SelectedInstructionKind::WrappingSubtractI64,
                    keys.subtract_i64,
                    &[bound, self.counter, remaining],
                )?);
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
        let mut body = self.body(&mut emit, layout, &accumulators)?;
        let next = emit.scratch(self.counter, 1)?;
        body.push(emit.instruction(
            SelectedInstructionKind::WrappingAddI64Immediate {
                offset: layout.vectors as i32 * 16,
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
        // The single-vector backedge already falls through to the exit.
        // Each block can have only one physical fallthrough predecessor.
        let compare = emit.compare(self.counter, self.cutoff)?;
        let branch = emit.instruction(
            SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual,
            keys.conditional_branch,
            &[],
        )?;
        emit.function.blocks.push(SelectedBlock {
            id: cleanup,
            origin,
            instructions: vec![compare],
            terminator: SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
                instruction: branch,
                when_less: edge(self.tail),
                when_not_less: edge(self.exit),
            },
        });
        Ok(())
    }

    fn pair_accumulation(&self) -> Option<PackedDifferenceOp> {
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
        for _ in 0..layout.vectors {
            let accumulator = emit.scratch(input, 0)?;
            let zero = emit.instruction(
                Kind::PackedMaterializeZero,
                keys.packed_materialize_zero
                    .ok_or(VectorizationError::MalformedLoop)?,
                &[accumulator],
            )?;
            emit.function.blocks[self.preheader.0 as usize]
                .instructions
                .push(zero);
            accumulators.push(accumulator);
        }

        // Even when a short range bypasses the grouped loop the preheader
        // dominates this update. Unused accumulators retain the identity.
        let update = emit.accumulate(
            accumulators[0],
            input,
            sum.multiplier.map(|node| self.dag_vregs[node]),
            self.pair_accumulation(),
        )?;
        emit.function.blocks[self.tail.0 as usize]
            .instructions
            .insert(self.tail_update, update);

        // The byte batch bound applies across all accumulators together.
        // Even their final halfword sum fits before UADDLV widens it.
        let (add, key, horizontal_op) = if self.candidate.domain.elem_size() == 1 {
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
        let mut epilogue = Vec::with_capacity(width + 2);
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
        epilogue.push(
            emit.instruction(
                Kind::PackedReduceIntReg { op: horizontal_op },
                keys.packed_reduce_int_reg
                    .ok_or(VectorizationError::MalformedLoop)?,
                &[partials[0], horizontal],
            )?,
        );
        let total = emit.scratch(self.counter, 2)?;
        epilogue.push(emit.instruction(
            Kind::WrappingAddI64,
            keys.add_i64,
            &[sum.accumulator, horizontal, total],
        )?);
        epilogue.push(emit.instruction(sum.normalize, keys.copy_i64, &[total, sum.accumulator])?);
        emit.function.blocks[self.exit.0 as usize]
            .instructions
            .extend(epilogue);
        Ok(accumulators)
    }

    fn body(
        &self,
        emit: &mut Emitter<'_>,
        layout: Layout,
        accumulators: &[VirtualRegisterId],
    ) -> Result<Vec<SelectedInstruction>, VectorizationError> {
        let width = layout.vectors as usize;
        let mut body = Vec::new();
        let mut results: Vec<[VirtualRegisterId; 4]> = Vec::with_capacity(self.candidate.dag.len());
        for (position, node) in self.candidate.dag.iter().enumerate() {
            let mut values = [self.dag_vregs[position]; 4];
            match *node {
                VecDagNode::Broadcast(_) => {}
                VecDagNode::Load {
                    base,
                    place,
                    instruction,
                } => {
                    self.transfer(
                        emit,
                        &mut body,
                        layout,
                        (base, place, instruction),
                        &mut values[..width],
                        false,
                    )?;
                }
                VecDagNode::Binary { op, lhs, rhs } => {
                    let (kind, key) = op
                        .kind_and_key(emit.constraints)
                        .ok_or(VectorizationError::MalformedLoop)?;
                    for (copy, value) in values[..width].iter_mut().enumerate() {
                        *value = emit.scratch(*value, 2)?;
                        body.push(emit.instruction(
                            kind,
                            key,
                            &[results[lhs][copy], results[rhs][copy], *value],
                        )?);
                        *value = emit.finish_binary(op, *value, &mut body)?;
                    }
                }
                _ => return Err(VectorizationError::MalformedLoop),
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
                layout,
                (base, place, instruction),
                &mut results[root][..width],
                true,
            )?,
            LoopOutput::Reduce(sum) => {
                for (copy, &accumulator) in accumulators.iter().enumerate() {
                    body.push(emit.accumulate(
                        accumulator,
                        results[root][copy],
                        sum.multiplier.map(|node| results[node][copy]),
                        self.pair_accumulation(),
                    )?);
                }
            }
        }
        Ok(body)
    }

    fn transfer(
        &self,
        emit: &mut Emitter<'_>,
        body: &mut Vec<SelectedInstruction>,
        layout: Layout,
        (base, place, original): (BasePointerSource, PlaceId, SelectedInstructionId),
        values: &mut [VirtualRegisterId],
        store: bool,
    ) -> Result<(), VectorizationError> {
        let keys = &emit.constraints.keys;
        let base_register = *self
            .bases
            .get(&base)
            .ok_or(VectorizationError::MalformedLoop)?;
        let address = emit.scratch(self.counter, 2)?;
        body.push(emit.instruction(
            SelectedInstructionKind::WrappingAddI64,
            keys.add_i64,
            &[base_register, self.counter, address],
        )?);
        let count = if layout.paired { 2 } else { 1 };
        let displacement = self
            .place_index
            .access(emit.function, original)
            .map_or(0, |access| access.byte_offset);
        for (chunk, registers) in values.chunks_exact_mut(count).enumerate() {
            let byte_offset = (chunk * count * 16) as u32;
            let (kind, key) = match (store, layout.paired) {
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
            for (position, register) in registers.iter_mut().enumerate() {
                if !store {
                    *register = emit.scratch(*register, position as u16 + 1)?;
                }
                operands[position + 1] = *register;
            }
            let instruction = emit.instruction(
                kind,
                key.ok_or(VectorizationError::MalformedLoop)?,
                &operands[..=count],
            )?;
            emit.function.memory_accesses.push(SelectedMemoryAccess {
                instruction: instruction.id,
                origin: SelectedMemoryAccessOrigin::Operation(self.candidate.owner_op),
                place,
                byte_offset: displacement
                    .checked_add(byte_offset)
                    .ok_or(VectorizationError::MalformedLoop)?,
                byte_count: count as u32 * 16,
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
