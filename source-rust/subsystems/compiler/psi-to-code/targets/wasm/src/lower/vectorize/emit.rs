// Support scheduler and emitter in `vectorize` that turns a recognized
// `CountedLoop` expression DAG into a guarded, unrolled Wasm SIMD128 prefix.

use super::{Array, CountedLoop, LoopTarget, Node, PairwiseKind, Uniform, Widening};
use crate::wasm::codec::{BlockType, Instruction, Instruction::*, ValType};
use crate::wasm::simd::*;
use selected_instruction_analyses::simd_cost::WasmSimd128;
use semantic_vocabulary::IntegerSign;

enum Step {
    Compute(usize),
    Reuse(usize),
    Broadcast(usize),
}

pub(super) struct Schedule {
    order: Vec<Step>, // Stack-machine evaluation order computed once and replayed per unrolled copy.
    reused: Vec<bool>, // Marks nodes referenced more than once so we tee them into a v128 local.
    reused_count: u16,
    broadcasts: Vec<Uniform>, // Loop-invariant scalars splatted once before the vector loops.
    capacity: u64, // Tightest safe element bound across all participating arrays and constant limit.
    lanes: u32,    // Elements per 128-bit vector (`16 / lane_bytes`).
    width: u32, // Unroll factor from `WasmSimd128::group_width`; >1 emits unrolled + 1-vector cleanup.
    needs_s2: bool, // True when any load/store needs `elem_index << 1`.
    needs_s4: bool, // True when any load/store needs `elem_index << 2`.
    has_abs_diff: bool,
    has_widening_load: bool,
}

impl CountedLoop {
    pub(super) fn schedule(&self) -> Option<Schedule> {
        let nodes = &self.expression.nodes;
        if self.expression.lane_bytes == 0 {
            return None;
        }
        let mut scheduled = vec![false; nodes.len()];
        let mut scheduled_count = 0usize;
        let mut reused = vec![false; nodes.len()];
        let mut reused_count = 0u16;
        let mut order = Vec::with_capacity(nodes.len());
        let mut pending = Vec::with_capacity(nodes.len().saturating_mul(2));
        pending.push((self.root, false));
        let mut capacity = match self.target {
            LoopTarget::Map { output } => output.count,
            LoopTarget::Reduction { .. } => u64::MAX,
        };
        let mut broadcasts = Vec::new();
        let mut demand = WasmSimd128::default();
        let mut depth = 0u16;
        let mut has_abs_diff = false;
        let mut has_widening_load = false;
        let mut needs_s2 = false;
        let mut needs_s4 = false;
        if let LoopTarget::Map { output } = self.target {
            match output.stride {
                2 => needs_s2 = true,
                4 => needs_s4 = true,
                _ => {}
            }
        }
        while let Some((index, ready)) = pending.pop() {
            let node = nodes[index];
            if !ready {
                if let Node::Broadcast(source) = node {
                    if !std::mem::replace(&mut scheduled[index], true) {
                        scheduled_count += 1;
                    }
                    let slot = match broadcasts.iter().position(|&item| item == source) {
                        Some(slot) => slot,
                        None => {
                            let slot = broadcasts.len();
                            broadcasts.push(source);
                            demand.broadcasts += 1;
                            slot
                        }
                    };
                    order.push(Step::Broadcast(slot));
                    depth += 1;
                    demand.peak_vectors = demand.peak_vectors.max(depth);
                    continue;
                }
                if std::mem::replace(&mut scheduled[index], true) {
                    // The expression is acyclic. Its first use has already
                    // computed this value, even for a shared subtree.
                    if !std::mem::replace(&mut reused[index], true) {
                        reused_count += 1;
                    }
                    order.push(Step::Reuse(index));
                    depth += 1;
                    demand.peak_vectors = demand.peak_vectors.max(depth);
                    continue;
                }
                scheduled_count += 1;
                pending.push((index, true));
                match node {
                    Node::Binary(_, left, right) | Node::AbsDiff(_, _, left, right) => {
                        pending.push((right, false));
                        pending.push((left, false));
                    }
                    Node::Shift(_, operand, _)
                    | Node::SignExtendHalf(operand)
                    | Node::Abs(_, operand)
                    | Node::PairwiseSum(_, operand) => pending.push((operand, false)),
                    Node::Load { .. } | Node::Broadcast(_) => {}
                }
                continue;
            }
            order.push(Step::Compute(index));
            match node {
                Node::Load {
                    array,
                    offset,
                    widening,
                } => {
                    if let LoopTarget::Map { output } = self.target
                        && array.base == output.base
                        && array.offset < output.end()
                        && output.offset < array.end()
                    {
                        // In-place `output[i] = ... op output[i]` has no cross-lane
                        // dependence; partial or shifted overlap stays scalar.
                        if array != output || offset.is_some() {
                            return None;
                        }
                    }
                    match array.stride {
                        2 => needs_s2 = true,
                        4 => needs_s4 = true,
                        _ => {}
                    }
                    demand.loads += 1;
                    if widening != Widening::None {
                        has_widening_load = true;
                        demand.other_arithmetic += 1;
                    }
                    capacity = capacity.min(array.count);
                    depth += 1;
                }
                Node::Broadcast(_) => {
                    unreachable!("broadcasts are emitted directly as Step::Broadcast")
                }
                Node::Binary(opcode, ..) => {
                    depth -= 1;
                    if matches!(opcode, SUBOP_I32X4_MUL | SUBOP_I16X8_MUL | SUBOP_F32X4_MUL) {
                        demand.multiplies += 1;
                    } else {
                        demand.other_arithmetic += 1;
                    }
                }
                Node::Shift(..) | Node::Abs(..) => demand.other_arithmetic += 1,
                Node::SignExtendHalf(_) => demand.other_arithmetic += 2,
                Node::AbsDiff(..) => {
                    depth -= 1;
                    has_abs_diff = true;
                    demand.other_arithmetic += 3;
                }
                Node::PairwiseSum(kind, _) => {
                    demand.other_arithmetic += match kind {
                        PairwiseKind::U8ToI32 | PairwiseKind::I8ToI32 => 2,
                        PairwiseKind::U16ToI32 | PairwiseKind::I16ToI32 => 1,
                    };
                }
            }
            demand.peak_vectors = demand.peak_vectors.max(depth);
        }
        if scheduled_count != nodes.len() || demand.loads == 0 {
            return None;
        }
        demand.peak_vectors += reused_count;
        if has_abs_diff {
            demand.peak_vectors += 1;
        }
        match self.target {
            LoopTarget::Map { output } => {
                if output.stride != self.expression.lane_bytes {
                    demand.other_arithmetic += 1;
                }
            }
            LoopTarget::Reduction { .. } => {
                demand.reduction = true;
                demand.other_arithmetic += 1;
            }
        }
        if demand.multiplies == 0 && demand.other_arithmetic == 0 {
            return None;
        }
        if let Uniform::Constant(limit) = self.bound {
            let limit = u64::from(limit as u32);
            if limit > capacity {
                return None;
            }
            capacity = limit;
        }
        let lanes = (16 / self.expression.lane_bytes) as u32;
        let vectors = capacity / u64::from(lanes);
        (vectors > 0).then(|| Schedule {
            order,
            reused,
            reused_count,
            broadcasts,
            capacity,
            lanes,
            width: demand.group_width(vectors),
            needs_s2,
            needs_s4,
            has_abs_diff,
            has_widening_load,
        })
    }

    pub(super) fn emit(
        mut self,
        schedule: Schedule,
        context: &mut impl SimdScratchAlloc,
        output_instructions: &mut Vec<Instruction>,
    ) {
        let elem_index = context.alloc_local(ValType::I32);
        let elem_limit = context.alloc_local(ValType::I32);
        let narrow = matches!(
            self.target,
            LoopTarget::Map { output } if output.stride != self.expression.lane_bytes
        );
        let packed = narrow.then(|| context.alloc_local(ValType::V128));
        // Check the full unsigned range before wrapping any i64 to an index.
        // An inverted range must not underflow into a large vector trip count.
        output_instructions.push(Block(BlockType::Empty));
        if matches!(self.bound, Uniform::Local(..)) {
            self.bound.push_u64(output_instructions);
            output_instructions.extend([I64Const(schedule.capacity as i64), I64GtU, BrIf(0)]);
        }
        let induction = Uniform::Local(self.index, self.index_type);
        induction.push_u64(output_instructions);
        self.bound.push_u64(output_instructions);
        output_instructions.extend([I64GeU, BrIf(0)]);
        // Every admitted array fits the wasm32 address space. Track the shared
        // element index and derive scaled byte offsets once per vector group.
        induction.push_i32(output_instructions);
        output_instructions.push(LocalSet(elem_index));
        self.bound.push_i32(output_instructions);
        output_instructions.extend([
            LocalTee(elem_limit),
            LocalGet(elem_index),
            I32Sub,
            I32Const(schedule.lanes as i32),
            I32LtU,
            BrIf(0),
        ]);

        // A foreign caller can supply raw wasm32 pointers. Never replace
        // partial scalar effects before a fault or reorder aliased accesses.
        let memory_bytes = context.alloc_local(ValType::I64);
        output_instructions.extend([
            MemorySize(0),
            I64ExtendI32U,
            I64Const(16),
            I64Shl,
            LocalSet(memory_bytes),
        ]);
        if let LoopTarget::Map { output } = self.target {
            output.guard_memory(memory_bytes, output_instructions);
        }
        for node in &mut self.expression.nodes {
            if let Node::Load { array, offset, .. } = node {
                array.guard_memory(memory_bytes, output_instructions);
                if let LoopTarget::Map { output } = self.target
                    && array.base != output.base
                {
                    array.address64(array.end(), output_instructions);
                    output.address64(output.offset, output_instructions);
                    output_instructions.push(I64GtU);
                    output.address64(output.end(), output_instructions);
                    array.address64(array.offset, output_instructions);
                    output_instructions.extend([I64GtU, I32And, BrIf(0)]);
                }
                if let Some(offset) = *offset {
                    // Compare against count - end before reducing an offset
                    // to wasm32. The capacity guard already proved end <= count.
                    offset.push_u64(output_instructions);
                    output_instructions.push(I64Const(array.count as i64));
                    self.bound.push_u64(output_instructions);
                    output_instructions.extend([I64Sub, I64GtU, BrIf(0), LocalGet(array.base)]);
                    offset.push_i32(output_instructions);
                    array.base = context.alloc_local(ValType::I32);
                    if array.stride > 1 {
                        output_instructions
                            .extend([I32Const(array.stride.trailing_zeros() as i32), I32Shl]);
                    }
                    output_instructions.extend([I32Add, LocalSet(array.base)]);
                }
            }
        }

        let mut splat_locals = Vec::with_capacity(schedule.broadcasts.len());
        let splat = if self.expression.is_float {
            SUBOP_F32X4_SPLAT
        } else {
            match self.expression.lane_bytes {
                4 => SUBOP_I32X4_SPLAT,
                2 => SUBOP_I16X8_SPLAT,
                _ => SUBOP_I8X16_SPLAT,
            }
        };
        for source in &schedule.broadcasts {
            if self.expression.is_float {
                source.push_f32(output_instructions);
            } else {
                source.push_i32(output_instructions);
            }
            let local = context.alloc_local(ValType::V128);
            splat_locals.push(local);
            output_instructions.extend([simd_op(splat), LocalSet(local)]);
        }

        let pair_locals: Vec<Option<u32>> = if schedule.width > 1 && schedule.has_widening_load {
            self.expression
                .nodes
                .iter()
                .map(|node| match *node {
                    Node::Load { widening, .. } if widening != Widening::None => {
                        Some(context.alloc_local(ValType::V128))
                    }
                    Node::Load { .. }
                    | Node::Broadcast(_)
                    | Node::Binary(..)
                    | Node::Shift(..)
                    | Node::SignExtendHalf(_)
                    | Node::Abs(..)
                    | Node::AbsDiff(..)
                    | Node::PairwiseSum(..) => None,
                })
                .collect()
        } else {
            Vec::new()
        };
        let off_s2 = schedule.needs_s2.then(|| context.alloc_local(ValType::I32));
        let off_s4 = schedule.needs_s4.then(|| context.alloc_local(ValType::I32));
        let abs_scratch = schedule.has_abs_diff.then(|| {
            (
                context.alloc_local(ValType::V128),
                context.alloc_local(ValType::V128),
            )
        });

        let acc_vecs = if matches!(self.target, LoopTarget::Reduction { .. }) {
            let mut vecs = Vec::with_capacity(schedule.width as usize);
            for _ in 0..schedule.width {
                let local = context.alloc_local(ValType::V128);
                output_instructions.extend([v128_const([0; 16]), LocalSet(local)]);
                vecs.push(local);
            }
            vecs
        } else {
            Vec::new()
        };

        let saved = if schedule.reused_count > 0 {
            schedule
                .reused
                .iter()
                .map(|&reuse| reuse.then(|| context.alloc_local(ValType::V128)))
                .collect()
        } else {
            Vec::new()
        };
        let group = Group {
            candidate: &self,
            saved,
            pair_locals,
            schedule,
            elem_index,
            elem_limit,
            off_s2,
            off_s4,
            packed,
            abs_scratch,
            splat_locals,
            acc_vecs,
        };
        if group.schedule.width > 1 {
            group.emit(group.schedule.width, output_instructions);
            if matches!(self.target, LoopTarget::Reduction { .. }) {
                group.fold_accumulators(output_instructions);
            }
        }
        group.emit(1, output_instructions);

        if let LoopTarget::Reduction { acc_local } = self.target {
            let acc_v = group.acc_vecs[0];
            // Horizontal sum of four i32 lanes into the scalar accumulator.
            output_instructions.extend([
                LocalGet(acc_v),
                LocalGet(acc_v),
                LocalGet(acc_v),
                i8x16_shuffle([8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7]),
                simd_op(SUBOP_I32X4_ADD),
                LocalTee(acc_v),
                simd_lane_op(SUBOP_I32X4_EXTRACT_LANE, 0),
                LocalGet(acc_v),
                simd_lane_op(SUBOP_I32X4_EXTRACT_LANE, 1),
                I32Add,
                LocalGet(acc_local),
                I32Add,
                LocalSet(acc_local),
            ]);
        }

        output_instructions.push(LocalGet(elem_index));
        if self.index_type == ValType::I64 {
            output_instructions.push(I64ExtendI32U);
        }
        output_instructions.extend([LocalSet(self.index), End]);
    }
}

impl Uniform {
    fn push_u64(self, output_instructions: &mut Vec<Instruction>) {
        match self {
            Self::Constant(value) => output_instructions.push(I64Const(i64::from(value as u32))),
            Self::Local(local, ty) => {
                output_instructions.push(LocalGet(local));
                if ty == ValType::I32 {
                    output_instructions.push(I64ExtendI32U);
                }
            }
            Self::F32Constant(_) => unreachable!("f32 constant used as u64 bound"),
        }
    }

    fn push_i32(self, output_instructions: &mut Vec<Instruction>) {
        match self {
            Self::Constant(value) => output_instructions.push(I32Const(value)),
            Self::Local(local, ty) => {
                output_instructions.push(LocalGet(local));
                if ty == ValType::I64 {
                    output_instructions.push(I32WrapI64);
                }
            }
            Self::F32Constant(_) => unreachable!("f32 constant used as i32"),
        }
    }

    fn push_f32(self, output_instructions: &mut Vec<Instruction>) {
        match self {
            Self::F32Constant(bits) => output_instructions.push(F32Const(bits)),
            Self::Local(local, ValType::F32) => output_instructions.push(LocalGet(local)),
            Self::Constant(_) | Self::Local(..) => unreachable!("integer uniform used as f32"),
        }
    }
}

impl Array {
    fn address64(self, offset: u64, output_instructions: &mut Vec<Instruction>) {
        output_instructions.extend([LocalGet(self.base), I64ExtendI32U]);
        if offset != 0 {
            output_instructions.extend([I64Const(offset as i64), I64Add]);
        }
    }

    fn guard_memory(self, memory_bytes: u32, output_instructions: &mut Vec<Instruction>) {
        self.address64(self.end(), output_instructions);
        output_instructions.extend([LocalGet(memory_bytes), I64GtU, BrIf(0)]);
    }
}

struct Group<'a> {
    candidate: &'a CountedLoop,
    schedule: Schedule,
    saved: Vec<Option<u32>>, // `v128` locals caching shared DAG subexpressions within one copy.
    pair_locals: Vec<Option<u32>>, // `v128` locals sharing one wider load across even/odd copies of a widening load.
    elem_index: u32,
    elem_limit: u32,
    off_s2: Option<u32>,
    off_s4: Option<u32>,
    packed: Option<u32>, // Scratch `v128` for shuffling low halfwords before `v128.store64_lane`.
    abs_scratch: Option<(u32, u32)>, // Scratch `(left, right)` `v128` locals for `max(a,b) - min(a,b)`.
    splat_locals: Vec<u32>,
    acc_vecs: Vec<u32>, // One `v128` accumulator per unrolled copy, folded into `acc_vecs[0]` after the unrolled loop.
}

impl Group<'_> {
    fn push_byte_offset(&self, stride: u64, output_instructions: &mut Vec<Instruction>) {
        let local = match stride {
            1 => self.elem_index,
            2 => self.off_s2.expect("stride-2 offset local"),
            4 => self.off_s4.expect("stride-4 offset local"),
            _ => unreachable!("unsupported stride {stride}"),
        };
        output_instructions.push(LocalGet(local));
    }

    fn fold_accumulators(&self, output_instructions: &mut Vec<Instruction>) {
        match self.acc_vecs.as_slice() {
            [v0, v1] => {
                output_instructions.extend([
                    LocalGet(*v0),
                    LocalGet(*v1),
                    simd_op(SUBOP_I32X4_ADD),
                    LocalSet(*v0),
                ]);
            }
            [v0, v1, v2, v3] => {
                output_instructions.extend([
                    LocalGet(*v0),
                    LocalGet(*v1),
                    simd_op(SUBOP_I32X4_ADD),
                    LocalGet(*v2),
                    LocalGet(*v3),
                    simd_op(SUBOP_I32X4_ADD),
                    simd_op(SUBOP_I32X4_ADD),
                    LocalSet(*v0),
                ]);
            }
            _ => {}
        }
    }

    fn emit_load(
        &self,
        node_index: usize,
        array: Array,
        widening: Widening,
        copy: u64,
        width: u32,
        output_instructions: &mut Vec<Instruction>,
    ) {
        let lanes = u64::from(self.schedule.lanes);
        match widening {
            Widening::None => {
                let offset = array.offset + copy * lanes * array.stride;
                output_instructions.push(LocalGet(array.base));
                self.push_byte_offset(array.stride, output_instructions);
                output_instructions.extend([I32Add, v128_load(offset)]);
            }
            Widening::I16ToI32 { signed } => {
                if width > 1
                    && let Some(pair_local) = self.pair_locals.get(node_index).copied().flatten()
                {
                    if copy.is_multiple_of(2) {
                        let offset = array.offset + (copy / 2) * 16;
                        output_instructions.push(LocalGet(array.base));
                        self.push_byte_offset(2, output_instructions);
                        output_instructions.extend([
                            I32Add,
                            v128_load(offset),
                            LocalTee(pair_local),
                            simd_op(if signed {
                                SUBOP_I32X4_EXTEND_LOW_I16X8_S
                            } else {
                                SUBOP_I32X4_EXTEND_LOW_I16X8_U
                            }),
                        ]);
                    } else {
                        output_instructions.extend([
                            LocalGet(pair_local),
                            simd_op(if signed {
                                SUBOP_I32X4_EXTEND_HIGH_I16X8_S
                            } else {
                                SUBOP_I32X4_EXTEND_HIGH_I16X8_U
                            }),
                        ]);
                    }
                } else {
                    let offset = array.offset + copy * 8;
                    output_instructions.push(LocalGet(array.base));
                    self.push_byte_offset(2, output_instructions);
                    output_instructions.extend([
                        I32Add,
                        if signed {
                            v128_load16x4_s(offset)
                        } else {
                            v128_load16x4_u(offset)
                        },
                    ]);
                }
            }
            Widening::I8ToI16 { signed } => {
                if width > 1
                    && let Some(pair_local) = self.pair_locals.get(node_index).copied().flatten()
                {
                    if copy.is_multiple_of(2) {
                        let offset = array.offset + (copy / 2) * 16;
                        output_instructions.push(LocalGet(array.base));
                        self.push_byte_offset(1, output_instructions);
                        output_instructions.extend([
                            I32Add,
                            v128_load(offset),
                            LocalTee(pair_local),
                            simd_op(if signed {
                                SUBOP_I16X8_EXTEND_LOW_I8X16_S
                            } else {
                                SUBOP_I16X8_EXTEND_LOW_I8X16_U
                            }),
                        ]);
                    } else {
                        output_instructions.extend([
                            LocalGet(pair_local),
                            simd_op(if signed {
                                SUBOP_I16X8_EXTEND_HIGH_I8X16_S
                            } else {
                                SUBOP_I16X8_EXTEND_HIGH_I8X16_U
                            }),
                        ]);
                    }
                } else {
                    let offset = array.offset + copy * 8;
                    output_instructions.push(LocalGet(array.base));
                    self.push_byte_offset(1, output_instructions);
                    output_instructions.extend([
                        I32Add,
                        if signed {
                            v128_load8x8_s(offset)
                        } else {
                            v128_load8x8_u(offset)
                        },
                    ]);
                }
            }
            Widening::I8ToI32 { signed } => {
                if width > 1
                    && let Some(pair_local) = self.pair_locals.get(node_index).copied().flatten()
                {
                    if copy.is_multiple_of(2) {
                        let offset = array.offset + (copy / 2) * 8;
                        output_instructions.push(LocalGet(array.base));
                        self.push_byte_offset(1, output_instructions);
                        output_instructions.extend([
                            I32Add,
                            if signed {
                                v128_load8x8_s(offset)
                            } else {
                                v128_load8x8_u(offset)
                            },
                            LocalTee(pair_local),
                            simd_op(if signed {
                                SUBOP_I32X4_EXTEND_LOW_I16X8_S
                            } else {
                                SUBOP_I32X4_EXTEND_LOW_I16X8_U
                            }),
                        ]);
                    } else {
                        output_instructions.extend([
                            LocalGet(pair_local),
                            simd_op(if signed {
                                SUBOP_I32X4_EXTEND_HIGH_I16X8_S
                            } else {
                                SUBOP_I32X4_EXTEND_HIGH_I16X8_U
                            }),
                        ]);
                    }
                } else {
                    let offset = array.offset + copy * 4;
                    output_instructions.push(LocalGet(array.base));
                    self.push_byte_offset(1, output_instructions);
                    output_instructions.extend([
                        I32Add,
                        v128_load32_zero(offset),
                        simd_op(if signed {
                            SUBOP_I16X8_EXTEND_LOW_I8X16_S
                        } else {
                            SUBOP_I16X8_EXTEND_LOW_I8X16_U
                        }),
                        simd_op(if signed {
                            SUBOP_I32X4_EXTEND_LOW_I16X8_S
                        } else {
                            SUBOP_I32X4_EXTEND_LOW_I16X8_U
                        }),
                    ]);
                }
            }
        }
    }

    fn emit_expression(&self, copy: u64, width: u32, output_instructions: &mut Vec<Instruction>) {
        for step in &self.schedule.order {
            let index = match *step {
                Step::Compute(index) => index,
                Step::Reuse(index) => {
                    output_instructions.push(LocalGet(self.saved[index].expect("cached vector")));
                    continue;
                }
                Step::Broadcast(slot) => {
                    output_instructions.push(LocalGet(self.splat_locals[slot]));
                    continue;
                }
            };
            match self.candidate.expression.nodes[index] {
                Node::Load {
                    array, widening, ..
                } => self.emit_load(index, array, widening, copy, width, output_instructions),
                Node::Broadcast(_) => {
                    unreachable!("broadcasts are emitted directly as Step::Broadcast")
                }
                Node::Binary(opcode, ..) => output_instructions.push(simd_op(opcode)),
                Node::Shift(opcode, _, count) => {
                    count.push_i32(output_instructions);
                    output_instructions.push(simd_op(opcode));
                }
                Node::SignExtendHalf(_) => output_instructions.extend([
                    I32Const(16),
                    simd_op(SUBOP_I32X4_SHL),
                    I32Const(16),
                    simd_op(SUBOP_I32X4_SHR_S),
                ]),
                Node::Abs(lane_bytes, _) => {
                    let opcode = match lane_bytes {
                        1 => SUBOP_I8X16_ABS,
                        2 => SUBOP_I16X8_ABS,
                        _ => SUBOP_I32X4_ABS,
                    };
                    output_instructions.push(simd_op(opcode));
                }
                Node::AbsDiff(lane_bytes, sign, ..) => {
                    let (left_tmp, right_tmp) = self.abs_scratch.expect("abs scratch locals");
                    let (max_op, min_op, sub_op) = match (lane_bytes, sign) {
                        (1, IntegerSign::Unsigned) => {
                            (SUBOP_I8X16_MAX_U, SUBOP_I8X16_MIN_U, SUBOP_I8X16_SUB)
                        }
                        (1, IntegerSign::Signed) => {
                            (SUBOP_I8X16_MAX_S, SUBOP_I8X16_MIN_S, SUBOP_I8X16_SUB)
                        }
                        (2, IntegerSign::Unsigned) => {
                            (SUBOP_I16X8_MAX_U, SUBOP_I16X8_MIN_U, SUBOP_I16X8_SUB)
                        }
                        (2, IntegerSign::Signed) => {
                            (SUBOP_I16X8_MAX_S, SUBOP_I16X8_MIN_S, SUBOP_I16X8_SUB)
                        }
                        (_, IntegerSign::Unsigned) => {
                            (SUBOP_I32X4_MAX_U, SUBOP_I32X4_MIN_U, SUBOP_I32X4_SUB)
                        }
                        (_, IntegerSign::Signed) => {
                            (SUBOP_I32X4_MAX_S, SUBOP_I32X4_MIN_S, SUBOP_I32X4_SUB)
                        }
                    };
                    output_instructions.extend([
                        LocalSet(right_tmp),
                        LocalTee(left_tmp),
                        LocalGet(right_tmp),
                        simd_op(max_op),
                        LocalGet(left_tmp),
                        LocalGet(right_tmp),
                        simd_op(min_op),
                        simd_op(sub_op),
                    ]);
                }
                Node::PairwiseSum(kind, _) => match kind {
                    PairwiseKind::U8ToI32 => output_instructions.extend([
                        simd_op(SUBOP_I16X8_EXTADD_PAIRWISE_I8X16_U),
                        simd_op(SUBOP_I32X4_EXTADD_PAIRWISE_I16X8_U),
                    ]),
                    PairwiseKind::I8ToI32 => output_instructions.extend([
                        simd_op(SUBOP_I16X8_EXTADD_PAIRWISE_I8X16_S),
                        simd_op(SUBOP_I32X4_EXTADD_PAIRWISE_I16X8_S),
                    ]),
                    PairwiseKind::U16ToI32 => {
                        output_instructions.push(simd_op(SUBOP_I32X4_EXTADD_PAIRWISE_I16X8_U));
                    }
                    PairwiseKind::I16ToI32 => {
                        output_instructions.push(simd_op(SUBOP_I32X4_EXTADD_PAIRWISE_I16X8_S));
                    }
                },
            }
            if let Some(local) = self.saved.get(index).copied().flatten() {
                output_instructions.push(LocalTee(local));
            }
        }
    }

    fn emit(&self, width: u32, output_instructions: &mut Vec<Instruction>) {
        let step_elems = (width * self.schedule.lanes) as i32;
        output_instructions.extend([
            Block(BlockType::Empty),
            Loop(BlockType::Empty),
            LocalGet(self.elem_limit),
            LocalGet(self.elem_index),
            I32Sub,
            I32Const(step_elems),
            I32LtU,
            BrIf(1),
        ]);
        if let Some(off_s4) = self.off_s4 {
            output_instructions.extend([
                LocalGet(self.elem_index),
                I32Const(2),
                I32Shl,
                LocalSet(off_s4),
            ]);
        }
        if let Some(off_s2) = self.off_s2 {
            output_instructions.extend([
                LocalGet(self.elem_index),
                I32Const(1),
                I32Shl,
                LocalSet(off_s2),
            ]);
        }
        for copy in 0..u64::from(width) {
            match self.candidate.target {
                LoopTarget::Map { output } => {
                    output_instructions.push(LocalGet(output.base));
                    self.push_byte_offset(output.stride, output_instructions);
                    output_instructions.push(I32Add);
                    self.emit_expression(copy, width, output_instructions);
                    if let Some(packed) = self.packed {
                        // Saturating narrow changes out-of-range values. Shuffle
                        // out the low bytes only after the five-bit word shift.
                        output_instructions.extend([
                            LocalTee(packed),
                            LocalGet(packed),
                            i8x16_shuffle([0, 1, 4, 5, 8, 9, 12, 13, 0, 1, 4, 5, 8, 9, 12, 13]),
                            v128_store64_lane(output.offset + copy * 8, 0),
                        ]);
                    } else {
                        output_instructions.push(v128_store(output.offset + copy * 16));
                    }
                }
                LoopTarget::Reduction { .. } => {
                    let acc_v = self.acc_vecs[copy as usize];
                    output_instructions.push(LocalGet(acc_v));
                    self.emit_expression(copy, width, output_instructions);
                    output_instructions.extend([simd_op(SUBOP_I32X4_ADD), LocalSet(acc_v)]);
                }
            }
        }
        output_instructions.extend([
            LocalGet(self.elem_index),
            I32Const(step_elems),
            I32Add,
            LocalSet(self.elem_index),
            Br(0),
            End,
            End,
        ]);
    }
}
