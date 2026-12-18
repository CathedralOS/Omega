//! Schedule a stack expression once. Each copy uses the same scaled index
//! with a different memory immediate. Invariant splats stay in v128 locals
//! across both the unrolled loop and its single-vector cleanup.

use super::{Array, CountedLoop, Node, Uniform};
use crate::wasm::codec::{BlockType, Instruction, Instruction::*, ValType};
use crate::wasm::simd::*;
use selected_instruction_analyses::simd_cost::WasmSimd128;

enum Step {
    Compute(usize),
    Reuse(usize),
}

pub(super) struct Schedule {
    order: Vec<Step>,
    reused: Vec<bool>,
    broadcasts: Vec<Uniform>,
    capacity: u64,
    width: u32,
}

impl CountedLoop {
    pub(super) fn schedule(&self) -> Option<Schedule> {
        let nodes = &self.expression.nodes;
        let mut scheduled = vec![false; nodes.len()];
        let mut reused = vec![false; nodes.len()];
        let mut order = Vec::with_capacity(nodes.len());
        let mut pending = vec![(self.root, false)];
        let mut capacity = self.output.count;
        let mut broadcasts = Vec::new();
        let mut demand = WasmSimd128::default();
        let mut depth = 0u16;
        while let Some((index, ready)) = pending.pop() {
            let node = nodes[index];
            if !ready {
                if std::mem::replace(&mut scheduled[index], true) {
                    // The expression is acyclic. Its first use has already
                    // computed this value, even for a shared subtree.
                    reused[index] = true;
                    order.push(Step::Reuse(index));
                    depth += 1;
                    demand.peak_vectors = demand.peak_vectors.max(depth);
                    continue;
                }
                pending.push((index, true));
                match node {
                    Node::Binary(_, left, right) => {
                        pending.push((right, false));
                        pending.push((left, false));
                    }
                    Node::Shift(_, operand, _) | Node::SignExtendHalf(operand) => {
                        pending.push((operand, false))
                    }
                    _ => {}
                }
                continue;
            }
            order.push(Step::Compute(index));
            match node {
                Node::Load(array, _) => {
                    if array.base == self.output.base
                        && array.offset < self.output.end()
                        && self.output.offset < array.end()
                    {
                        return None;
                    }
                    demand.loads += 1;
                    capacity = capacity.min(array.count);
                    depth += 1;
                }
                Node::Broadcast(source) => {
                    if !broadcasts.contains(&source) {
                        broadcasts.push(source);
                        demand.broadcasts += 1;
                    }
                    depth += 1;
                }
                Node::Binary(opcode, ..) => {
                    depth -= 1;
                    if matches!(opcode, SUBOP_I32X4_MUL | SUBOP_I16X8_MUL) {
                        demand.multiplies += 1;
                    } else {
                        demand.other_arithmetic += 1;
                    }
                }
                Node::Shift(..) => demand.other_arithmetic += 1,
                Node::SignExtendHalf(_) => demand.other_arithmetic += 2,
            }
            demand.peak_vectors = demand.peak_vectors.max(depth);
        }
        if scheduled.contains(&false) || demand.loads == 0 {
            return None;
        }
        demand.peak_vectors += reused.iter().filter(|&&saved| saved).count() as u16;
        if self.output.stride != self.expression.lane_bytes {
            demand.other_arithmetic += 1;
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
        let vectors = capacity / (16 / self.expression.lane_bytes);
        (vectors > 0).then(|| Schedule {
            order,
            reused,
            broadcasts,
            capacity,
            width: demand.group_width(vectors),
        })
    }

    pub(super) fn emit(
        mut self,
        schedule: Schedule,
        context: &mut impl SimdScratchAlloc,
        out: &mut Vec<Instruction>,
    ) {
        let byte_index = context.alloc_local(ValType::I32);
        let byte_limit = context.alloc_local(ValType::I32);
        let scale = self.expression.lane_bytes.trailing_zeros() as i32;
        let narrow = self.output.stride != self.expression.lane_bytes;
        let packed = narrow.then(|| context.alloc_local(ValType::V128));
        // Check the full unsigned range before wrapping any i64 to an address.
        // An inverted range must not underflow into a large vector trip count.
        out.push(Block(BlockType::Empty));
        if matches!(self.bound, Uniform::Local(..)) {
            self.bound.push_u64(out);
            out.extend([I64Const(schedule.capacity as i64), I64GtU, BrIf(0)]);
        }
        let induction = Uniform::Local(self.index, self.index_type);
        induction.push_u64(out);
        self.bound.push_u64(out);
        out.extend([I64GeU, BrIf(0)]);
        // Every admitted array fits the address space. Scale once and
        // advance only the shared byte index, converting back at the tail.
        induction.push_i32(out);
        out.extend([I32Const(scale), I32Shl, LocalSet(byte_index)]);
        self.bound.push_i32(out);
        out.extend([
            I32Const(scale),
            I32Shl,
            LocalTee(byte_limit),
            LocalGet(byte_index),
            I32Sub,
            I32Const(16),
            I32LtU,
            BrIf(0),
        ]);

        // A foreign caller can supply raw wasm32 pointers. Never replace
        // partial scalar effects before a fault or reorder aliased accesses.
        let memory_bytes = context.alloc_local(ValType::I64);
        out.extend([
            MemorySize(0),
            I64ExtendI32U,
            I64Const(16),
            I64Shl,
            LocalSet(memory_bytes),
        ]);
        self.output.guard_memory(memory_bytes, out);
        for node in &mut self.expression.nodes {
            if let Node::Load(array, offset) = node {
                array.guard_memory(memory_bytes, out);
                if array.base != self.output.base {
                    array.address64(array.end(), out);
                    self.output.address64(self.output.offset, out);
                    out.push(I64GtU);
                    self.output.address64(self.output.end(), out);
                    array.address64(array.offset, out);
                    out.extend([I64GtU, I32And, BrIf(0)]);
                }
                if let Some(offset) = *offset {
                    // Compare against count - end before reducing an offset
                    // to wasm32. The capacity guard already proved end <= count.
                    offset.push_u64(out);
                    out.push(I64Const(array.count as i64));
                    self.bound.push_u64(out);
                    out.extend([I64Sub, I64GtU, BrIf(0), LocalGet(array.base)]);
                    offset.push_i32(out);
                    array.base = context.alloc_local(ValType::I32);
                    out.extend([
                        I32Const(array.stride.trailing_zeros() as i32),
                        I32Shl,
                        I32Add,
                        LocalSet(array.base),
                    ]);
                }
            }
        }
        let mut splat_locals = Vec::with_capacity(schedule.broadcasts.len());
        let splat = if self.expression.lane_bytes == 4 {
            SUBOP_I32X4_SPLAT
        } else {
            SUBOP_I16X8_SPLAT
        };
        for source in &schedule.broadcasts {
            source.push_i32(out);
            let local = context.alloc_local(ValType::V128);
            splat_locals.push(local);
            out.extend([simd_op(splat), LocalSet(local)]);
        }
        let group = Group {
            candidate: &self,
            saved: schedule
                .reused
                .iter()
                .map(|&reuse| reuse.then(|| context.alloc_local(ValType::V128)))
                .collect(),
            schedule,
            byte_index,
            byte_limit,
            packed,
            splat_locals,
        };
        if group.schedule.width > 1 {
            group.emit(group.schedule.width, out);
        }
        group.emit(1, out);
        out.extend([LocalGet(byte_index), I32Const(scale), I32ShrU]);
        if self.index_type == ValType::I64 {
            out.push(I64ExtendI32U);
        }
        out.extend([LocalSet(self.index), End]);
    }
}

impl Uniform {
    fn push_u64(self, out: &mut Vec<Instruction>) {
        match self {
            Self::Constant(value) => out.push(I64Const(i64::from(value as u32))),
            Self::Local(local, ty) => {
                out.push(LocalGet(local));
                if ty == ValType::I32 {
                    out.push(I64ExtendI32U);
                }
            }
        }
    }

    fn push_i32(self, out: &mut Vec<Instruction>) {
        match self {
            Self::Constant(value) => out.push(I32Const(value)),
            Self::Local(local, ty) => {
                out.push(LocalGet(local));
                if ty == ValType::I64 {
                    out.push(I32WrapI64);
                }
            }
        }
    }
}

impl Array {
    fn address64(self, offset: u64, out: &mut Vec<Instruction>) {
        out.extend([LocalGet(self.base), I64ExtendI32U]);
        if offset != 0 {
            out.extend([I64Const(offset as i64), I64Add]);
        }
    }

    fn guard_memory(self, memory_bytes: u32, out: &mut Vec<Instruction>) {
        self.address64(self.end(), out);
        out.extend([LocalGet(memory_bytes), I64GtU, BrIf(0)]);
    }
}

struct Group<'a> {
    candidate: &'a CountedLoop,
    schedule: Schedule,
    saved: Vec<Option<u32>>,
    byte_index: u32,
    byte_limit: u32,
    packed: Option<u32>,
    splat_locals: Vec<u32>,
}

impl Group<'_> {
    fn emit(&self, width: u32, out: &mut Vec<Instruction>) {
        let step = (width * 16) as i32;
        out.extend([
            Block(BlockType::Empty),
            Loop(BlockType::Empty),
            LocalGet(self.byte_limit),
            LocalGet(self.byte_index),
            I32Sub,
            I32Const(step),
            I32LtU,
            BrIf(1),
        ]);
        for copy in 0..u64::from(width) {
            let destination = self.candidate.output;
            out.extend([LocalGet(destination.base), LocalGet(self.byte_index)]);
            if self.packed.is_some() {
                out.extend([I32Const(1), I32ShrU]);
            }
            out.push(I32Add);
            for step in &self.schedule.order {
                let index = match *step {
                    Step::Compute(index) => index,
                    Step::Reuse(index) => {
                        out.push(LocalGet(self.saved[index].expect("cached vector")));
                        continue;
                    }
                };
                match self.candidate.expression.nodes[index] {
                    Node::Load(array, _) => out.extend([
                        LocalGet(array.base),
                        LocalGet(self.byte_index),
                        I32Add,
                        v128_load(array.offset + copy * 16),
                    ]),
                    Node::Broadcast(source) => {
                        let position = self
                            .schedule
                            .broadcasts
                            .iter()
                            .position(|&item| item == source)
                            .expect("scheduled broadcast");
                        out.push(LocalGet(self.splat_locals[position]));
                    }
                    Node::Binary(opcode, ..) => out.push(simd_op(opcode)),
                    Node::Shift(opcode, _, count) => {
                        count.push_i32(out);
                        out.push(simd_op(opcode));
                    }
                    Node::SignExtendHalf(_) => out.extend([
                        I32Const(16),
                        simd_op(SUBOP_I32X4_SHL),
                        I32Const(16),
                        simd_op(SUBOP_I32X4_SHR_S),
                    ]),
                }
                if let Some(local) = self.saved[index] {
                    out.push(LocalTee(local));
                }
            }
            if let Some(packed) = self.packed {
                // Saturating narrow changes out-of-range values. Shuffle
                // out the low bytes only after the five-bit word shift.
                out.extend([
                    LocalTee(packed),
                    LocalGet(packed),
                    i8x16_shuffle([0, 1, 4, 5, 8, 9, 12, 13, 0, 1, 4, 5, 8, 9, 12, 13]),
                    v128_store64_lane(destination.offset + copy * 8, 0),
                ]);
            } else {
                out.push(v128_store(destination.offset + copy * 16));
            }
        }
        out.extend([
            LocalGet(self.byte_index),
            I32Const(step),
            I32Add,
            LocalSet(self.byte_index),
            Br(0),
            End,
            End,
        ]);
    }
}
