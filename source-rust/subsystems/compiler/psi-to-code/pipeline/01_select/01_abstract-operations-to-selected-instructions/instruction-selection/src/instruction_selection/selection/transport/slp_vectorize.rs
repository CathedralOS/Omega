// Packs contiguous store-rooted scalar trees into closed 128-bit SIMD
// instruction windows, matching every lane back to its loads before accepting
// a commutative operand swap.

use selected_instructions::{
    SelectedInstructionKind as Kind, VirtualRegisterId, scratch::StampSet,
};

const PACK_BYTES: usize = 16;
// Bound recursive tracing and commutative matching per lane independently
// of block length. Even a full binary tree per byte fits the u16 arena.
const MAX_TREE_DEPTH: usize = 8;
const _: () = assert!(PACK_BYTES * ((1 << (MAX_TREE_DEPTH + 1)) - 1) <= u16::MAX as usize);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Op {
    Add,
    Sub,
    Mul,
    Xor,
    And,
    Or,
    FloatAdd,
    FloatSub,
    FloatMul,
}

impl Op {
    fn commutative(self) -> bool {
        // Preserve IEEE operand order, including NaN selection.
        matches!(
            self,
            Self::Add | Self::Mul | Self::Xor | Self::And | Self::Or
        )
    }
}

#[derive(Clone, Copy, Debug)]
enum FlatTreeNode {
    Load {
        base: VirtualRegisterId,
        offset: u32,
        place: semantic_vocabulary::PlaceId,
        origin: selected_instructions::SelectedMemoryAccessOrigin,
    },
    Binary {
        op: Op,
        left: u16,
        right: u16,
    },
}

#[derive(Default)]
struct TreeArena {
    nodes: Vec<FlatTreeNode>,
}

impl TreeArena {
    fn clear(&mut self) {
        self.nodes.clear();
    }

    fn push(&mut self, node: FlatTreeNode) -> Option<u16> {
        let index = u16::try_from(self.nodes.len()).ok()?;
        self.nodes.push(node);
        Some(index)
    }

    fn is_binary(&self, index: u16) -> bool {
        matches!(
            self.nodes.get(index as usize),
            Some(FlatTreeNode::Binary { .. })
        )
    }

    fn matches_lane(&self, first: u16, other: u16, displacement: u32) -> bool {
        let (Some(&first_node), Some(&other_node)) = (
            self.nodes.get(first as usize),
            self.nodes.get(other as usize),
        ) else {
            return false;
        };
        match (first_node, other_node) {
            (
                FlatTreeNode::Load {
                    base,
                    offset,
                    place,
                    origin,
                },
                FlatTreeNode::Load {
                    base: other_base,
                    offset: other_offset,
                    place: other_place,
                    origin: other_origin,
                },
            ) => {
                base == other_base
                    && place == other_place
                    && origin == other_origin
                    && offset.checked_add(displacement) == Some(other_offset)
            }
            (
                FlatTreeNode::Binary {
                    op: operator,
                    left,
                    right,
                },
                FlatTreeNode::Binary {
                    op: other_op,
                    left: other_left,
                    right: other_right,
                },
            ) => {
                operator == other_op
                    && ((self.matches_lane(left, other_left, displacement)
                        && self.matches_lane(right, other_right, displacement))
                        || (operator.commutative()
                            && self.matches_lane(left, other_right, displacement)
                            && self.matches_lane(right, other_left, displacement)))
            }
            _ => false,
        }
    }
}

use crate::instruction_selection::{SelectedInstructionError, selection::constraints::instruction};
use register_model::{
    PreparedRegisterConstraintCatalog, RegisterClassId, RegisterConstraintKey,
    RegisterOperandAccess,
};
use selected_instructions::{
    IeeeFloatArithmeticOperation, SelectedConstraintKeys, SelectedFunction, SelectedInstruction,
    SelectedMemoryAccess, SelectedMemoryAccessRole, SelectedValueTransport, VirtualRegister,
    VirtualRegisterOrigin,
};
use semantic_vocabulary::{IeeeFloatFormat, IntegerSign, IntegerType, ScalarType};

impl Op {
    fn scalar(kind: &Kind, width: u32) -> Option<Self> {
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
        )]
        Some(match kind {
            Kind::WrappingAddI64 => Self::Add,
            Kind::WrappingSubtractI64 => Self::Sub,
            Kind::WrappingMultiplyI64 => Self::Mul,
            Kind::BitwiseXorI64 => Self::Xor,
            Kind::BitwiseAndI64 => Self::And,
            Kind::BitwiseOrI64 => Self::Or,
            Kind::NearestIeeeFloatArithmetic { form } | Kind::ScalarFloatBinaryReg { form }
                if width == 4 && form.format == IeeeFloatFormat::Binary32 =>
            {
                match form.operation {
                    IeeeFloatArithmeticOperation::Add => Self::FloatAdd,
                    IeeeFloatArithmeticOperation::Subtract => Self::FloatSub,
                    IeeeFloatArithmeticOperation::Multiply => Self::FloatMul,
                    IeeeFloatArithmeticOperation::DirectedBinary { .. }
                    | IeeeFloatArithmeticOperation::DirectedSquareRoot { .. }
                    | IeeeFloatArithmeticOperation::DirectedFusedMultiplyAdd { .. }
                    | IeeeFloatArithmeticOperation::Divide
                    | IeeeFloatArithmeticOperation::Minimum
                    | IeeeFloatArithmeticOperation::Maximum
                    | IeeeFloatArithmeticOperation::Negate
                    | IeeeFloatArithmeticOperation::SquareRoot
                    | IeeeFloatArithmeticOperation::ConvertFormat
                    | IeeeFloatArithmeticOperation::FromInteger(_)
                    | IeeeFloatArithmeticOperation::TruncateToInteger { .. }
                    | IeeeFloatArithmeticOperation::MultiplyThenAdd
                    | IeeeFloatArithmeticOperation::FusedMultiplyAdd
                    | IeeeFloatArithmeticOperation::IsNan
                    | IeeeFloatArithmeticOperation::IsInfinite
                    | IeeeFloatArithmeticOperation::IsFinite
                    | IeeeFloatArithmeticOperation::IsNormal
                    | IeeeFloatArithmeticOperation::IsSubnormal
                    | IeeeFloatArithmeticOperation::Classify
                    | IeeeFloatArithmeticOperation::Compare(_) => return None,
                }
            }
            _ => return None,
        })
    }

    fn packed(
        self,
        width: u32,
        constraints: &SelectedConstraintKeys,
    ) -> Option<(Kind, RegisterConstraintKey)> {
        let keys = constraints;
        Some(match (self, width) {
            (Self::Add, 1) => (Kind::PackedAddU8x16Reg, keys.packed_add_u8x16_reg?),
            (Self::Add, 2) => (Kind::PackedAddI16x8Reg, keys.packed_add_i16x8_reg?),
            (Self::Add, 4) => (Kind::PackedAddU32x4Reg, keys.packed_add_u32x4_reg?),
            (Self::Add, 8) => (Kind::PackedAddU64x2Reg, keys.packed_add_u64x2_reg?),
            (Self::Sub, 1) => (Kind::PackedSubU8x16Reg, keys.packed_sub_u8x16_reg?),
            (Self::Sub, 2) => (Kind::PackedSubI16x8Reg, keys.packed_sub_i16x8_reg?),
            (Self::Sub, 4) => (Kind::PackedSubI32x4Reg, keys.packed_sub_i32x4_reg?),
            (Self::Sub, 8) => (Kind::PackedSubU64x2Reg, keys.packed_sub_u64x2_reg?),
            (Self::Mul, 2) => (Kind::PackedMulI16x8Reg, keys.packed_mul_i16x8_reg?),
            (Self::Mul, 4) => (Kind::PackedMulI32x4Reg, keys.packed_mul_i32x4_reg?),
            (Self::And, _) => (Kind::PackedBitAndU8x16Reg, keys.packed_bit_and_u8x16_reg?),
            (Self::Or, _) => (Kind::PackedBitOrU8x16Reg, keys.packed_bit_or_u8x16_reg?),
            (Self::Xor, _) => (Kind::PackedBitXorU64x2Reg, keys.packed_bit_xor_u64x2_reg?),
            (Self::FloatAdd, 4) => (Kind::PackedAddF32x4Reg, keys.packed_add_f32x4_reg?),
            (Self::FloatSub, 4) => (Kind::PackedSubF32x4Reg, keys.packed_sub_f32x4_reg?),
            (Self::FloatMul, 4) => (Kind::PackedMulF32x4Reg, keys.packed_mul_f32x4_reg?),
            _ => return None,
        })
    }
}

struct Pack {
    kind: Kind,
    key: RegisterConstraintKey,
    inputs: [VirtualRegisterId; 2],
    input_count: usize,
    scalar: usize,
    output: Option<VirtualRegisterId>,
    access: Option<SelectedMemoryAccess>,
}

#[derive(Default)]
struct ImplicitUnitSet {
    low_units: u128,
    overflow_units: Vec<u128>,
}

impl ImplicitUnitSet {
    fn insert(&mut self, unit: register_model::RegisterUnitId) {
        let word = usize::from(unit.0 / 128);
        let bit = 1u128 << (unit.0 % 128);
        if word == 0 {
            self.low_units |= bit;
        } else {
            if self.overflow_units.len() < word {
                self.overflow_units.resize(word, 0);
            }
            self.overflow_units[word - 1] |= bit;
        }
    }

    fn contains(&self, unit: register_model::RegisterUnitId) -> bool {
        let word = usize::from(unit.0 / 128);
        let bits = if word == 0 {
            self.low_units
        } else {
            self.overflow_units.get(word - 1).copied().unwrap_or(0)
        };
        bits & (1u128 << (unit.0 % 128)) != 0
    }
}

enum MemoryIndex<'a> {
    Direct(&'a [SelectedMemoryAccess]),
    Sorted(Vec<&'a SelectedMemoryAccess>),
}

impl<'a> MemoryIndex<'a> {
    fn new(accesses: &'a [SelectedMemoryAccess]) -> Self {
        if accesses.is_sorted_by_key(|access| access.instruction.0) {
            Self::Direct(accesses)
        } else {
            let mut sorted: Vec<_> = accesses.iter().collect();
            sorted.sort_unstable_by_key(|access| access.instruction.0);
            Self::Sorted(sorted)
        }
    }

    fn count(&self, id: selected_instructions::SelectedInstructionId) -> usize {
        match self {
            Self::Direct(accesses) => {
                let start = accesses.partition_point(|access| access.instruction.0 < id.0);
                accesses[start..].partition_point(|access| access.instruction == id)
            }
            Self::Sorted(accesses) => {
                let start = accesses.partition_point(|access| access.instruction.0 < id.0);
                accesses[start..].partition_point(|access| access.instruction == id)
            }
        }
    }

    fn single(
        &self,
        id: selected_instructions::SelectedInstructionId,
    ) -> Option<&'a SelectedMemoryAccess> {
        match self {
            Self::Direct(accesses) => {
                let start = accesses.partition_point(|access| access.instruction.0 < id.0);
                if accesses
                    .get(start)
                    .is_some_and(|access| access.instruction == id)
                    && !accesses
                        .get(start + 1)
                        .is_some_and(|access| access.instruction == id)
                {
                    Some(&accesses[start])
                } else {
                    None
                }
            }
            Self::Sorted(accesses) => {
                let start = accesses.partition_point(|access| access.instruction.0 < id.0);
                if accesses
                    .get(start)
                    .is_some_and(|access| access.instruction == id)
                    && !accesses
                        .get(start + 1)
                        .is_some_and(|access| access.instruction == id)
                {
                    Some(accesses[start])
                } else {
                    None
                }
            }
        }
    }
}

fn resolved_memory_origin(
    origin: selected_instructions::SelectedMemoryAccessOrigin,
    row: &SelectedInstruction,
    block: &selected_instructions::SelectedBlock,
) -> selected_instructions::SelectedMemoryAccessOrigin {
    // Independent statements have different operation IDs. A packed access
    // belongs to their common source block only when the instruction records
    // its own operation. apply() carries the complete union onto the store.
    if let selected_instructions::SelectedBlockOrigin::Source(source) = block.origin
        && let selected_instructions::SelectedMemoryAccessOrigin::Operation(operation) = origin
        && row.provenance.operations_slice().contains(&operation)
    {
        selected_instructions::SelectedMemoryAccessOrigin::Block(source)
    } else {
        origin
    }
}

// Instruction identities may have holes after earlier selection rewrites.
struct Facts<'a> {
    occurrences: Vec<u8>, // Total def+use count per virtual register; internal pack values must equal 2.
    producers: Box<[usize]>, // Most recent trailing definition per register, in block coordinates.
    memory: MemoryIndex<'a>, // Instruction-ID lookup into `function.memory_accesses`.
    anchors: Vec<(u32, VirtualRegisterId)>, // Sorted `(origin_instruction_id, vreg)` pairs that cannot lose their defining instruction.
    implicit_reads: ImplicitUnitSet, // Physical register units read implicitly anywhere in the function.
}

impl<'a> Facts<'a> {
    fn access_count(&self, id: selected_instructions::SelectedInstructionId) -> usize {
        self.memory.count(id)
    }

    fn single_memory(
        &self,
        row: &SelectedInstruction,
        block: &selected_instructions::SelectedBlock,
    ) -> Option<(
        &'a SelectedMemoryAccess,
        selected_instructions::SelectedMemoryAccessOrigin,
    )> {
        let access = self.memory.single(row.id)?;
        let origin = resolved_memory_origin(access.origin, row, block);
        Some((access, origin))
    }

    fn memory(
        &self,
        row: &SelectedInstruction,
        block: &selected_instructions::SelectedBlock,
    ) -> Option<SelectedMemoryAccess> {
        let (access, origin) = self.single_memory(row, block)?;
        let mut packed = access.clone();
        packed.origin = origin;
        Some(packed)
    }
}

// Inspect only a closed instruction window. Every instruction between the first
// leaf and the final store must belong to exactly one lane, and every internal
// register must occur exactly twice in the entire function (definition and use).
struct Window<'a> {
    function: &'a SelectedFunction,
    block: &'a selected_instructions::SelectedBlock,
    rows: &'a [SelectedInstruction],
    facts: &'a Facts<'a>,
    constraints: &'a SelectedConstraintKeys,
    catalog: &'a PreparedRegisterConstraintCatalog,
    store: &'a SelectedMemoryAccess,
    dst: VirtualRegisterId,
    width: u32,
    vec_class: RegisterClassId,
    load_base_class: RegisterClassId,
    start: usize,
    producer_count: usize,
}

fn operands_unpinned_and_untied(operands: &[selected_instructions::SelectedOperand]) -> bool {
    operands.iter().all(|operand| {
        operand.fixed_view.is_none() && operand.tied_to.is_none() && !operand.early_clobber
    })
}

fn constraint_operands_unpinned_and_untied(
    operands: &[register_model::RegisterOperandConstraint],
) -> bool {
    operands.iter().all(|operand| {
        operand.fixed_view.is_none() && operand.tied_to.is_none() && !operand.early_clobber
    })
}

impl Window<'_> {
    fn producer(&self, value: VirtualRegisterId) -> Option<usize> {
        let index = *self.facts.producers.get(value.0 as usize)?;
        // Reuse the dense index across blocks. A position left over from an
        // earlier block is never a definition unless this row defines value.
        let output = self.rows.get(index)?.operands.last()?;
        (output.access == RegisterOperandAccess::Def && output.virtual_register == value)
            .then_some(index)
    }

    fn trace(
        &mut self,
        value: VirtualRegisterId,
        before: usize,
        depth: usize,
        emit: bool,
        packs: &mut Vec<Pack>,
        tree_arena: &mut TreeArena,
    ) -> Option<u16> {
        if depth > MAX_TREE_DEPTH || *self.facts.occurrences.get(value.0 as usize)? != 2 {
            return None;
        }
        let index = self.producer(value)?;
        if index >= before {
            return None;
        }
        self.start = self.start.min(index);
        self.producer_count += 1;
        let row = &self.rows[index];
        let base = row.operands.first()?.virtual_register;
        if let Some((false, offset, size)) = row.kind.pointer_access() {
            if !matches!(
                row.kind,
                Kind::Load8 { .. }
                    | Kind::Load16 { .. }
                    | Kind::Load32 { .. }
                    | Kind::Load64 { .. }
            ) || size != self.width as usize
                || row.operands.len() != 2
                || row.operands[0].access != RegisterOperandAccess::Use
                || row.operands[1].access != RegisterOperandAccess::Def
                || !operands_unpinned_and_untied(&row.operands)
                || row.operands[0].class != self.load_base_class
                || self
                    .function
                    .virtual_registers
                    .get(base.0 as usize)
                    .is_none_or(|reg| reg.class != self.load_base_class)
            {
                return None;
            }
            let (access, origin) = self.facts.single_memory(row, self.block)?;
            if access.byte_offset != offset
                || access.byte_count != self.width
                || access.role != SelectedMemoryAccessRole::ReadPlace
            {
                return None;
            }
            // For a shared base, prove physical byte ranges disjoint. Distinct
            // pointers require exclusive structural parameter ownership.
            if base == self.dst {
                if access.place != self.store.place
                    || !(offset.checked_add(self.width)? <= self.store.byte_offset
                        || self.store.byte_offset.checked_add(16)? <= offset)
                {
                    return None;
                }
            } else if !selected_instruction_analyses::auto_vectorize::proves_stage03_disjointness(
                self.function.structural.as_ref(),
                self.store.place,
                &[access.place],
            ) {
                return None;
            }
            if emit {
                if !encodable_offset(offset) {
                    return None;
                }
                let mut packed_access = access.clone();
                packed_access.origin = origin;
                packs.push(Pack {
                    kind: Kind::PackedLoad128 {
                        byte_offset: offset,
                    },
                    key: self.constraints.packed_load_128?,
                    inputs: [base, base],
                    input_count: 1,
                    scalar: index,
                    output: Some(value),
                    access: Some(packed_access),
                });
            }
            return tree_arena.push(FlatTreeNode::Load {
                base,
                offset,
                place: access.place,
                origin,
            });
        }
        // Normalizing a wrapping result above the stored lane width is
        // redundant. Never look through a truncation within a wider lane.
        if matches!(
            (self.width, row.kind),
            (1, Kind::ZeroExtendU8 | Kind::SignExtendI8)
                | (2, Kind::ZeroExtendU16 | Kind::SignExtendI16)
                | (4, Kind::BitsToFloat32 | Kind::Float32ToBits)
        ) && row.operands.len() == 2
            && row.operands[0].access == RegisterOperandAccess::Use
            && row.operands[1].access == RegisterOperandAccess::Def
            && operands_unpinned_and_untied(&row.operands)
        {
            let tree = self.trace(base, index, depth + 1, emit, packs, tree_arena)?;
            if emit {
                packs.last_mut()?.output = Some(value);
            }
            return Some(tree);
        }
        let operator = Op::scalar(&row.kind, self.width)?;
        let (kind, key) = operator.packed(self.width, self.constraints)?;
        let packed =
            crate::instruction_selection::selection::constraints::row(self.catalog, key).ok()?;
        if packed.operands.len() != 3
            || packed.operands[0].access != RegisterOperandAccess::Use
            || packed.operands[1].access != RegisterOperandAccess::Use
            || packed.operands[2].access != RegisterOperandAccess::Def
            || !constraint_operands_unpinned_and_untied(&packed.operands)
            || packed
                .operands
                .iter()
                .any(|operand| operand.class != self.vec_class)
            || row.implicit_uses != packed.implicit_uses
            || !packed.clobbers.is_empty()
            || !packed.implicit_defs.is_empty()
        {
            return None;
        }
        if row.operands.len() != 3
            || row.operands[0].access != RegisterOperandAccess::Use
            || row.operands[1].access != RegisterOperandAccess::Use
            || row.operands[2].access != RegisterOperandAccess::Def
            || !operands_unpinned_and_untied(&row.operands)
        {
            return None;
        }
        let right_register = row.operands[1].virtual_register;
        let left = self.trace(base, index, depth + 1, emit, packs, tree_arena)?;
        let right = self.trace(right_register, index, depth + 1, emit, packs, tree_arena)?;
        if emit {
            packs.push(Pack {
                kind,
                key,
                inputs: [base, right_register],
                input_count: 2,
                scalar: index,
                output: Some(value),
                access: None,
            });
        }
        tree_arena.push(FlatTreeNode::Binary {
            op: operator,
            left,
            right,
        })
    }
}

struct Candidate {
    start: usize,
    end: usize,
    packs: Vec<Pack>,
}

// The AArch64 packed form accepts a signed unscaled displacement or an
// unsigned, 12-bit scaled displacement. These offsets also fit x86 disp32.
fn encodable_offset(offset: u32) -> bool {
    offset <= 255 || (offset.is_multiple_of(16) && offset / 16 <= 4095)
}

fn candidate(
    function: &SelectedFunction,
    block: usize,
    store: usize,
    facts: &Facts,
    catalog: &PreparedRegisterConstraintCatalog,
    constraints: &SelectedConstraintKeys,
    tree_arena: &mut TreeArena,
) -> Option<Candidate> {
    let packed_load_row = crate::instruction_selection::selection::constraints::row(
        catalog,
        constraints.packed_load_128?,
    )
    .ok()?;
    let packed_store_row = crate::instruction_selection::selection::constraints::row(
        catalog,
        constraints.packed_store_128?,
    )
    .ok()?;
    if packed_load_row.operands.len() != 2
        || packed_load_row.operands[0].access != RegisterOperandAccess::Use
        || packed_load_row.operands[1].access != RegisterOperandAccess::Def
        || !constraint_operands_unpinned_and_untied(&packed_load_row.operands)
        || !packed_load_row.implicit_uses.is_empty()
        || !packed_load_row.implicit_defs.is_empty()
        || !packed_load_row.clobbers.is_empty()
        || packed_store_row.operands.len() != 2
        || packed_store_row.operands[0].access != RegisterOperandAccess::Use
        || packed_store_row.operands[1].access != RegisterOperandAccess::Use
        || !constraint_operands_unpinned_and_untied(&packed_store_row.operands)
        || !packed_store_row.implicit_uses.is_empty()
        || !packed_store_row.implicit_defs.is_empty()
        || !packed_store_row.clobbers.is_empty()
        || packed_store_row.operands[1].class != packed_load_row.operands[1].class
    {
        return None;
    }
    let load_base_class = packed_load_row.operands[0].class;
    let store_base_class = packed_store_row.operands[0].class;
    let vec_class = packed_load_row.operands[1].class;

    let rows = &function.blocks[block].instructions;
    let first = &rows[store];
    let (true, offset, size) = first.kind.pointer_access()? else {
        return None;
    };
    if !matches!(first.kind, Kind::Store { .. })
        || !matches!(size, 1 | 2 | 4 | 8)
        || first.operands.len() != 2
        || first.operands[0].access != RegisterOperandAccess::Use
        || first.operands[1].access != RegisterOperandAccess::Use
        || !operands_unpinned_and_untied(&first.operands)
        || first.operands[0].class != store_base_class
        || !encodable_offset(offset)
        || offset.checked_add(PACK_BYTES as u32).is_none()
    {
        return None;
    }
    let lanes = PACK_BYTES / size;
    let stores = rows.get(store..store.checked_add(lanes)?)?;
    let base = first.operands[0].virtual_register;
    if function
        .virtual_registers
        .get(base.0 as usize)
        .is_none_or(|reg| reg.class != store_base_class)
    {
        return None;
    }
    let width = size as u32;
    let first_access = facts.memory(first, &function.blocks[block])?;
    if first_access.role != SelectedMemoryAccessRole::WritePlace
        || first_access.byte_offset != offset
        || first_access.byte_count != width
    {
        return None;
    }
    for (lane, row) in stores.iter().enumerate().skip(1) {
        let displacement = lane as u32 * width;
        let expected_offset = offset.checked_add(displacement)?;
        if !matches!(row.kind, Kind::Store { .. })
            || row.kind.pointer_access() != Some((true, expected_offset, size))
            || row.operands.len() != 2
            || row.operands[0].access != RegisterOperandAccess::Use
            || row.operands[1].access != RegisterOperandAccess::Use
            || !operands_unpinned_and_untied(&row.operands)
            || row.operands[0].class != store_base_class
            || row.operands[0].virtual_register != base
        {
            return None;
        }
        let (access, origin) = facts.single_memory(row, &function.blocks[block])?;
        if access.role != SelectedMemoryAccessRole::WritePlace
            || access.place != first_access.place
            || origin != first_access.origin
            || access.byte_offset != expected_offset
            || access.byte_count != width
        {
            return None;
        }
    }
    tree_arena.clear();
    let mut window = Window {
        function,
        block: &function.blocks[block],
        rows: &rows[..store],
        facts,
        catalog,
        constraints,
        store: &first_access,
        dst: base,
        width,
        vec_class,
        load_base_class,
        start: store,
        producer_count: 0,
    };
    let mut packs = Vec::new();
    let mut pattern: Option<u16> = None;
    for (lane, row) in stores.iter().enumerate() {
        let displacement = lane as u32 * width;
        let tree = window.trace(
            row.operands[1].virtual_register,
            store,
            0,
            lane == 0,
            &mut packs,
            tree_arena,
        )?;
        if let Some(pattern) = pattern {
            if !tree_arena.matches_lane(pattern, tree, displacement) {
                return None;
            }
        } else {
            if !tree_arena.is_binary(tree) {
                return None;
            }
            pattern = Some(tree);
        }
    }
    // Each admitted producer has one definition and exactly one use, and
    // trace follows strictly earlier rows. The lane trees are therefore
    // disjoint. Counting their rows proves closure without scanning a prefix
    // or clearing a block-sized bitmap for every candidate.
    let start = window.start;
    if window.producer_count != store - start {
        return None;
    }
    let end = store + lanes;
    // Keep proof, edge and inline boundaries outside the pack. Operation
    // charges are transferred in source order to the single packed store.
    // Refuse any implicit machine state consumed elsewhere, including flags
    // carried into another block. Explicit operands alone do not describe it.
    if rows[start..end].iter().any(|row| {
        (Op::scalar(&row.kind, width).is_none() && !row.implicit_uses.is_empty())
            || row
                .clobbers
                .iter()
                .chain(&row.implicit_defs)
                .any(|unit| facts.implicit_reads.contains(*unit))
    }) {
        return None;
    }
    if rows[start..end].iter().any(|row| {
        !row.provenance.edges_slice().is_empty()
            || row.provenance.has_any_obligations()
            || row.provenance.inlined_machine().is_some()
    }) {
        return None;
    }
    for row in &rows[start..end] {
        let expected = usize::from(row.kind.pointer_access().is_some());
        if facts.access_count(row.id) != expected {
            return None;
        }
        let first = facts.anchors.partition_point(|(id, _)| *id < row.id.0);
        for (_, reg) in facts.anchors[first..]
            .iter()
            .take_while(|(id, _)| *id == row.id.0)
        {
            if !row
                .operands
                .iter()
                .any(|operand| operand.access.writes() && operand.virtual_register == *reg)
            {
                return None;
            }
        }
    }
    // Every row in the closed producer interval has one trailing definition,
    // so the same index can check that all addresses are live on entry.
    if window.producer(base).is_some_and(|index| index >= start) {
        return None;
    }
    for pack in &packs {
        if let Some(load) = &pack.access {
            load.byte_offset.checked_add(PACK_BYTES as u32)?;
            if window
                .producer(pack.inputs[0])
                .is_some_and(|index| index >= start)
            {
                return None;
            }
        }
    }
    packs.push(Pack {
        kind: Kind::PackedStore128 {
            byte_offset: offset,
        },
        key: constraints.packed_store_128?,
        inputs: [base, first.operands[1].virtual_register],
        input_count: 2,
        scalar: store,
        output: None,
        access: Some(first_access),
    });
    // Closed packs require no insert/extract instructions.
    (packs.len() < end - start).then_some(Candidate { start, end, packs })
}

fn block_has_adjacent_slp_stores(block: &selected_instructions::SelectedBlock) -> bool {
    block.instructions.windows(2).any(|window| {
        let first = &window[0];
        let second = &window[1];
        let Some((true, offset, size)) = first.kind.pointer_access() else {
            return false;
        };
        if !matches!(first.kind, Kind::Store { .. })
            || !matches!(second.kind, Kind::Store { .. })
            || !matches!(size, 1 | 2 | 4 | 8)
            || !encodable_offset(offset)
            || first.operands.len() != 2
            || second.operands.len() != 2
            || first.operands[0].virtual_register != second.operands[0].virtual_register
        {
            return false;
        }
        let Some(next_offset) = offset.checked_add(size as u32) else {
            return false;
        };
        second.kind.pointer_access() == Some((true, next_offset, size))
    })
}

pub(crate) fn vectorize(
    function: &mut SelectedFunction,
    constraints: &SelectedConstraintKeys,
    catalog: &PreparedRegisterConstraintCatalog,
) -> Result<(), SelectedInstructionError> {
    if constraints.packed_load_128.is_none()
        || constraints.packed_store_128.is_none()
        || function.memory_accesses.len() < 6
    {
        return Ok(());
    }
    let mut settlement_blocks: Vec<selected_instructions::SelectedBlockId> =
        if function.boundary_settlements.is_empty() {
            Vec::new()
        } else {
            function
                .boundary_settlements
                .iter()
                .map(|settlement| settlement.block)
                .collect()
        };
    if !settlement_blocks.is_sorted() {
        settlement_blocks.sort_unstable();
    }
    settlement_blocks.dedup();
    let candidate_blocks: Vec<u32> = function
        .blocks
        .iter()
        .enumerate()
        .filter_map(|(block_index, block)| {
            let has_settlement =
                !settlement_blocks.is_empty() && settlement_blocks.binary_search(&block.id).is_ok();
            (!has_settlement && block_has_adjacent_slp_stores(block))
                .then(|| u32::try_from(block_index).ok())
                .flatten()
        })
        .collect();
    if candidate_blocks.is_empty() {
        return Ok(());
    }
    if function.blocks.iter().any(|block| {
        crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(
            &block.terminator,
        )
        .into_iter()
        .any(|successor| {
            !successor.structural_bindings.is_empty() || successor.structural_case.is_some()
        })
    }) {
        return Ok(());
    }
    let mut occurrences = vec![0u8; function.virtual_registers.len()];
    let mut implicit_reads = ImplicitUnitSet::default();
    for virtual_register in &function.virtual_registers {
        if (virtual_register.origin.is_entry_defined()
            || virtual_register.entry_fixed_view.is_some())
            && let Some(slot) = occurrences.get_mut(virtual_register.id.0 as usize)
        {
            *slot = slot.saturating_add(1);
        }
        if let VirtualRegisterOrigin::SpillAddress { register, .. } = virtual_register.origin {
            if let Some(slot) = occurrences.get_mut(register.0 as usize) {
                *slot = slot.saturating_add(1);
            }
            if let Some(slot) = occurrences.get_mut(virtual_register.id.0 as usize) {
                *slot = slot.saturating_add(1);
            }
        }
    }
    for row in function.instructions_and_terminators() {
        for unit in &row.implicit_uses {
            implicit_reads.insert(*unit);
        }
        for operand in &row.operands {
            if let Some(slot) = occurrences.get_mut(operand.virtual_register.0 as usize) {
                *slot = slot.saturating_add(1);
            }
        }
    }
    for block in function.blocks.iter() {
        for successor in crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(&block.terminator) {
            for binding in &successor.bindings {
                if let SelectedValueTransport::Registers {
                    argument,
                    parameter,
                } = binding.transport
                {
                    if let Some(slot) = occurrences.get_mut(argument.0 as usize) {
                        *slot = slot.saturating_add(1);
                    }
                    if let Some(slot) = occurrences.get_mut(parameter.0 as usize) {
                        *slot = slot.saturating_add(1);
                    }
                }
            }
        }
    }
    let memory = MemoryIndex::new(&function.memory_accesses);
    let mut anchors: Vec<_> = function
        .virtual_registers
        .iter()
        .filter(|row| occurrences[row.id.0 as usize] != 0)
        .filter_map(|row| Some((row.origin.origin_instruction()?.0, row.id)))
        .collect();
    if !anchors.is_sorted_by_key(|(instruction_id, _)| *instruction_id) {
        anchors.sort_unstable_by_key(|(instruction_id, _)| *instruction_id);
    }
    let mut facts = Facts {
        producers: vec![usize::MAX; occurrences.len()].into_boxed_slice(),
        occurrences,
        memory,
        anchors,
        implicit_reads,
    };
    let mut plans = Vec::new();
    let mut tree_arena = TreeArena::default();
    for block_u32 in candidate_blocks {
        let block = block_u32 as usize;
        let mut previous_end = 0;
        let rows = &function.blocks[block].instructions;
        for (store, row) in rows.iter().enumerate() {
            if let Some(output) = row.operands.last()
                && output.access == RegisterOperandAccess::Def
                && let Some(slot) = facts.producers.get_mut(output.virtual_register.0 as usize)
            {
                *slot = store;
            }
            // Only the first store in a run can follow a closed tree. A
            // previous store cannot be a scalar producer for the next pack.
            if store == 0
                || !matches!(row.kind, Kind::Store { .. })
                || matches!(rows[store - 1].kind, Kind::Store { .. })
            {
                continue;
            }
            if let Some(plan) = candidate(
                function,
                block,
                store,
                &facts,
                catalog,
                constraints,
                &mut tree_arena,
            ) && plan.start >= previous_end
            {
                previous_end = plan.end;
                plans.push((block, plan));
            }
        }
    }
    drop(facts);
    apply(function, plans, catalog)
}

const SLP_LOOKUP_INLINE_THRESHOLD: usize = 16;

fn slp_hash_u64(raw: u64) -> usize {
    let mixed = raw
        .wrapping_mul(0x9E37_79B9_7F4A_7C15)
        .rotate_left(27)
        .wrapping_mul(0xBF58_476D_1CE4_E5B9);
    (mixed ^ (mixed >> 31)) as usize
}

const EMPTY_SLOT: u32 = u32::MAX;

struct SlpUniqueList<T> {
    items: Vec<T>,
    slots: Vec<u32>,
}

impl<T> Default for SlpUniqueList<T> {
    fn default() -> Self {
        Self {
            items: Vec::new(),
            slots: Vec::new(),
        }
    }
}

impl<T: Copy + Eq> SlpUniqueList<T> {
    fn insert(&mut self, value: T, key_of: impl Fn(T) -> u64) {
        if self.slots.is_empty() {
            if self.items.contains(&value) {
                return;
            }
            self.items.push(value);
            if self.items.len() > SLP_LOOKUP_INLINE_THRESHOLD {
                let capacity = self
                    .items
                    .len()
                    .saturating_mul(2)
                    .max(SLP_LOOKUP_INLINE_THRESHOLD * 2)
                    .next_power_of_two();
                self.rebuild(capacity, &key_of);
            }
            return;
        }
        let mask = self.slots.len() - 1;
        let mut slot_position = slp_hash_u64(key_of(value)) & mask;
        loop {
            let entry_slot = self.slots[slot_position];
            if entry_slot == EMPTY_SLOT {
                let entry_index = self.items.len();
                let next_slot =
                    u32::try_from(entry_index).expect("SLP unique list exceeded u32 index limit");
                assert!(
                    next_slot != EMPTY_SLOT,
                    "SLP unique list exceeded u32 index limit"
                );
                self.items.push(value);
                if self.items.len().saturating_mul(4) >= self.slots.len().saturating_mul(3) {
                    self.rebuild(self.slots.len().saturating_mul(2), &key_of);
                } else {
                    self.slots[slot_position] = next_slot;
                }
                return;
            }
            if self.items[entry_slot as usize] == value {
                return;
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn rebuild(&mut self, capacity: usize, key_of: &impl Fn(T) -> u64) {
        let mask = capacity - 1;
        let mut slots: Vec<u32> = vec![EMPTY_SLOT; capacity];
        for (entry_index, &item) in self.items.iter().enumerate() {
            let entry_slot =
                u32::try_from(entry_index).expect("SLP unique list exceeded u32 index limit");
            assert!(
                entry_slot != EMPTY_SLOT,
                "SLP unique list exceeded u32 index limit"
            );
            let mut slot_position = slp_hash_u64(key_of(item)) & mask;
            while slots[slot_position] != EMPTY_SLOT {
                slot_position = (slot_position + 1) & mask;
            }
            slots[slot_position] = entry_slot;
        }
        self.slots = slots;
    }

    fn into_vec(self) -> Vec<T> {
        self.items
    }
}

struct PackedRegisterTable {
    entries: Vec<(VirtualRegisterId, VirtualRegisterId)>,
    slots: Vec<u32>,
}

impl PackedRegisterTable {
    fn with_capacity(capacity: usize) -> Self {
        Self {
            entries: Vec::with_capacity(capacity),
            slots: Vec::new(),
        }
    }

    fn insert(&mut self, original: VirtualRegisterId, packed: VirtualRegisterId) {
        let entry_index = self.entries.len();
        self.entries.push((original, packed));
        if self.entries.len() <= SLP_LOOKUP_INLINE_THRESHOLD {
            return;
        }
        if self.slots.is_empty() {
            let capacity = self
                .entries
                .len()
                .saturating_mul(2)
                .max(SLP_LOOKUP_INLINE_THRESHOLD * 2)
                .next_power_of_two();
            self.rebuild(capacity);
        } else if self.entries.len().saturating_mul(4) >= self.slots.len().saturating_mul(3) {
            self.rebuild(self.slots.len().saturating_mul(2));
        } else {
            Self::insert_slot(&self.entries, &mut self.slots, original, entry_index);
        }
    }

    fn insert_slot(
        entries: &[(VirtualRegisterId, VirtualRegisterId)],
        slots: &mut [u32],
        original: VirtualRegisterId,
        entry_index: usize,
    ) {
        let entry_slot =
            u32::try_from(entry_index).expect("packed register table exceeded u32 index limit");
        assert!(
            entry_slot != EMPTY_SLOT,
            "packed register table exceeded u32 index limit"
        );
        let mask = slots.len() - 1;
        let mut slot_position = slp_hash_u64(u64::from(original.0)) & mask;
        loop {
            let existing_slot = slots[slot_position];
            if existing_slot == EMPTY_SLOT {
                slots[slot_position] = entry_slot;
                return;
            }
            if entries[existing_slot as usize].0 == original {
                // Preserve first-match semantics.
                return;
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn rebuild(&mut self, capacity: usize) {
        let mut slots: Vec<u32> = vec![EMPTY_SLOT; capacity];
        for (entry_index, &(original, _)) in self.entries.iter().enumerate() {
            Self::insert_slot(&self.entries, &mut slots, original, entry_index);
        }
        self.slots = slots;
    }

    fn get(&self, original: VirtualRegisterId) -> Option<VirtualRegisterId> {
        if self.slots.is_empty() {
            return self
                .entries
                .iter()
                .find(|&&(existing, _)| existing == original)
                .map(|&(_, packed)| packed);
        }
        let mask = self.slots.len() - 1;
        let mut slot_position = slp_hash_u64(u64::from(original.0)) & mask;
        loop {
            let entry_slot = self.slots[slot_position];
            if entry_slot == EMPTY_SLOT {
                return None;
            }
            let (existing, packed) = self.entries[entry_slot as usize];
            if existing == original {
                return Some(packed);
            }
            slot_position = (slot_position + 1) & mask;
        }
    }
}

fn apply(
    function: &mut SelectedFunction,
    mut plans: Vec<(usize, Candidate)>,
    catalog: &PreparedRegisterConstraintCatalog,
) -> Result<(), SelectedInstructionError> {
    // Windows cannot overlap because no producer may be a store. Write each
    // shorter replacement into its own span, compact once per changed block,
    // and update the function's memory table once for all accepted windows.
    let mut removed = Vec::new();
    let mut replaced_accesses = StampSet::new();
    let mut memory = Vec::new();
    while let Some((block, plan)) = plans.pop() {
        let span = plan.start..plan.end;
        if let Some(output) = render(function, block, plan, catalog, &mut memory)? {
            let rows = &mut function.blocks[block].instructions;
            removed.resize(rows.len(), false);
            removed[span.start + output.len()..span.end].fill(true);
            for row in &rows[span.clone()] {
                if row.kind.pointer_access().is_some() {
                    replaced_accesses.insert(row.id.0);
                }
            }
            for (row, replacement) in rows[span].iter_mut().zip(output) {
                *row = replacement;
            }
        }
        if !removed.is_empty() && plans.last().is_none_or(|(next, _)| *next != block) {
            let mut flags = removed.drain(..);
            function.blocks[block]
                .instructions
                .retain(|_| !flags.next().expect("one SLP removal flag per instruction"));
        }
    }
    if !memory.is_empty() {
        function
            .memory_accesses
            .retain(|access| !replaced_accesses.contains(access.instruction.0));
        function.memory_accesses.extend(memory);
    }
    Ok(())
}

fn render(
    function: &mut SelectedFunction,
    block: usize,
    plan: Candidate,
    catalog: &PreparedRegisterConstraintCatalog,
    memory: &mut Vec<SelectedMemoryAccess>,
) -> Result<Option<Vec<SelectedInstruction>>, SelectedInstructionError> {
    let integer_type = ScalarType::Integer(
        IntegerType::new(IntegerSign::Unsigned, 128)
            .map_err(|_| SelectedInstructionError::custody())?,
    );
    let mut registers = PackedRegisterTable::with_capacity(plan.packs.len());
    let mut output = Vec::with_capacity(plan.packs.len());
    let mut provenance_operations = SlpUniqueList::default();
    let mut provenance_values = SlpUniqueList::default();
    let mut provenance = selected_instructions::SelectedInstructionProvenance::default();
    for row in &function.blocks[block].instructions[plan.start..plan.end] {
        provenance.extend_work(row.provenance.work_slice().iter().copied());
        for &operand in row.provenance.operations_slice() {
            provenance_operations.insert(operand, |id| id.get());
        }
        for &value in row.provenance.values_slice() {
            provenance_values.insert(value, |id| id.get());
        }
    }
    provenance.set_operations(provenance_operations.into_vec());
    provenance.set_values(provenance_values.into_vec());
    // Never coalesce duplicate charges or lose the identity of a work site.
    if !provenance.work_settles_only_claimed_sites() {
        return Ok(None);
    }
    for pack in plan.packs {
        let row = &function.blocks[block].instructions[pack.scalar];
        let id = row.id;
        let mut inputs = [VirtualRegisterId(0); 3];
        let mut input_count = pack.input_count;
        for slot_index in 0..input_count {
            let mut register = pack.inputs[slot_index];
            if let Some(packed) = registers.get(register) {
                register = packed;
            }
            inputs[slot_index] = register;
        }
        let store = matches!(pack.kind, Kind::PackedStore128 { .. });
        if let Some(old) = pack.output {
            let operand = input_count;
            let reg = VirtualRegisterId(
                u32::try_from(function.virtual_registers.len())
                    .map_err(|_| SelectedInstructionError::custody())?,
            );
            let class =
                crate::instruction_selection::selection::constraints::row(catalog, pack.key)?
                    .operands[operand]
                    .class;
            function.virtual_registers.push(VirtualRegister {
                id: reg,
                scalar_type: integer_type,
                class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: id,
                    operand: operand as u16,
                },
                definition_site: None,
                entry_fixed_view: None,
            });
            inputs[input_count] = reg;
            input_count += 1;
            registers.insert(old, reg);
        }
        output.push(instruction(
            id,
            pack.kind,
            pack.key,
            &inputs[..input_count],
            if store {
                std::mem::take(&mut provenance)
            } else {
                Default::default()
            },
            catalog,
        )?);
        if let Some(mut access) = pack.access {
            access.byte_count = 16;
            memory.push(access);
        }
    }
    Ok(Some(output))
}

#[cfg(test)]
mod tests {
    use super::*;
    use selected_instructions::{
        SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedFunctionContracts,
        SelectedInstructionId, SelectedInvariantScratch, SelectedMemoryAccessOrigin,
        SelectedTerminator, verify_selected_function_invariants_with_scratch,
    };
    use semantic_vocabulary::{BlockId, EdgeId, MachineId, PlaceId, ValueId};

    type Fixture = (
        SelectedFunction,
        SelectedConstraintKeys,
        PreparedRegisterConstraintCatalog,
    );

    fn fixture(width: u8, swap: bool, chain: bool) -> Fixture {
        operation_fixture(
            target::NativeTarget::linux_arm64(),
            width,
            swap,
            chain,
            Kind::WrappingAddI64,
            1,
        )
    }

    fn operation_fixture(
        target: target::NativeTarget,
        width: u8,
        swap: bool,
        chain: bool,
        operation: Kind,
        window_count: usize,
    ) -> Fixture {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "test dispatches over full 595+ variant SelectedInstructionKind ISA catalog"
        )]
        let key = match operation {
            Kind::WrappingAddI64 => keys.add_i64,
            Kind::WrappingSubtractI64
            | Kind::BitwiseXorI64
            | Kind::BitwiseOrI64
            | Kind::BitwiseAndI64 => keys.subtract_i64,
            Kind::WrappingMultiplyI64 => keys.multiply_i64,
            _ => unreachable!(),
        };
        let catalog = env.constraints().clone();
        let constraints = keys.clone();
        let base = VirtualRegisterId(0);
        let integer_type =
            ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let class =
            crate::instruction_selection::selection::constraints::row(&catalog, keys.add_i64)
                .unwrap()
                .operands[0]
                .class;
        let mut registers = vec![VirtualRegister {
            id: base,
            scalar_type: integer_type,
            class,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        }];
        let mut rows = Vec::new();
        let mut stores = Vec::new();
        let mut accesses = Vec::new();
        let place = PlaceId::new(1).unwrap();
        let block = BlockId::new(1).unwrap();
        let mut add = |kind: Kind, key, mut inputs: Vec<_>, store: bool| {
            let id = SelectedInstructionId(rows.len() as u32);
            let register = VirtualRegisterId(registers.len() as u32);
            if !store {
                registers.push(VirtualRegister {
                    id: register,
                    scalar_type: integer_type,
                    class,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: id,
                        operand: inputs.len() as u16,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                });
                inputs.push(register);
            }
            if let Some((write, byte_offset, byte_size)) = kind.pointer_access() {
                accesses.push(SelectedMemoryAccess {
                    instruction: id,
                    origin: SelectedMemoryAccessOrigin::Block(block),
                    place,
                    byte_offset,
                    byte_count: byte_size as u32,
                    role: if write {
                        SelectedMemoryAccessRole::WritePlace
                    } else {
                        SelectedMemoryAccessRole::ReadPlace
                    },
                });
            }
            rows.push(instruction(id, kind, key, &inputs, Default::default(), &catalog).unwrap());
            register
        };
        let lanes = PACK_BYTES / usize::from(width);
        for lane_index in 0..lanes * window_count {
            let lane = lane_index % lanes;
            let offset = lane as u32 * u32::from(width);
            let mut load = |byte_offset| {
                let (kind, key) = match width {
                    1 => (Kind::Load8 { byte_offset }, keys.load8.unwrap()),
                    2 => (Kind::Load16 { byte_offset }, keys.load16.unwrap()),
                    4 => (Kind::Load32 { byte_offset }, keys.load32.unwrap()),
                    8 => (Kind::Load64 { byte_offset }, keys.load64.unwrap()),
                    _ => unreachable!(),
                };
                add(kind, key, vec![base], false)
            };
            let first_load = load(offset);
            let second_load = load(16 + offset);
            let extra = chain.then(|| (load(48 + offset), load(64 + offset)));
            let operands = if swap && lane % 2 == 1 {
                vec![second_load, first_load]
            } else {
                vec![first_load, second_load]
            };
            let result = add(operation, key, operands, false);
            let result = if width == 1
                && matches!(operation, Kind::WrappingAddI64 | Kind::WrappingSubtractI64)
            {
                add(
                    Kind::ZeroExtendU8,
                    keys.extend_integer_word,
                    vec![result],
                    false,
                )
            } else {
                result
            };
            stores.push(if let Some((extra_left, extra_right)) = extra {
                let right = if width == 1 {
                    let sum = add(
                        Kind::WrappingAddI64,
                        keys.add_i64,
                        vec![extra_left, extra_right],
                        false,
                    );
                    add(
                        Kind::ZeroExtendU8,
                        keys.extend_integer_word,
                        vec![sum],
                        false,
                    )
                } else {
                    add(
                        Kind::WrappingMultiplyI64,
                        keys.multiply_i64,
                        vec![extra_left, extra_right],
                        false,
                    )
                };
                let arguments = if swap && lane % 2 == 1 {
                    vec![right, result]
                } else {
                    vec![result, right]
                };
                add(Kind::BitwiseXorI64, keys.subtract_i64, arguments, false)
            } else {
                result
            });
            if lane + 1 == lanes {
                for (store_index, store_value) in stores.drain(..).enumerate() {
                    add(
                        Kind::Store {
                            byte_offset: 32 + store_index as u32 * u32::from(width),
                            byte_size: width,
                        },
                        keys.store.unwrap(),
                        vec![base, store_value],
                        true,
                    );
                }
            }
        }
        let return_instruction = instruction(
            SelectedInstructionId(rows.len() as u32),
            Kind::ReturnUnit,
            keys.return_unit,
            &[],
            Default::default(),
            &catalog,
        )
        .unwrap();
        let function = SelectedFunction {
            contracts: std::sync::Arc::new(SelectedFunctionContracts {
                payloads: Default::default(),
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                structural: None,
                structural_block_parameters: vec![],
                local_storage_slots: vec![],
                outgoing_arguments: vec![],
                calls: vec![],
                normalized_foreign_calls: vec![],
                memory_accesses: accesses,
                boundary_settlements: vec![],
                virtual_registers: registers,
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(block),
                instructions: rows,
                terminator: SelectedTerminator::Return {
                    instruction: return_instruction,
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            }]
            .into(),
        };
        (function, constraints, catalog)
    }

    #[test]
    fn contiguous_stores_pack_and_preserve_selected_invariants() {
        for (width, kind) in [
            (2, Kind::PackedAddI16x8Reg),
            (4, Kind::PackedAddU32x4Reg),
            (8, Kind::PackedAddU64x2Reg),
        ] {
            for swap in [false, true] {
                let (mut function, constraints, catalog) = fixture(width, swap, false);
                let before: Vec<_> = function.instructions().map(|row| row.kind).collect();
                vectorize(&mut function, &constraints, &catalog).unwrap();
                let after: Vec<_> = function.instructions().map(|row| row.kind).collect();
                assert_eq!(
                    after,
                    [
                        Kind::PackedLoad128 { byte_offset: 0 },
                        Kind::PackedLoad128 { byte_offset: 16 },
                        kind,
                        Kind::PackedStore128 { byte_offset: 32 }
                    ]
                );
                verify_selected_function_invariants_with_scratch(
                    &function,
                    &mut SelectedInvariantScratch::new(),
                )
                .unwrap();
                if width == 4 && swap {
                    println!("before {before:?}\nafter {after:?}");
                }
            }
        }
    }

    #[test]
    fn byte_packs_preserve_lane_order_and_wrapping_semantics() {
        let target = target::NativeTarget::macos_arm64();
        for (operation, packed) in [
            (Kind::WrappingAddI64, Kind::PackedAddU8x16Reg),
            (Kind::WrappingSubtractI64, Kind::PackedSubU8x16Reg),
            (Kind::BitwiseXorI64, Kind::PackedBitXorU64x2Reg),
            (Kind::BitwiseAndI64, Kind::PackedBitAndU8x16Reg),
            (Kind::BitwiseOrI64, Kind::PackedBitOrU8x16Reg),
        ] {
            let swap = operation != Kind::WrappingSubtractI64;
            let (mut function, constraints, catalog) =
                operation_fixture(target, 1, swap, false, operation, 1);
            vectorize(&mut function, &constraints, &catalog).unwrap();
            assert!(function.instructions().map(|row| row.kind).eq([
                Kind::PackedLoad128 { byte_offset: 0 },
                Kind::PackedLoad128 { byte_offset: 16 },
                packed,
                Kind::PackedStore128 { byte_offset: 32 },
            ]));
            verify_selected_function_invariants_with_scratch(
                &function,
                &mut SelectedInvariantScratch::new(),
            )
            .unwrap();
        }
    }

    #[test]
    fn packs_long_byte_trees_around_a_window_with_a_gap() {
        for target in [
            target::NativeTarget::linux_arm64(),
            target::NativeTarget::windows_x64(),
        ] {
            let (mut function, constraints, catalog) =
                operation_fixture(target, 1, true, true, Kind::WrappingAddI64, 4);
            // Each lane has four loads, two normalized adds and one xor.
            let rows = &mut function.blocks[0].instructions;
            let window = rows.len() / 4;
            assert_eq!(window - PACK_BYTES, 144);
            // Interleave the two middle windows. The second now lacks a
            // contiguous store and the third has a store among its producers.
            rows.swap(2 * window - 1, 2 * window);
            let unchanged = rows[window..3 * window].to_vec();
            vectorize(&mut function, &constraints, &catalog).unwrap();
            let rows = &function.blocks[0].instructions;
            let packed = [
                Kind::PackedLoad128 { byte_offset: 0 },
                Kind::PackedLoad128 { byte_offset: 16 },
                Kind::PackedAddU8x16Reg,
                Kind::PackedLoad128 { byte_offset: 48 },
                Kind::PackedLoad128 { byte_offset: 64 },
                Kind::PackedAddU8x16Reg,
                Kind::PackedBitXorU64x2Reg,
                Kind::PackedStore128 { byte_offset: 32 },
            ];
            assert_eq!(rows.len(), 2 * packed.len() + unchanged.len());
            assert!(
                rows.iter()
                    .take(packed.len())
                    .map(|row| row.kind)
                    .eq(packed)
            );
            assert_eq!(&rows[packed.len()..rows.len() - packed.len()], unchanged);
            assert!(
                rows[rows.len() - packed.len()..]
                    .iter()
                    .map(|row| row.kind)
                    .eq(packed)
            );
            assert_eq!(function.memory_accesses.len(), 2 * 5 + 2 * 5 * PACK_BYTES);
            verify_selected_function_invariants_with_scratch(
                &function,
                &mut SelectedInvariantScratch::new(),
            )
            .unwrap();
        }
    }

    #[test]
    fn packs_independent_statements_only_with_recorded_source_operations() {
        use semantic_vocabulary::OperationId;
        for missing_origin in [None, Some(0), Some(32)] {
            let (mut function, constraints, catalog) = fixture(1, false, false);
            for index in 0..function.memory_accesses.len() {
                let access = &mut function.memory_accesses[index];
                let operation = OperationId::new(u64::from(access.instruction.0) + 1).unwrap();
                access.origin = SelectedMemoryAccessOrigin::Operation(operation);
                if Some(index) != missing_origin {
                    let instruction = access.instruction.0 as usize;
                    let provenance = &mut function.blocks[0].instructions[instruction].provenance;
                    provenance.extend_operations([operation]);
                    provenance.push_work(operation_evidence::provenance::WorkSettlement {
                        site: operation_evidence::provenance::PsiProvenance::Operation(operation),
                        units: 1,
                    });
                }
            }
            let before = function.clone();
            vectorize(&mut function, &constraints, &catalog).unwrap();
            if missing_origin.is_some() {
                assert_eq!(function, before);
            } else {
                let block = &function.blocks[0];
                assert_eq!(block.instructions.len(), 4);
                assert_eq!(function.memory_accesses.len(), 3);
                assert!(function.memory_accesses.iter().all(|access| access.origin
                    == SelectedMemoryAccessOrigin::Block(block.source_block())));
                let sources = block.instructions[3].provenance.operations_slice();
                assert_eq!(sources.len(), 48);
                assert!(
                    block.instructions[3]
                        .provenance
                        .work_slice()
                        .iter()
                        .eq(before
                            .instructions()
                            .flat_map(|row| row.provenance.work_slice()))
                );
                verify_selected_function_invariants_with_scratch(
                    &function,
                    &mut SelectedInvariantScratch::new(),
                )
                .unwrap();
                for access in &before.memory_accesses {
                    assert!(
                        sources.contains(
                            &OperationId::new(u64::from(access.instruction.0) + 1).unwrap()
                        )
                    );
                }
            }
        }
    }

    #[test]
    fn byte_packs_refuse_duplicate_work_sites() {
        use operation_evidence::provenance::{PsiProvenance, WorkSettlement};
        let (mut function, constraints, catalog) = fixture(1, false, false);
        let operation = semantic_vocabulary::OperationId::new(1).unwrap();
        for row in &mut function.blocks[0].instructions[..2] {
            row.provenance.extend_operations([operation]);
            row.provenance.push_work(WorkSettlement {
                site: PsiProvenance::Operation(operation),
                units: 1,
            });
        }
        let before = function.clone();
        vectorize(&mut function, &constraints, &catalog).unwrap();
        assert_eq!(function, before);
    }

    #[test]
    fn byte_packs_reject_reordered_subtraction_and_unsupported_multiply() {
        let target = target::NativeTarget::macos_arm64();
        for (operation, swap) in [
            (Kind::WrappingSubtractI64, true),
            (Kind::WrappingMultiplyI64, false),
        ] {
            let (mut function, constraints, catalog) =
                operation_fixture(target, 1, swap, false, operation, 1);
            let before = function.clone();
            vectorize(&mut function, &constraints, &catalog).unwrap();
            assert_eq!(function, before);
        }
    }

    #[test]
    fn looks_through_alternating_add_and_multiply_subtrees() {
        let (mut function, constraints, catalog) = fixture(4, true, true);
        let before: Vec<_> = function.instructions().map(|row| row.kind).collect();
        vectorize(&mut function, &constraints, &catalog).unwrap();
        let after: Vec<_> = function.instructions().map(|row| row.kind).collect();
        assert_eq!(
            after,
            [
                Kind::PackedLoad128 { byte_offset: 0 },
                Kind::PackedLoad128 { byte_offset: 16 },
                Kind::PackedAddU32x4Reg,
                Kind::PackedLoad128 { byte_offset: 48 },
                Kind::PackedLoad128 { byte_offset: 64 },
                Kind::PackedMulI32x4Reg,
                Kind::PackedBitXorU64x2Reg,
                Kind::PackedStore128 { byte_offset: 32 }
            ]
        );
        verify_selected_function_invariants_with_scratch(
            &function,
            &mut SelectedInvariantScratch::new(),
        )
        .unwrap();
        println!("before {before:?}\nafter {after:?}");
    }

    #[test]
    fn binary32_packs_preserve_operand_order() {
        for swap in [false, true] {
            let (mut function, constraints, catalog) = fixture(4, swap, false);
            for lane in 0..4 {
                let old = &function.blocks[0].instructions[lane * 3 + 2];
                let operands: Vec<_> = old
                    .operands
                    .iter()
                    .map(|operand| operand.virtual_register)
                    .collect();
                function.blocks[0].instructions[lane * 3 + 2] = instruction(
                    old.id,
                    Kind::NearestIeeeFloatArithmetic {
                        form: selected_instructions::IeeeFloatArithmeticForm {
                            operation: IeeeFloatArithmeticOperation::Add,
                            format: IeeeFloatFormat::Binary32,
                        },
                    },
                    constraints.ieee_float_arithmetic.unwrap(),
                    &operands,
                    Default::default(),
                    &catalog,
                )
                .unwrap();
            }
            let before = function.clone();
            vectorize(&mut function, &constraints, &catalog).unwrap();
            if swap {
                assert_eq!(function, before);
            } else {
                assert_eq!(
                    function.blocks[0].instructions[2].kind,
                    Kind::PackedAddF32x4Reg
                );
            }
        }
    }

    #[test]
    fn isolated_scalar_arithmetic_stays_scalar() {
        let (mut function, constraints, catalog) = fixture(4, false, false);
        function.blocks[0].instructions.truncate(3);
        function
            .memory_accesses
            .retain(|access| access.instruction.0 < 3);
        let before = function.clone();
        vectorize(&mut function, &constraints, &catalog).unwrap();
        assert_eq!(function, before);
    }

    #[test]
    fn rejects_noncontiguous_aliasing_mixed_incomplete_and_unsupported_trees() {
        for case in 0..5 {
            let (mut function, constraints, catalog) = fixture(4, false, false);
            match case {
                0 => {
                    function.blocks[0].instructions[15].kind = Kind::Store {
                        byte_offset: 48,
                        byte_size: 4,
                    }
                }
                1 => {
                    for lane in 0..4 {
                        let offset = lane as u32 * 4;
                        function.blocks[0].instructions[12 + lane].kind = Kind::Store {
                            byte_offset: offset,
                            byte_size: 4,
                        };
                        let id = function.blocks[0].instructions[12 + lane].id;
                        function
                            .memory_accesses
                            .iter_mut()
                            .find(|access| access.instruction == id)
                            .unwrap()
                            .byte_offset = offset;
                    }
                }
                2 => function.blocks[0].instructions[5].kind = Kind::WrappingSubtractI64,
                3 => function.blocks[0].instructions.truncate(13),
                4 => {
                    function.blocks[0].instructions[2].kind = Kind::ExactAddI64 {
                        obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
                        accepted_fact: selected_instructions::SelectedPayloads::default()
                            .exact_facts
                            .push(
                                optimization_core::AcceptedObligationFactIdentity::from_bytes(
                                    [1; 32],
                                ),
                            ),
                    }
                }
                _ => unreachable!(),
            }
            let before = function.clone();
            vectorize(&mut function, &constraints, &catalog).unwrap();
            assert_eq!(function, before, "case {case}");
        }
    }

    #[test]
    fn implicit_unit_set_tracks_low_and_overflow_units() {
        let mut set = ImplicitUnitSet::default();
        let unit_low_a = register_model::RegisterUnitId(0);
        let unit_low_b = register_model::RegisterUnitId(127);
        let unit_high_a = register_model::RegisterUnitId(300);
        let unit_high_b = register_model::RegisterUnitId(128);
        let unit_missing = register_model::RegisterUnitId(200);

        set.insert(unit_low_a);
        set.insert(unit_low_b);
        set.insert(unit_high_a);
        set.insert(unit_high_b);
        set.insert(unit_high_a);

        assert!(set.contains(unit_low_a));
        assert!(set.contains(unit_low_b));
        assert!(set.contains(unit_high_a));
        assert!(set.contains(unit_high_b));
        assert!(!set.contains(register_model::RegisterUnitId(64)));
        assert!(!set.contains(unit_missing));
        assert!(!set.contains(register_model::RegisterUnitId(301)));
    }

    #[test]
    fn packed_register_table_and_unique_list_promote_cleanly() {
        let mut unique = SlpUniqueList::default();
        for value in 0u64..32 {
            unique.insert(value, |item| item);
            unique.insert(value, |item| item);
        }
        assert!(!unique.slots.is_empty());
        assert_eq!(unique.into_vec(), (0u64..32).collect::<Vec<_>>());

        let mut registers = PackedRegisterTable::with_capacity(32);
        for raw in 0u32..32 {
            registers.insert(VirtualRegisterId(raw), VirtualRegisterId(raw + 100));
            registers.insert(VirtualRegisterId(raw), VirtualRegisterId(raw + 900));
        }
        assert!(!registers.slots.is_empty());
        for raw in 0u32..32 {
            assert_eq!(
                registers.get(VirtualRegisterId(raw)),
                Some(VirtualRegisterId(raw + 100))
            );
        }
        assert_eq!(registers.get(VirtualRegisterId(999)), None);
    }

    #[test]
    fn tree_arena_matches_commutative_and_rejects_float_swap_and_oob() {
        let mut arena = TreeArena::default();
        let place = PlaceId::new(1).unwrap();
        let origin = SelectedMemoryAccessOrigin::Block(BlockId::new(1).unwrap());
        let l0 = arena
            .push(FlatTreeNode::Load {
                base: VirtualRegisterId(0),
                offset: 0,
                place,
                origin,
            })
            .unwrap();
        let l1 = arena
            .push(FlatTreeNode::Load {
                base: VirtualRegisterId(0),
                offset: 16,
                place,
                origin,
            })
            .unwrap();
        let add0 = arena
            .push(FlatTreeNode::Binary {
                op: Op::Add,
                left: l0,
                right: l1,
            })
            .unwrap();
        let l2 = arena
            .push(FlatTreeNode::Load {
                base: VirtualRegisterId(0),
                offset: 4,
                place,
                origin,
            })
            .unwrap();
        let l3 = arena
            .push(FlatTreeNode::Load {
                base: VirtualRegisterId(0),
                offset: 20,
                place,
                origin,
            })
            .unwrap();
        let add1_swapped = arena
            .push(FlatTreeNode::Binary {
                op: Op::Add,
                left: l3,
                right: l2,
            })
            .unwrap();
        assert!(arena.is_binary(add0));
        assert!(!arena.is_binary(l0));
        assert!(arena.matches_lane(add0, add1_swapped, 4));
        assert!(!arena.matches_lane(add0, add1_swapped, 8));
        assert!(!arena.matches_lane(add0, 999, 4));

        let fadd0 = arena
            .push(FlatTreeNode::Binary {
                op: Op::FloatAdd,
                left: l0,
                right: l1,
            })
            .unwrap();
        let fadd1_swapped = arena
            .push(FlatTreeNode::Binary {
                op: Op::FloatAdd,
                left: l3,
                right: l2,
            })
            .unwrap();
        assert!(!arena.matches_lane(fadd0, fadd1_swapped, 4));

        arena.clear();
        assert!(!arena.is_binary(add0));
    }

    #[test]
    fn memory_index_handles_sorted_and_unsorted_accesses_identically() {
        let (mut function, constraints, catalog) = fixture(4, true, false);
        assert!(matches!(
            MemoryIndex::new(&function.memory_accesses),
            MemoryIndex::Direct(_)
        ));
        function.memory_accesses.reverse();
        let unsorted_index = MemoryIndex::new(&function.memory_accesses);
        assert!(matches!(unsorted_index, MemoryIndex::Sorted(_)));
        assert_eq!(unsorted_index.count(SelectedInstructionId(0)), 1);
        assert_eq!(
            unsorted_index
                .single(SelectedInstructionId(0))
                .map(|access| access.byte_offset),
            Some(0)
        );
        assert_eq!(unsorted_index.count(SelectedInstructionId(999)), 0);
        assert!(unsorted_index.single(SelectedInstructionId(999)).is_none());

        vectorize(&mut function, &constraints, &catalog).unwrap();
        let after: Vec<_> = function.instructions().map(|row| row.kind).collect();
        assert_eq!(
            after,
            [
                Kind::PackedLoad128 { byte_offset: 0 },
                Kind::PackedLoad128 { byte_offset: 16 },
                Kind::PackedAddU32x4Reg,
                Kind::PackedStore128 { byte_offset: 32 },
            ]
        );
        verify_selected_function_invariants_with_scratch(
            &function,
            &mut SelectedInvariantScratch::new(),
        )
        .unwrap();
    }

    #[test]
    fn rejects_early_clobber_and_clobbering_packed_rows() {
        // 1. Scalar operand with early_clobber must not vectorize.
        let (mut ec_fn, constraints, catalog) = fixture(4, false, false);
        ec_fn.blocks[0].instructions[2].operands[2].early_clobber = true;
        let before_ec = ec_fn.clone();
        vectorize(&mut ec_fn, &constraints, &catalog).unwrap();
        assert_eq!(ec_fn, before_ec);

        // 2. Scalar store with fixed_view must not vectorize.
        let (mut fixed_fn, constraints, catalog) = fixture(4, false, false);
        fixed_fn.blocks[0].instructions[12].operands[0].fixed_view =
            Some(register_model::RegisterViewId(0));
        let before_fixed = fixed_fn.clone();
        vectorize(&mut fixed_fn, &constraints, &catalog).unwrap();
        assert_eq!(fixed_fn, before_fixed);

        // 3. Packed load row carrying clobbers must be rejected before rewriting.
        let (mut clobber_fn, constraints, catalog) = fixture(4, false, false);
        let env = register_environment::baseline_target_register_environment(
            target::NativeTarget::linux_arm64(),
        )
        .unwrap();
        let mut modified_catalog = catalog.catalog().clone();
        let load_key = constraints.packed_load_128.unwrap();
        modified_catalog
            .constraints
            .iter_mut()
            .find(|row| row.key == load_key)
            .unwrap()
            .clobbers
            .push(register_model::RegisterUnitId(0));
        let prepared =
            register_model::validate_register_constraint_catalog(modified_catalog, env.physical())
                .unwrap();
        let before_clobber = clobber_fn.clone();
        vectorize(&mut clobber_fn, &constraints, &prepared).unwrap();
        assert_eq!(clobber_fn, before_clobber);
    }

    #[test]
    fn rejects_near_u32_max_load_and_store_offsets_that_overflow_16byte_end() {
        // An offset of `u32::MAX - 15` passes `checked_add(15)` but overflows
        // `offset + 16` for a 16-byte packed access.
        let (mut func, constraints, catalog) = fixture(4, false, false);
        let base_off = u32::MAX - 15;
        for (lane, instruction_index) in [12usize, 13, 14, 15].into_iter().enumerate() {
            let byte_offset = base_off + (lane as u32) * 4;
            func.blocks[0].instructions[instruction_index].kind = Kind::Store {
                byte_offset,
                byte_size: 4,
            };
            let instruction_id = func.blocks[0].instructions[instruction_index].id;
            if let Some(access) = func
                .memory_accesses
                .iter_mut()
                .find(|access| access.instruction == instruction_id)
            {
                access.byte_offset = byte_offset;
            }
        }
        let before = func.clone();
        vectorize(&mut func, &constraints, &catalog).unwrap();
        assert_eq!(
            func, before,
            "store window whose 16-byte end overflows u32 must not vectorize"
        );
    }
}
