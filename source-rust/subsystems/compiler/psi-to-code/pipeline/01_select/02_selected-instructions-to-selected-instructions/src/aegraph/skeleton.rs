//! Block-level CFG Skeleton + Floating Pure Address/Scalar `AeGraph`.
//!
//! Instead of chopping a basic block into disconnected expression islands at
//! every read-only load or SIMD operation, we keep memory instructions pinned
//! on the block skeleton (preserving exact `SelectedInstructionId`, provenance,
//! obligations, and `memory_accesses` order) while floating single-def SSA
//! scalar/address arithmetic in one unified block-scoped `AeGraph`.
//!
//! Two optimizations fall out of this single representation:
//! 1. **Cross-load pure CSE:** identical single-def address/scalar expressions
//!    separated by loads or vector operations hash-cons to the same e-class and
//!    reuse the earlier canonical virtual register.
//! 2. **Uniform skeleton addressing-mode folding:** every load and store on the
//!    skeleton (8/16/32/64-bit scalar and 128/256-bit packed vector) queries
//!    the block `AeGraph` for `(base, index, scale, disp)` and folds directly
//!    into target indexed or displacement forms (`LoadIndexed`, `StoreIndexed`,
//!    `PackedLoad128Indexed`, `PackedLoad256Indexed`, etc.).

use super::egraph::{AeGraph, EClassId, ENode, RegFileClass};
use super::emit_rows::integer_value_to_u64;
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{RegisterConstraintKey, RegisterOperandAccess};
use selected_instruction_analyses::AvailableFeatures;
use selected_instructions::{
    SelectedBlock, SelectedConstraintKeys, SelectedInstruction, SelectedInstructionId,
    SelectedInstructionKind, SelectedOperand, VirtualRegisterId, terminator_instruction,
    terminator_instruction_mut,
};
use target::{Architecture, X86TargetFeature};

const NO_CLASS: u32 = u32::MAX;
const NO_VREG: u32 = u32::MAX;
const MAX_DISP_PEEL_DEPTH: usize = 4;

/// Reusable per-worker scratch buffers for block-level skeleton optimization.
pub(super) struct SkeletonScratch {
    graph: AeGraph,
    vreg_class: Vec<u32>,
    vreg_remap: Vec<u32>,
    block_uses: Vec<u32>,
    class_vreg: Vec<u32>,
    tied_consumed: Vec<bool>,
}

impl Default for SkeletonScratch {
    fn default() -> Self {
        Self {
            graph: AeGraph::empty(),
            vreg_class: Vec::new(),
            vreg_remap: Vec::new(),
            block_uses: Vec::new(),
            class_vreg: Vec::new(),
            tied_consumed: Vec::new(),
        }
    }
}

impl SkeletonScratch {
    pub(super) fn trim_to_budget(&mut self, max_bytes: usize) {
        let trim = |buffer: &mut Vec<u32>| {
            let max_elems = max_bytes / std::mem::size_of::<u32>();
            if buffer.capacity() > max_elems {
                buffer.clear();
                buffer.shrink_to(max_elems);
            }
        };
        trim(&mut self.vreg_class);
        trim(&mut self.vreg_remap);
        trim(&mut self.block_uses);
        trim(&mut self.class_vreg);
        if self.tied_consumed.capacity() > max_bytes {
            self.tied_consumed.clear();
            self.tied_consumed.shrink_to(max_bytes);
        }
    }

    fn reset(&mut self, vreg_capacity: usize, estimated_nodes: usize) {
        self.graph.reset_for(estimated_nodes);
        self.vreg_class.clear();
        self.vreg_class.resize(vreg_capacity, NO_CLASS);
        self.vreg_remap.clear();
        self.vreg_remap.resize(vreg_capacity, NO_VREG);
        self.block_uses.clear();
        self.block_uses.resize(vreg_capacity, 0u32);
        self.class_vreg.clear();
        self.tied_consumed.clear();
        self.tied_consumed.resize(vreg_capacity, false);
    }

    #[inline]
    fn mark_tied_consumed(&mut self, register: VirtualRegisterId) {
        let index = register.0 as usize;
        if index < self.tied_consumed.len() {
            self.tied_consumed[index] = true;
        }
    }

    #[inline]
    fn is_tied_consumed(&self, register: VirtualRegisterId) -> bool {
        self.tied_consumed
            .get(register.0 as usize)
            .copied()
            .unwrap_or(false)
    }

    #[inline]
    fn ensure_class_slot(&mut self, class: EClassId) {
        let index = class.0 as usize;
        if index >= self.class_vreg.len() {
            self.class_vreg.resize(index + 1, NO_VREG);
        }
    }

    #[inline]
    fn class_for_vreg(&mut self, register: VirtualRegisterId) -> EClassId {
        let index = register.0 as usize;
        if index < self.vreg_class.len() && self.vreg_class[index] != NO_CLASS {
            return self.graph.find(EClassId(self.vreg_class[index]));
        }
        let class = self.graph.add(ENode::External(register));
        let canonical = self.graph.find(class);
        if index < self.vreg_class.len() {
            self.vreg_class[index] = canonical.0;
        }
        self.ensure_class_slot(canonical);
        if self.class_vreg[canonical.0 as usize] == NO_VREG
            || self.is_tied_consumed(VirtualRegisterId(self.class_vreg[canonical.0 as usize]))
        {
            self.class_vreg[canonical.0 as usize] = register.0;
        }
        canonical
    }

    #[inline]
    fn vreg_for_class(&self, class: EClassId) -> Option<VirtualRegisterId> {
        let canonical = self.graph.find_const(class);
        let raw = self.class_vreg.get(canonical.0 as usize).copied()?;
        if raw == NO_VREG {
            return None;
        }
        let register = VirtualRegisterId(raw);
        (!self.is_tied_consumed(register)).then_some(register)
    }
}

pub(super) struct SkeletonContext<'a> {
    pub(super) def_count: &'a [u32],
    pub(super) banks: &'a [Option<RegFileClass>],
    pub(super) is_edge_transfer_argument: &'a [bool],
    pub(super) mem_inst_ids: &'a [SelectedInstructionId],
    pub(super) protected_foreign_ops: &'a [semantic_vocabulary::OperationId],
    pub(super) environment: &'a ValidatedTargetRegisterEnvironment,
    pub(super) keys: &'a SelectedConstraintKeys,
    pub(super) features: AvailableFeatures,
    pub(super) architecture: Architecture,
}

#[allow(clippy::wildcard_enum_match_arm)]
fn is_skeleton_address_kind(kind: SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::CopyI64
            | SelectedInstructionKind::MaterializeI64 { .. }
            | SelectedInstructionKind::AddressOffset { .. }
            | SelectedInstructionKind::ByteViewAddress
            | SelectedInstructionKind::WrappingAddI64
            | SelectedInstructionKind::ExactAddI64 { .. }
            | SelectedInstructionKind::WrappingAddI64Immediate { .. }
            | SelectedInstructionKind::ExactAddI64Immediate { .. }
            | SelectedInstructionKind::WrappingSubtractI64Immediate { .. }
            | SelectedInstructionKind::ExactSubtractI64Immediate { .. }
            | SelectedInstructionKind::ShiftLeftI64Immediate { shift: 1..=3 }
            | SelectedInstructionKind::AddShiftedLeftI64 { shift: 1..=3 }
    )
}

#[allow(clippy::wildcard_enum_match_arm)]
fn is_skeleton_memory_kind(kind: SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::Load8 { .. }
            | SelectedInstructionKind::Load16 { .. }
            | SelectedInstructionKind::Load32 { .. }
            | SelectedInstructionKind::Load64 { .. }
            | SelectedInstructionKind::Load8Indexed
            | SelectedInstructionKind::Load16Indexed
            | SelectedInstructionKind::Load32Indexed
            | SelectedInstructionKind::Load64Indexed
            | SelectedInstructionKind::LoadIndexed { .. }
            | SelectedInstructionKind::Store {
                byte_size: 1 | 2 | 4 | 8,
                ..
            }
            | SelectedInstructionKind::StoreIndexed {
                byte_size: 1 | 2 | 4 | 8,
                ..
            }
            | SelectedInstructionKind::PackedLoad128 { .. }
            | SelectedInstructionKind::PackedStore128 { .. }
            | SelectedInstructionKind::PackedLoad128Indexed { .. }
            | SelectedInstructionKind::PackedStore128Indexed { .. }
            | SelectedInstructionKind::PackedLoad256 { .. }
            | SelectedInstructionKind::PackedStore256 { .. }
            | SelectedInstructionKind::PackedLoad256Indexed { .. }
            | SelectedInstructionKind::PackedStore256Indexed { .. }
    )
}

/// Fast pre-filter: returns `true` iff `block` has a skeleton load/store after
/// an address expression, or two address expressions separated by a non-address
/// instruction (cross-load / cross-vector CSE). Pure blocks with no separators
/// are already handled directly by the pure-region DP pass.
pub(super) fn block_has_candidate(instructions: &[SelectedInstruction]) -> bool {
    if instructions.len() < 2 {
        return false;
    }
    let mut saw_address = false;
    let mut saw_separator_after_address = false;
    for instruction in instructions {
        if is_skeleton_address_kind(instruction.kind) {
            if saw_separator_after_address {
                return true;
            }
            saw_address = true;
        } else if saw_address {
            if is_skeleton_memory_kind(instruction.kind) {
                return true;
            }
            saw_separator_after_address = true;
        }
    }
    false
}

fn has_unpinned_operands(instruction: &SelectedInstruction) -> bool {
    instruction.operands.iter().all(|operand| {
        operand.fixed_view.is_none() && operand.tied_to.is_none() && !operand.early_clobber
    })
}

fn is_plain_instruction(instruction: &SelectedInstruction) -> bool {
    instruction.implicit_uses.is_empty()
        && instruction.implicit_defs.is_empty()
        && instruction.clobbers.is_empty()
        && has_unpinned_operands(instruction)
}

/// Address-producing instructions on x86-64 (such as `ExactAddI64Immediate` and
/// `WrappingAddI64Immediate`) write `RFLAGS` and tie their `Def` operand to
/// operand 0. Interning their pure SSA value into the block `AeGraph` neither
/// deletes nor reorders them, so downstream skeleton loads can still peel their
/// constant displacements safely while flag-aware DCE handles cleanup.
fn is_internable_address_instruction(instruction: &SelectedInstruction) -> bool {
    instruction.implicit_uses.is_empty()
        && instruction.clobbers.is_empty()
        && instruction.operands.iter().all(|operand| {
            operand.fixed_view.is_none()
                && !operand.early_clobber
                && (operand.tied_to.is_none() || operand.access == RegisterOperandAccess::Def)
        })
}

/// Peel nested `AddImm(inner, disp)` nodes from `class`, returning the deepest
/// class that has a live canonical register in this block along with the
/// accumulated displacement.
fn peel_displacement(scratch: &SkeletonScratch, class: EClassId) -> (EClassId, i64) {
    let mut current = scratch.graph.find_const(class);
    let mut total_disp = 0i64;
    for _ in 0..MAX_DISP_PEEL_DEPTH {
        let mut stepped = None;
        for &node_id in scratch.graph.class_nodes(current) {
            if let ENode::AddImm(inner, offset) = scratch.graph.node(node_id) {
                let inner_canon = scratch.graph.find_const(inner);
                if scratch.vreg_for_class(inner_canon).is_some()
                    && let Some(next_disp) = total_disp.checked_add(i64::from(offset))
                {
                    stepped = Some((inner_canon, next_disp));
                    break;
                }
            }
        }
        let Some((next_class, next_disp)) = stepped else {
            break;
        };
        current = next_class;
        total_disp = next_disp;
    }
    (current, total_disp)
}

/// Peel nested `AddImm(inner, disp)` nodes from `class` even when intermediate
/// classes were consumed by a tied definition, so `decompose_indexed_address`
/// can still reach underlying live non-tied `(base, index)` registers.
fn peel_displacement_any(scratch: &SkeletonScratch, class: EClassId) -> (EClassId, i64) {
    let mut current = scratch.graph.find_const(class);
    let mut total_disp = 0i64;
    for _ in 0..MAX_DISP_PEEL_DEPTH {
        let mut stepped = None;
        for &node_id in scratch.graph.class_nodes(current) {
            if let ENode::AddImm(inner, offset) = scratch.graph.node(node_id) {
                let inner_canon = scratch.graph.find_const(inner);
                if let Some(next_disp) = total_disp.checked_add(i64::from(offset)) {
                    stepped = Some((inner_canon, next_disp));
                    break;
                }
            }
        }
        let Some((next_class, next_disp)) = stepped else {
            break;
        };
        current = next_class;
        total_disp = next_disp;
    }
    (current, total_disp)
}

/// Look for `(base_vreg, index_vreg, scale, displacement)` representing `class`
/// using only registers already live (and not tied-consumed) in this block.
fn decompose_indexed_address(
    scratch: &SkeletonScratch,
    class: EClassId,
) -> Option<(VirtualRegisterId, VirtualRegisterId, u8, i64)> {
    let (core_class, outer_disp) = peel_displacement_any(scratch, class);
    for &node_id in scratch.graph.class_nodes(core_class) {
        match scratch.graph.node(node_id) {
            ENode::AddShiftedLeft { base, index, shift } if (1..=3).contains(&shift) => {
                let scale = 1u8 << shift;
                let (base_inner, base_disp) = peel_displacement(scratch, base);
                let (index_inner, index_disp) = peel_displacement(scratch, index);
                if let (Some(base_vreg), Some(index_vreg)) = (
                    scratch.vreg_for_class(base_inner),
                    scratch.vreg_for_class(index_inner),
                ) && let Some(scaled_index_disp) = index_disp.checked_mul(i64::from(scale))
                    && let Some(sum_disp) = outer_disp
                        .checked_add(base_disp)
                        .and_then(|value| value.checked_add(scaled_index_disp))
                {
                    return Some((base_vreg, index_vreg, scale, sum_disp));
                }
            }
            ENode::Add(left, right) => {
                // First check for `base + (index << shift)` on either side.
                for (base_side, shifted_side) in [(left, right), (right, left)] {
                    for &shifted_node_id in scratch
                        .graph
                        .class_nodes(scratch.graph.find_const(shifted_side))
                    {
                        if let ENode::ShlImm(index_class, shift) =
                            scratch.graph.node(shifted_node_id)
                            && (1..=3).contains(&shift)
                        {
                            let scale = 1u8 << shift;
                            let (base_inner, base_disp) = peel_displacement(scratch, base_side);
                            let (index_inner, index_disp) = peel_displacement(scratch, index_class);
                            if let (Some(base_vreg), Some(index_vreg)) = (
                                scratch.vreg_for_class(base_inner),
                                scratch.vreg_for_class(index_inner),
                            ) && let Some(scaled_disp) = index_disp.checked_mul(i64::from(scale))
                                && let Some(sum_disp) = outer_disp
                                    .checked_add(base_disp)
                                    .and_then(|value| value.checked_add(scaled_disp))
                            {
                                return Some((base_vreg, index_vreg, scale, sum_disp));
                            }
                        }
                    }
                }
                // Otherwise fall back to unscaled `base + index + disp`.
                let (left_inner, left_disp) = peel_displacement(scratch, left);
                let (right_inner, right_disp) = peel_displacement(scratch, right);
                if let (Some(base_vreg), Some(index_vreg)) = (
                    scratch.vreg_for_class(left_inner),
                    scratch.vreg_for_class(right_inner),
                ) && let Some(sum_disp) = outer_disp
                    .checked_add(left_disp)
                    .and_then(|value| value.checked_add(right_disp))
                {
                    return Some((base_vreg, index_vreg, 1, sum_disp));
                }
            }
            ENode::External(_)
            | ENode::Const(_)
            | ENode::Sub(..)
            | ENode::Mul(..)
            | ENode::MulImm(..)
            | ENode::AddImm(..)
            | ENode::SubImm(..)
            | ENode::AddShiftedLeft { .. }
            | ENode::ShiftedAlu { .. }
            | ENode::Madd { .. }
            | ENode::ShlImm(..)
            | ENode::ShrUImm(..)
            | ENode::ShrSImm(..)
            | ENode::And(..)
            | ENode::Or(..)
            | ENode::Xor(..)
            | ENode::Not(..)
            | ENode::AndMask(..)
            | ENode::ExtractBits(..)
            | ENode::Zext(..)
            | ENode::Sext(..)
            | ENode::Select { .. }
            | ENode::MaterializeBool(_)
            | ENode::ExternalVec(_)
            | ENode::ExternalBank(..)
            | ENode::PureOp(..)
            | ENode::VecZero
            | ENode::VecAddI16x8(..)
            | ENode::VecSubI16x8(..)
            | ENode::VecMulI16x8(..)
            | ENode::VecMulAddI16x8 { .. }
            | ENode::VecMulSubI16x8 { .. }
            | ENode::VecSraI16x8(..)
            | ENode::VecNarrowI16x8ToU8x8Sat(..)
            | ENode::VecSraNarrowI16x8ToU8x8Sat(..)
            | ENode::VecAddU32x4(..)
            | ENode::VecSubI32x4(..)
            | ENode::VecMulI32x4(..)
            | ENode::VecMulAddI32x4 { .. }
            | ENode::VecMulSubI32x4 { .. }
            | ENode::VecAddF32x4(..)
            | ENode::VecSubF32x4(..)
            | ENode::VecMulF32x4(..)
            | ENode::VecFmaF32x4 { .. }
            | ENode::VecAddF64x2(..)
            | ENode::VecSubF64x2(..)
            | ENode::VecMulF64x2(..)
            | ENode::VecFmaF64x2 { .. }
            | ENode::VecXorU64x2(..)
            | ENode::VecXorU32x4(..)
            | ENode::VecAndU32x4(..)
            | ENode::VecOrU32x4(..)
            | ENode::VecAndI16x8(..)
            | ENode::VecWidenU8x8ToI16x8(..)
            | ENode::VecWidenLowI16x8ToI32x4(..)
            | ENode::VecWidenHighI16x8ToI32x4(..)
            | ENode::VecPackI32x4PairToI16x8Sat(..)
            | ENode::VecSraI32x4(..)
            | ENode::VecSatAddI16x8(..)
            | ENode::VecSatSubI16x8(..) => {}
        }
    }
    None
}

fn build_indexed_instruction_operands(
    environment: &ValidatedTargetRegisterEnvironment,
    constraint_key: RegisterConstraintKey,
    base_vreg: VirtualRegisterId,
    index_vreg: VirtualRegisterId,
    value_operand: &SelectedOperand,
) -> Option<[SelectedOperand; 3]> {
    let row = environment.constraint(constraint_key)?;
    if row.operands.len() != 3
        || !row.implicit_uses.is_empty()
        || !row.implicit_defs.is_empty()
        || !row.clobbers.is_empty()
        || row.operands.iter().any(|operand| {
            operand.fixed_view.is_some() || operand.tied_to.is_some() || operand.early_clobber
        })
    {
        return None;
    }
    if row.operands[0].access != RegisterOperandAccess::Use
        || row.operands[1].access != RegisterOperandAccess::Use
        || row.operands[2].access != value_operand.access
        || row.operands[2].class != value_operand.class
    {
        return None;
    }
    Some([
        SelectedOperand {
            operand: row.operands[0].operand,
            virtual_register: base_vreg,
            class: row.operands[0].class,
            access: RegisterOperandAccess::Use,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        },
        SelectedOperand {
            operand: row.operands[1].operand,
            virtual_register: index_vreg,
            class: row.operands[1].class,
            access: RegisterOperandAccess::Use,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        },
        SelectedOperand {
            operand: row.operands[2].operand,
            virtual_register: value_operand.virtual_register,
            class: row.operands[2].class,
            access: row.operands[2].access,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        },
    ])
}

/// Try to fold addressing arithmetic from the block `AeGraph` into a skeleton
/// memory instruction in place, preserving its `SelectedInstructionId`,
/// provenance, and `memory_accesses` row.
fn try_fold_skeleton_memory_op(
    instruction: &mut SelectedInstruction,
    scratch: &SkeletonScratch,
    context: &SkeletonContext<'_>,
) -> bool {
    if !is_plain_instruction(instruction) {
        return false;
    }
    match context.architecture {
        Architecture::X86_64 => try_fold_x86_memory_op(instruction, scratch, context),
        Architecture::Aarch64 => try_fold_aarch64_displacement(instruction, scratch),
        Architecture::Alpha
        | Architecture::Riscv64
        | Architecture::Wasm32
        | Architecture::Wasm64 => false,
    }
}

fn try_fold_x86_memory_op(
    instruction: &mut SelectedInstruction,
    scratch: &SkeletonScratch,
    context: &SkeletonContext<'_>,
) -> bool {
    let keys = context.keys;
    let environment = context.environment;
    let x86_features = context.features.x86_features();
    let has_avx = x86_features.contains(X86TargetFeature::Avx)
        || x86_features.contains(X86TargetFeature::Avx2)
        || x86_features.contains(X86TargetFeature::Avx512f);

    // Case 1: Already-indexed 3-operand load/store whose base or index carries
    // an `AddImm`/`AddressOffset` displacement (e.g. `lea r9, [rcx+0x20];
    // vmovdqu ymm, [rax+r9*1]` -> `vmovdqu ymm, [rax+rcx*1+0x20]`).
    if instruction.operands.len() == 3 {
        let base_vreg = instruction.operands[0].virtual_register;
        let index_vreg = instruction.operands[1].virtual_register;
        let (base_class, base_delta) = scratch
            .vreg_class
            .get(base_vreg.0 as usize)
            .copied()
            .filter(|&raw| raw != NO_CLASS)
            .map(|raw| peel_displacement(scratch, EClassId(raw)))
            .unwrap_or((EClassId(0), 0));
        let (index_class, index_delta) = scratch
            .vreg_class
            .get(index_vreg.0 as usize)
            .copied()
            .filter(|&raw| raw != NO_CLASS)
            .map(|raw| peel_displacement(scratch, EClassId(raw)))
            .unwrap_or((EClassId(0), 0));
        if base_delta == 0 && index_delta == 0 {
            return false;
        }
        let new_base = if base_delta != 0 {
            scratch.vreg_for_class(base_class).unwrap_or(base_vreg)
        } else {
            base_vreg
        };
        let new_index = if index_delta != 0 {
            scratch.vreg_for_class(index_class).unwrap_or(index_vreg)
        } else {
            index_vreg
        };
        if new_base == base_vreg && new_index == index_vreg {
            return false;
        }
        let actual_base_delta = if new_base != base_vreg { base_delta } else { 0 };
        let actual_index_delta = if new_index != index_vreg {
            index_delta
        } else {
            0
        };
        let compute_disp = |current_disp: i32, scale: u8| -> Option<i32> {
            let scaled = actual_index_delta.checked_mul(i64::from(scale))?;
            let combined = i64::from(current_disp)
                .checked_add(actual_base_delta)?
                .checked_add(scaled)?;
            i32::try_from(combined).ok()
        };

        #[allow(clippy::wildcard_enum_match_arm)]
        match instruction.kind {
            SelectedInstructionKind::LoadIndexed {
                byte_offset,
                byte_size,
                scale,
                signed,
            } => {
                let Some(next_disp) = compute_disp(byte_offset, scale) else {
                    return false;
                };
                instruction.kind = SelectedInstructionKind::LoadIndexed {
                    byte_offset: next_disp,
                    byte_size,
                    scale,
                    signed,
                };
                instruction.operands[0].virtual_register = new_base;
                instruction.operands[1].virtual_register = new_index;
                return true;
            }
            SelectedInstructionKind::StoreIndexed {
                byte_offset,
                byte_size,
                scale,
            } => {
                let Some(next_disp) = compute_disp(byte_offset, scale) else {
                    return false;
                };
                instruction.kind = SelectedInstructionKind::StoreIndexed {
                    byte_offset: next_disp,
                    byte_size,
                    scale,
                };
                instruction.operands[0].virtual_register = new_base;
                instruction.operands[1].virtual_register = new_index;
                return true;
            }
            SelectedInstructionKind::PackedLoad128Indexed { byte_offset, scale } => {
                let Some(next_disp) = compute_disp(byte_offset, scale) else {
                    return false;
                };
                instruction.kind = SelectedInstructionKind::PackedLoad128Indexed {
                    byte_offset: next_disp,
                    scale,
                };
                instruction.operands[0].virtual_register = new_base;
                instruction.operands[1].virtual_register = new_index;
                return true;
            }
            SelectedInstructionKind::PackedStore128Indexed { byte_offset, scale } => {
                let Some(next_disp) = compute_disp(byte_offset, scale) else {
                    return false;
                };
                instruction.kind = SelectedInstructionKind::PackedStore128Indexed {
                    byte_offset: next_disp,
                    scale,
                };
                instruction.operands[0].virtual_register = new_base;
                instruction.operands[1].virtual_register = new_index;
                return true;
            }
            SelectedInstructionKind::PackedLoad256Indexed { byte_offset, scale } if has_avx => {
                let Some(next_disp) = compute_disp(byte_offset, scale) else {
                    return false;
                };
                instruction.kind = SelectedInstructionKind::PackedLoad256Indexed {
                    byte_offset: next_disp,
                    scale,
                };
                instruction.operands[0].virtual_register = new_base;
                instruction.operands[1].virtual_register = new_index;
                return true;
            }
            SelectedInstructionKind::PackedStore256Indexed { byte_offset, scale } if has_avx => {
                let Some(next_disp) = compute_disp(byte_offset, scale) else {
                    return false;
                };
                instruction.kind = SelectedInstructionKind::PackedStore256Indexed {
                    byte_offset: next_disp,
                    scale,
                };
                instruction.operands[0].virtual_register = new_base;
                instruction.operands[1].virtual_register = new_index;
                return true;
            }
            SelectedInstructionKind::Load8Indexed
            | SelectedInstructionKind::Load16Indexed
            | SelectedInstructionKind::Load32Indexed
            | SelectedInstructionKind::Load64Indexed => {
                let byte_size = match instruction.kind {
                    SelectedInstructionKind::Load8Indexed => 1u8,
                    SelectedInstructionKind::Load16Indexed => 2u8,
                    SelectedInstructionKind::Load32Indexed => 4u8,
                    SelectedInstructionKind::Load64Indexed => 8u8,
                    _ => return false,
                };
                let Some(next_disp) = compute_disp(0, byte_size) else {
                    return false;
                };
                let Some(indexed_key) = keys.load_indexed else {
                    return false;
                };
                let Some(new_operands) = build_indexed_instruction_operands(
                    environment,
                    indexed_key,
                    new_base,
                    new_index,
                    &instruction.operands[2],
                ) else {
                    return false;
                };
                instruction.kind = SelectedInstructionKind::LoadIndexed {
                    byte_offset: next_disp,
                    byte_size,
                    scale: byte_size,
                    signed: false,
                };
                instruction.constraint = indexed_key;
                instruction.operands = new_operands.into();
                return true;
            }
            _ => return false,
        }
    }

    // Case 2: 2-operand base+disp load/store whose pointer decomposes into
    // `[base + index*scale + disp]` or `[inner_base + (cur_disp + delta)]`.
    if instruction.operands.len() != 2 {
        return false;
    }
    let pointer_vreg = instruction.operands[0].virtual_register;
    let Some(&raw_class) = scratch.vreg_class.get(pointer_vreg.0 as usize) else {
        return false;
    };
    if raw_class == NO_CLASS {
        return false;
    }
    let pointer_class = EClassId(raw_class);

    #[derive(Clone, Copy)]
    enum BaseMemKind {
        ScalarLoad(u8),
        ScalarStore(u8),
        PackedLoad128,
        PackedStore128,
        PackedLoad256,
        PackedStore256,
    }
    #[allow(clippy::wildcard_enum_match_arm)]
    let Some((mem_kind, current_offset)) = (match instruction.kind {
        SelectedInstructionKind::Load8 { byte_offset } => {
            Some((BaseMemKind::ScalarLoad(1), byte_offset))
        }
        SelectedInstructionKind::Load16 { byte_offset } => {
            Some((BaseMemKind::ScalarLoad(2), byte_offset))
        }
        SelectedInstructionKind::Load32 { byte_offset } => {
            Some((BaseMemKind::ScalarLoad(4), byte_offset))
        }
        SelectedInstructionKind::Load64 { byte_offset } => {
            Some((BaseMemKind::ScalarLoad(8), byte_offset))
        }
        SelectedInstructionKind::Store {
            byte_offset,
            byte_size,
        } if matches!(byte_size, 1 | 2 | 4 | 8) => {
            Some((BaseMemKind::ScalarStore(byte_size), byte_offset))
        }
        SelectedInstructionKind::PackedLoad128 { byte_offset } => {
            Some((BaseMemKind::PackedLoad128, byte_offset))
        }
        SelectedInstructionKind::PackedStore128 { byte_offset } => {
            Some((BaseMemKind::PackedStore128, byte_offset))
        }
        SelectedInstructionKind::PackedLoad256 { byte_offset } if has_avx => {
            Some((BaseMemKind::PackedLoad256, byte_offset))
        }
        SelectedInstructionKind::PackedStore256 { byte_offset } if has_avx => {
            Some((BaseMemKind::PackedStore256, byte_offset))
        }
        _ => None,
    }) else {
        return false;
    };

    // Prefer folding `[base + index*scale + disp]` directly into an indexed form.
    if let Some((base_vreg, index_vreg, scale, extra_disp)) =
        decompose_indexed_address(scratch, pointer_class)
        && let Some(total_disp) = i64::from(current_offset)
            .checked_add(extra_disp)
            .and_then(|value| i32::try_from(value).ok())
    {
        let indexed_target: Option<(SelectedInstructionKind, RegisterConstraintKey)> =
            match mem_kind {
                BaseMemKind::ScalarLoad(byte_size) if total_disp == 0 && scale == byte_size => {
                    match byte_size {
                        1 => keys
                            .load8_indexed
                            .map(|key| (SelectedInstructionKind::Load8Indexed, key)),
                        2 => keys
                            .scaled_indexed_load
                            .map(|key| (SelectedInstructionKind::Load16Indexed, key)),
                        4 => keys
                            .scaled_indexed_load
                            .map(|key| (SelectedInstructionKind::Load32Indexed, key)),
                        _ => keys
                            .scaled_indexed_load
                            .map(|key| (SelectedInstructionKind::Load64Indexed, key)),
                    }
                }
                BaseMemKind::ScalarLoad(byte_size) => keys.load_indexed.map(|key| {
                    (
                        SelectedInstructionKind::LoadIndexed {
                            byte_offset: total_disp,
                            byte_size,
                            scale,
                            signed: false,
                        },
                        key,
                    )
                }),
                BaseMemKind::ScalarStore(byte_size) => keys.store_indexed.map(|key| {
                    (
                        SelectedInstructionKind::StoreIndexed {
                            byte_offset: total_disp,
                            byte_size,
                            scale,
                        },
                        key,
                    )
                }),
                BaseMemKind::PackedLoad128 => keys.packed_load32_indexed.map(|key| {
                    (
                        SelectedInstructionKind::PackedLoad128Indexed {
                            byte_offset: total_disp,
                            scale,
                        },
                        key,
                    )
                }),
                BaseMemKind::PackedStore128 => keys.packed_store32_indexed.map(|key| {
                    (
                        SelectedInstructionKind::PackedStore128Indexed {
                            byte_offset: total_disp,
                            scale,
                        },
                        key,
                    )
                }),
                BaseMemKind::PackedLoad256 => keys.packed_load_256_indexed.map(|key| {
                    (
                        SelectedInstructionKind::PackedLoad256Indexed {
                            byte_offset: total_disp,
                            scale,
                        },
                        key,
                    )
                }),
                BaseMemKind::PackedStore256 => keys.packed_store_256_indexed.map(|key| {
                    (
                        SelectedInstructionKind::PackedStore256Indexed {
                            byte_offset: total_disp,
                            scale,
                        },
                        key,
                    )
                }),
            };
        if let Some((new_kind, new_key)) = indexed_target
            && let Some(new_operands) = build_indexed_instruction_operands(
                environment,
                new_key,
                base_vreg,
                index_vreg,
                &instruction.operands[1],
            )
        {
            instruction.kind = new_kind;
            instruction.constraint = new_key;
            instruction.operands = new_operands.into();
            return true;
        }
    }

    // Fallback: fold a pure constant displacement `[inner_base + disp]` into the
    // 2-operand instruction's unsigned `byte_offset`.
    let (inner_class, extra_disp) = peel_displacement(scratch, pointer_class);
    if extra_disp != 0
        && let Some(new_base) = scratch.vreg_for_class(inner_class)
        && new_base != pointer_vreg
        && let Some(combined_offset) = i64::from(current_offset)
            .checked_add(extra_disp)
            .and_then(|value| u32::try_from(value).ok())
        && i32::try_from(combined_offset).is_ok()
    {
        instruction.operands[0].virtual_register = new_base;
        instruction.kind = match mem_kind {
            BaseMemKind::ScalarLoad(1) => SelectedInstructionKind::Load8 {
                byte_offset: combined_offset,
            },
            BaseMemKind::ScalarLoad(2) => SelectedInstructionKind::Load16 {
                byte_offset: combined_offset,
            },
            BaseMemKind::ScalarLoad(4) => SelectedInstructionKind::Load32 {
                byte_offset: combined_offset,
            },
            BaseMemKind::ScalarLoad(_) => SelectedInstructionKind::Load64 {
                byte_offset: combined_offset,
            },
            BaseMemKind::ScalarStore(byte_size) => SelectedInstructionKind::Store {
                byte_offset: combined_offset,
                byte_size,
            },
            BaseMemKind::PackedLoad128 => SelectedInstructionKind::PackedLoad128 {
                byte_offset: combined_offset,
            },
            BaseMemKind::PackedStore128 => SelectedInstructionKind::PackedStore128 {
                byte_offset: combined_offset,
            },
            BaseMemKind::PackedLoad256 => SelectedInstructionKind::PackedLoad256 {
                byte_offset: combined_offset,
            },
            BaseMemKind::PackedStore256 => SelectedInstructionKind::PackedStore256 {
                byte_offset: combined_offset,
            },
        };
        return true;
    }

    false
}

fn try_fold_aarch64_displacement(
    instruction: &mut SelectedInstruction,
    scratch: &SkeletonScratch,
) -> bool {
    if instruction.operands.len() != 2 {
        return false;
    }
    let pointer_vreg = instruction.operands[0].virtual_register;
    let Some(&raw_class) = scratch.vreg_class.get(pointer_vreg.0 as usize) else {
        return false;
    };
    if raw_class == NO_CLASS {
        return false;
    }
    let (inner_class, extra_disp) = peel_displacement(scratch, EClassId(raw_class));
    if extra_disp == 0 {
        return false;
    }
    let Some(new_base) = scratch.vreg_for_class(inner_class) else {
        return false;
    };
    if new_base == pointer_vreg {
        return false;
    }
    #[allow(clippy::wildcard_enum_match_arm)]
    let Some((current_offset, access_bytes)) = (match instruction.kind {
        SelectedInstructionKind::Load8 { byte_offset } => Some((byte_offset, 1u32)),
        SelectedInstructionKind::Load16 { byte_offset } => Some((byte_offset, 2u32)),
        SelectedInstructionKind::Load32 { byte_offset } => Some((byte_offset, 4u32)),
        SelectedInstructionKind::Load64 { byte_offset } => Some((byte_offset, 8u32)),
        SelectedInstructionKind::Store {
            byte_offset,
            byte_size,
        } if matches!(byte_size, 1 | 2 | 4 | 8) => Some((byte_offset, u32::from(byte_size))),
        SelectedInstructionKind::PackedLoad128 { byte_offset }
        | SelectedInstructionKind::PackedStore128 { byte_offset } => Some((byte_offset, 16u32)),
        _ => None,
    }) else {
        return false;
    };
    let Some(combined_offset) = i64::from(current_offset)
        .checked_add(extra_disp)
        .and_then(|value| u32::try_from(value).ok())
    else {
        return false;
    };
    // AArch64 unsigned 12-bit scaled immediate addressing: multiple of access size and <= 4095 * access_bytes.
    if combined_offset % access_bytes != 0 || combined_offset / access_bytes > 4095 {
        return false;
    }
    instruction.operands[0].virtual_register = new_base;
    #[allow(clippy::wildcard_enum_match_arm)]
    match &mut instruction.kind {
        SelectedInstructionKind::Load8 { byte_offset }
        | SelectedInstructionKind::Load16 { byte_offset }
        | SelectedInstructionKind::Load32 { byte_offset }
        | SelectedInstructionKind::Load64 { byte_offset }
        | SelectedInstructionKind::Store { byte_offset, .. }
        | SelectedInstructionKind::PackedLoad128 { byte_offset }
        | SelectedInstructionKind::PackedStore128 { byte_offset } => {
            *byte_offset = combined_offset;
        }
        _ => return false,
    }
    true
}

/// Optimize a single basic block using the block-level Skeleton + Floating
/// Address/Scalar `AeGraph`. Returns `true` if any operand or addressing mode
/// was rewritten.
pub(super) fn optimize_block(
    block: &mut SelectedBlock,
    context: &SkeletonContext<'_>,
    total_uses: &mut [u32],
    scratch: &mut SkeletonScratch,
) -> bool {
    if matches!(
        block.origin,
        selected_instructions::SelectedBlockOrigin::EdgeTransfer { .. }
    ) || !block_has_candidate(&block.instructions)
    {
        return false;
    }
    let vreg_capacity = context.def_count.len();
    scratch.reset(
        vreg_capacity,
        block.instructions.len().saturating_mul(2).max(16),
    );

    // Count reads within this block (body + terminator) so cross-load CSE only
    // remaps block-local duplicate virtual registers.
    for instruction in &block.instructions {
        for operand in &instruction.operands {
            if operand.access.reads() {
                let index = operand.virtual_register.0 as usize;
                if index < vreg_capacity {
                    scratch.block_uses[index] = scratch.block_uses[index].saturating_add(1);
                }
            }
        }
    }
    for operand in &terminator_instruction(&block.terminator).operands {
        if operand.access.reads() {
            let index = operand.virtual_register.0 as usize;
            if index < vreg_capacity {
                scratch.block_uses[index] = scratch.block_uses[index].saturating_add(1);
            }
        }
    }

    let mut changed = false;
    let mut any_remap = false;

    for instruction in &mut block.instructions {
        let defines_edge_arg = instruction.operands.iter().any(|operand| {
            operand.access.writes()
                && (operand.virtual_register.0 as usize) < vreg_capacity
                && context.is_edge_transfer_argument[operand.virtual_register.0 as usize]
        });

        // 1. Apply any cross-load CSE remaps to unpinned read operands
        //    (preserving parallel-copy snapshot order for edge-transfer arguments,
        //    never rewriting a 2-address tied input operand, and never extending a
        //    virtual register already consumed by an earlier tied definition).
        if any_remap && !defines_edge_arg {
            let mut tied_input_mask = 0u64;
            for operand in &instruction.operands {
                if let Some(tied_index) = operand.tied_to
                    && usize::from(tied_index) < u64::BITS as usize
                {
                    tied_input_mask |= 1u64 << tied_index;
                }
            }
            for (op_idx, operand) in instruction.operands.iter_mut().enumerate() {
                let is_tied_input =
                    op_idx < u64::BITS as usize && (tied_input_mask & (1u64 << op_idx)) != 0;
                if operand.access == RegisterOperandAccess::Use
                    && operand.fixed_view.is_none()
                    && operand.tied_to.is_none()
                    && !is_tied_input
                {
                    let old_index = operand.virtual_register.0 as usize;
                    if old_index < vreg_capacity && scratch.vreg_remap[old_index] != NO_VREG {
                        let new_vreg = VirtualRegisterId(scratch.vreg_remap[old_index]);
                        if !scratch.is_tied_consumed(new_vreg) {
                            let new_index = new_vreg.0 as usize;
                            operand.virtual_register = new_vreg;
                            total_uses[old_index] = total_uses[old_index].saturating_sub(1);
                            if new_index < vreg_capacity {
                                total_uses[new_index] = total_uses[new_index].saturating_add(1);
                            }
                            changed = true;
                        }
                    }
                }
            }
        }

        // 2. Fold block-AeGraph address expressions into skeleton loads/stores.
        let mut folded_memory = false;
        if is_skeleton_memory_kind(instruction.kind) {
            let mut old_uses = [NO_VREG; 4];
            let mut old_use_count = 0usize;
            for operand in &instruction.operands {
                if operand.access.reads() && old_use_count < old_uses.len() {
                    old_uses[old_use_count] = operand.virtual_register.0;
                    old_use_count += 1;
                }
            }
            if try_fold_skeleton_memory_op(instruction, scratch, context) {
                for &old_raw in &old_uses[..old_use_count] {
                    let old_index = old_raw as usize;
                    if old_index < vreg_capacity {
                        total_uses[old_index] = total_uses[old_index].saturating_sub(1);
                    }
                }
                for operand in &instruction.operands {
                    if operand.access.reads() {
                        let new_index = operand.virtual_register.0 as usize;
                        if new_index < vreg_capacity {
                            total_uses[new_index] = total_uses[new_index].saturating_add(1);
                        }
                    }
                }
                changed = true;
                folded_memory = true;
            }
        }

        // 3. Intern single-def pure scalar/address operations into the block
        //    `AeGraph` and deduplicate identical pure block-local computations
        //    across read-only loads and vector operations.
        if !folded_memory
            && is_skeleton_address_kind(instruction.kind)
            && is_internable_address_instruction(instruction)
            && let Some(destination_operand) = instruction.operands.last()
            && destination_operand.access == RegisterOperandAccess::Def
        {
            let destination = destination_operand.virtual_register;
            let destination_index = destination.0 as usize;
            if destination_index < vreg_capacity
                && context.def_count[destination_index] == 1
                && context.banks[destination_index] == Some(RegFileClass::Gpr)
            {
                #[allow(clippy::wildcard_enum_match_arm)]
                let inserted_class: Option<EClassId> = match instruction.kind {
                    SelectedInstructionKind::CopyI64 if instruction.operands.len() == 2 => {
                        let source = instruction.operands[0].virtual_register;
                        Some(scratch.class_for_vreg(source))
                    }
                    SelectedInstructionKind::MaterializeI64 { value }
                        if instruction.operands.len() == 1 =>
                    {
                        integer_value_to_u64(value.into_integer_value())
                            .map(|constant| scratch.graph.add(ENode::Const(constant)))
                    }
                    SelectedInstructionKind::AddressOffset { byte_offset }
                        if instruction.operands.len() == 2 =>
                    {
                        i32::try_from(byte_offset).ok().map(|offset| {
                            let base_class =
                                scratch.class_for_vreg(instruction.operands[0].virtual_register);
                            if offset == 0 {
                                base_class
                            } else {
                                scratch.graph.add(ENode::AddImm(base_class, offset))
                            }
                        })
                    }
                    SelectedInstructionKind::WrappingAddI64Immediate { offset }
                        if instruction.operands.len() == 2 =>
                    {
                        let base_class =
                            scratch.class_for_vreg(instruction.operands[0].virtual_register);
                        Some(if offset == 0 {
                            base_class
                        } else {
                            scratch.graph.add(ENode::AddImm(base_class, offset))
                        })
                    }
                    SelectedInstructionKind::ExactAddI64Immediate { immediate, .. }
                        if instruction.operands.len() == 2 =>
                    {
                        integer_value_to_u64(immediate.into_integer_value())
                            .and_then(|value| i32::try_from(value).ok())
                            .map(|offset| {
                                let base_class = scratch
                                    .class_for_vreg(instruction.operands[0].virtual_register);
                                if offset == 0 {
                                    base_class
                                } else {
                                    scratch.graph.add(ENode::AddImm(base_class, offset))
                                }
                            })
                    }
                    SelectedInstructionKind::WrappingSubtractI64Immediate { immediate }
                    | SelectedInstructionKind::ExactSubtractI64Immediate { immediate, .. }
                        if instruction.operands.len() == 2 =>
                    {
                        integer_value_to_u64(immediate.into_integer_value())
                            .and_then(|value| i64::try_from(value).ok())
                            .and_then(i64::checked_neg)
                            .and_then(|negated| i32::try_from(negated).ok())
                            .map(|offset| {
                                let base_class = scratch
                                    .class_for_vreg(instruction.operands[0].virtual_register);
                                if offset == 0 {
                                    base_class
                                } else {
                                    scratch.graph.add(ENode::AddImm(base_class, offset))
                                }
                            })
                    }
                    SelectedInstructionKind::WrappingAddI64
                    | SelectedInstructionKind::ExactAddI64 { .. }
                    | SelectedInstructionKind::ByteViewAddress
                        if instruction.operands.len() == 3 =>
                    {
                        let left_class =
                            scratch.class_for_vreg(instruction.operands[0].virtual_register);
                        let right_class =
                            scratch.class_for_vreg(instruction.operands[1].virtual_register);
                        Some(scratch.graph.add(ENode::Add(left_class, right_class)))
                    }
                    SelectedInstructionKind::ShiftLeftI64Immediate { shift }
                        if instruction.operands.len() == 2 && (1..=3).contains(&shift) =>
                    {
                        let source_class =
                            scratch.class_for_vreg(instruction.operands[0].virtual_register);
                        Some(scratch.graph.add(ENode::ShlImm(source_class, shift)))
                    }
                    SelectedInstructionKind::AddShiftedLeftI64 { shift }
                        if instruction.operands.len() == 3 && (1..=3).contains(&shift) =>
                    {
                        let base_class =
                            scratch.class_for_vreg(instruction.operands[0].virtual_register);
                        let index_class =
                            scratch.class_for_vreg(instruction.operands[1].virtual_register);
                        Some(scratch.graph.add(ENode::AddShiftedLeft {
                            base: base_class,
                            index: index_class,
                            shift,
                        }))
                    }
                    _ => None,
                };

                if let Some(class) = inserted_class {
                    let canonical = scratch.graph.find(class);
                    scratch.vreg_class[destination_index] = canonical.0;
                    scratch.ensure_class_slot(canonical);

                    let existing_vreg = scratch.class_vreg[canonical.0 as usize];
                    let existing_live = existing_vreg != NO_VREG
                        && !scratch.is_tied_consumed(VirtualRegisterId(existing_vreg));
                    let can_cse_destination = is_plain_instruction(instruction)
                        && existing_live
                        && existing_vreg != destination.0
                        && !context.is_edge_transfer_argument[destination_index]
                        && scratch.block_uses[destination_index] == total_uses[destination_index]
                        && context.mem_inst_ids.binary_search(&instruction.id).is_err()
                        && (context.protected_foreign_ops.is_empty()
                            || !crate::selected_rewrites::vector_promotion::cleanup::has_protected_foreign_op(
                                instruction,
                                context.protected_foreign_ops,
                            ))
                        && instruction.provenance.edges_slice().is_empty()
                        && !instruction.provenance.has_any_obligations()
                        && instruction.provenance.work_slice().is_empty()
                        && !matches!(
                            instruction.kind,
                            SelectedInstructionKind::MaterializeI64 { .. }
                        );
                    if can_cse_destination {
                        scratch.vreg_remap[destination_index] = existing_vreg;
                        any_remap = true;
                    } else if !existing_live {
                        scratch.class_vreg[canonical.0 as usize] = destination.0;
                    }
                }
            }
        }

        // 4. Mark any input virtual register consumed by a 2-address tied
        //    definition so later folding or CSE never extends its live range
        //    across this instruction (`TiedRegistersInterfere`).
        for operand in &instruction.operands {
            if let Some(tied_index) = operand.tied_to
                && let Some(tied_operand) = instruction.operands.get(usize::from(tied_index))
                && tied_operand.virtual_register != operand.virtual_register
            {
                scratch.mark_tied_consumed(tied_operand.virtual_register);
            }
        }
    }

    if any_remap {
        let term_inst = terminator_instruction_mut(&mut block.terminator);
        let mut tied_input_mask = 0u64;
        for operand in &term_inst.operands {
            if let Some(tied_index) = operand.tied_to
                && usize::from(tied_index) < u64::BITS as usize
            {
                tied_input_mask |= 1u64 << tied_index;
            }
        }
        for (op_idx, operand) in term_inst.operands.iter_mut().enumerate() {
            let is_tied_input =
                op_idx < u64::BITS as usize && (tied_input_mask & (1u64 << op_idx)) != 0;
            if operand.access == RegisterOperandAccess::Use
                && operand.fixed_view.is_none()
                && operand.tied_to.is_none()
                && !is_tied_input
            {
                let old_index = operand.virtual_register.0 as usize;
                if old_index < vreg_capacity && scratch.vreg_remap[old_index] != NO_VREG {
                    let new_vreg = VirtualRegisterId(scratch.vreg_remap[old_index]);
                    if !scratch.is_tied_consumed(new_vreg) {
                        let new_index = new_vreg.0 as usize;
                        operand.virtual_register = new_vreg;
                        total_uses[old_index] = total_uses[old_index].saturating_sub(1);
                        if new_index < vreg_capacity {
                            total_uses[new_index] = total_uses[new_index].saturating_add(1);
                        }
                        changed = true;
                    }
                }
            }
        }
    }

    changed
}

#[cfg(test)]
mod tests {
    use super::*;
    use register_environment::baseline_target_register_environment;
    use selected_instructions::{
        SelectedBlockId, SelectedBlockOrigin, SelectedInstructionProvenance, SelectedTerminator,
    };
    use target::{NativeTarget, X86FeatureSet};

    fn make_inst(
        id: u32,
        kind: SelectedInstructionKind,
        environment: &ValidatedTargetRegisterEnvironment,
        key: RegisterConstraintKey,
        registers: &[VirtualRegisterId],
    ) -> SelectedInstruction {
        let row = environment.constraint(key).unwrap();
        SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: key,
            operands: row
                .operands
                .iter()
                .zip(registers.iter().copied())
                .map(|(spec, virtual_register)| SelectedOperand {
                    operand: spec.operand,
                    virtual_register,
                    class: spec.class,
                    access: spec.access,
                    fixed_view: spec.fixed_view,
                    early_clobber: spec.early_clobber,
                    tied_to: spec.tied_to,
                })
                .collect::<Vec<_>>()
                .into(),
            implicit_uses: row.implicit_uses.as_slice().into(),
            implicit_defs: row.implicit_defs.as_slice().into(),
            clobbers: row.clobbers.as_slice().into(),
            provenance: SelectedInstructionProvenance::default(),
        }
    }

    #[test]
    fn skeleton_folds_packed_load_256_indexed_with_displacement_and_requires_avx() {
        let environment = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
        let keys = environment.selected_keys();
        let load256_key = keys.packed_load_256.expect("x86_64 has packed_load_256");
        let add_imm_key = keys.add_i64_immediate;
        let source_block = semantic_vocabulary::BlockId::new(1).unwrap();

        let v_base = VirtualRegisterId(0);
        let v_index = VirtualRegisterId(1);
        let v_ptr0 = VirtualRegisterId(2);
        let v_vec0 = VirtualRegisterId(3);
        let v_ptr1 = VirtualRegisterId(4);
        let v_vec1 = VirtualRegisterId(5);
        let v_ptr0_dup = VirtualRegisterId(6);
        let v_vec2 = VirtualRegisterId(7);

        let build_block = || SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(source_block),
            instructions: vec![
                make_inst(
                    1,
                    SelectedInstructionKind::WrappingAddI64,
                    &environment,
                    keys.add_i64,
                    &[v_base, v_index, v_ptr0],
                ),
                make_inst(
                    2,
                    SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
                    &environment,
                    load256_key,
                    &[v_ptr0, v_vec0],
                ),
                make_inst(
                    3,
                    SelectedInstructionKind::WrappingAddI64Immediate { offset: 32 },
                    &environment,
                    add_imm_key,
                    &[v_ptr0, v_ptr1],
                ),
                make_inst(
                    4,
                    SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
                    &environment,
                    load256_key,
                    &[v_ptr1, v_vec1],
                ),
                make_inst(
                    5,
                    SelectedInstructionKind::WrappingAddI64,
                    &environment,
                    keys.add_i64,
                    &[v_base, v_index, v_ptr0_dup],
                ),
                make_inst(
                    6,
                    SelectedInstructionKind::PackedLoad256 { byte_offset: 64 },
                    &environment,
                    load256_key,
                    &[v_ptr0_dup, v_vec2],
                ),
            ],
            terminator: SelectedTerminator::Return {
                psi_return_edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
                instruction: make_inst(
                    7,
                    SelectedInstructionKind::ReturnUnit,
                    &environment,
                    keys.return_unit,
                    &[],
                ),
            },
        };

        let def_count = [1u32; 8];
        let banks = [
            Some(RegFileClass::Gpr),
            Some(RegFileClass::Gpr),
            Some(RegFileClass::Gpr),
            None,
            Some(RegFileClass::Gpr),
            None,
            Some(RegFileClass::Gpr),
            None,
        ];
        let is_edge_arg = [false; 8];
        let mut scratch = SkeletonScratch::default();

        // Positive twin (AVX2 proven): all three PackedLoad256 fold to PackedLoad256Indexed
        // with byte offsets 0, 32, and 64 reading directly from (v_base, v_index).
        let mut avx_block = build_block();
        let mut total_uses = [2u32, 2, 2, 0, 1, 0, 1, 0];
        let avx_context = SkeletonContext {
            def_count: &def_count,
            banks: &banks,
            is_edge_transfer_argument: &is_edge_arg,
            mem_inst_ids: &[],
            protected_foreign_ops: &[],
            environment: &environment,
            keys: &keys,
            features: AvailableFeatures::X86_64(
                X86FeatureSet::from_feature(X86TargetFeature::Avx2).with_implied(),
            ),
            architecture: Architecture::X86_64,
        };
        assert!(optimize_block(
            &mut avx_block,
            &avx_context,
            &mut total_uses,
            &mut scratch
        ));
        assert_eq!(
            avx_block.instructions[1].kind,
            SelectedInstructionKind::PackedLoad256Indexed {
                byte_offset: 0,
                scale: 1,
            }
        );
        assert_eq!(
            avx_block.instructions[3].kind,
            SelectedInstructionKind::PackedLoad256Indexed {
                byte_offset: 32,
                scale: 1,
            }
        );
        assert_eq!(
            avx_block.instructions[5].kind,
            SelectedInstructionKind::PackedLoad256Indexed {
                byte_offset: 64,
                scale: 1,
            }
        );
        assert_eq!(
            avx_block.instructions[3].operands[0].virtual_register,
            v_base
        );
        assert_eq!(
            avx_block.instructions[3].operands[1].virtual_register,
            v_index
        );
        assert_eq!(total_uses[v_ptr0.0 as usize], 1);
        assert_eq!(total_uses[v_ptr1.0 as usize], 0);
        assert_eq!(total_uses[v_ptr0_dup.0 as usize], 0);

        // Negative twin (no AVX feature): PackedLoad256 must NOT upgrade to PackedLoad256Indexed.
        let mut no_avx_block = build_block();
        let mut no_avx_uses = [2u32, 2, 2, 0, 1, 0, 1, 0];
        let no_avx_context = SkeletonContext {
            features: AvailableFeatures::X86_64(X86FeatureSet::EMPTY),
            ..avx_context
        };
        let _ = optimize_block(
            &mut no_avx_block,
            &no_avx_context,
            &mut no_avx_uses,
            &mut scratch,
        );
        assert!(matches!(
            no_avx_block.instructions[1].kind,
            SelectedInstructionKind::PackedLoad256 { byte_offset: 0 }
        ));
        assert!(matches!(
            no_avx_block.instructions[3].kind,
            SelectedInstructionKind::PackedLoad256 { byte_offset: 0 }
        ));
    }

    #[test]
    fn skeleton_refuses_extending_or_remapping_tied_input_registers() {
        let environment = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
        let keys = environment.selected_keys();
        let add_imm_key = keys.add_i64_immediate;
        let addr_off_key = keys.address_offset.expect("x86_64 has address_offset");
        let load64_key = keys.load64.expect("x86_64 has load64");
        let source_block = semantic_vocabulary::BlockId::new(1).unwrap();

        let v_in = VirtualRegisterId(0);
        let v_addr1 = VirtualRegisterId(1);
        let v_addr2 = VirtualRegisterId(2);
        let v_val = VirtualRegisterId(3);
        let v_dup = VirtualRegisterId(4);
        let v_tied_out = VirtualRegisterId(5);

        // 1. Displacement folding must NOT peel `v_addr2 = WrappingAddI64Immediate(v_addr1, 16)`
        //    back to `v_addr1` once `v_addr1` has been consumed by a 2-address tied definition;
        //    doing so extends `v_addr1` across `v_addr2` and triggers `TiedRegistersInterfere`.
        // 2. Cross-load CSE must NOT remap the tied input operand of `v_tied_out = add(v_dup, 8)`
        //    onto `v_in` (whose live range may extend beyond the tied definition).
        let mut block = SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(source_block),
            instructions: vec![
                make_inst(
                    1,
                    SelectedInstructionKind::AddressOffset { byte_offset: 8 },
                    &environment,
                    addr_off_key,
                    &[v_in, v_addr1],
                ),
                make_inst(
                    2,
                    SelectedInstructionKind::WrappingAddI64Immediate { offset: 16 },
                    &environment,
                    add_imm_key,
                    &[v_addr1, v_addr2],
                ),
                make_inst(
                    3,
                    SelectedInstructionKind::Load64 { byte_offset: 0 },
                    &environment,
                    load64_key,
                    &[v_addr2, v_val],
                ),
                make_inst(
                    4,
                    SelectedInstructionKind::CopyI64,
                    &environment,
                    keys.copy_i64,
                    &[v_in, v_dup],
                ),
                make_inst(
                    5,
                    SelectedInstructionKind::WrappingAddI64Immediate { offset: 8 },
                    &environment,
                    add_imm_key,
                    &[v_dup, v_tied_out],
                ),
            ],
            terminator: SelectedTerminator::Return {
                psi_return_edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
                instruction: make_inst(
                    6,
                    SelectedInstructionKind::ReturnUnit,
                    &environment,
                    keys.return_unit,
                    &[],
                ),
            },
        };
        block.instructions[1].operands[1].tied_to = Some(0);
        block.instructions[4].operands[1].tied_to = Some(0);

        let def_count = [1u32; 6];
        let banks = [Some(RegFileClass::Gpr); 6];
        let is_edge_arg = [false; 6];
        let mut total_uses = [2u32, 1, 2, 0, 1, 1];
        let context = SkeletonContext {
            def_count: &def_count,
            banks: &banks,
            is_edge_transfer_argument: &is_edge_arg,
            mem_inst_ids: &[],
            protected_foreign_ops: &[],
            environment: &environment,
            keys: &keys,
            features: AvailableFeatures::X86_64(X86FeatureSet::EMPTY),
            architecture: Architecture::X86_64,
        };
        let mut scratch = SkeletonScratch::default();
        let _ = optimize_block(&mut block, &context, &mut total_uses, &mut scratch);

        // `Load64 [v_addr2]` may NOT reference tied-consumed `v_addr1`.
        // (It may either stay on `v_addr2` or peel all the way to untied `v_in` + 24.)
        assert_ne!(block.instructions[2].operands[0].virtual_register, v_addr1);
        // `WrappingAddI64Immediate(v_dup, 8)`'s tied input must remain `v_dup`, never `v_in`.
        assert_eq!(block.instructions[4].operands[0].virtual_register, v_dup);
    }
}
