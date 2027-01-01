//! RVV 1.0 vector-length-agnostic (VLA) loop recognition and lowering.
//!
//! Recognizes canonical counted loops over disjoint slices (`@[T]` /
//! `@mutable [T]`), byte sequences (`@[u8]`), and fixed arrays (`@[T; N]`),
//! and lowers them directly to `vsetvli` strip-mined RVV 1.0 loops:
//! - Unit-stride loads/stores (`vle{8,16,32,64}.v`, `vse{8,16,32,64}.v`)
//! - Hoisted loop-invariant broadcasts (`vmv.v.x`, `vfmv.v.f`) at `vl = VLMAX`
//! - Wrapping integer elementwise ops (`vadd.vv`, `vsub.vv`, `vmul.vv`,
//!   `vmacc.vv`, `vand.vv`, `vor.vv`, `vxor.vv`)
//! - Exact IEEE-754 `f32` elementwise ops (`vfadd.vv`, `vfsub.vv`, `vfmul.vv`;
//!   never fused to FMA so rounding matches scalar/Psi bit-for-bit)
//! - Wrapping integer horizontal reductions (`vadd.vv`/`vmacc.vv` with
//!   tail-undisturbed `tu` + single post-loop `vredsum.vs` at `vl = VLMAX`)
//!
//! Hardware `vsetvli` strip-mining handles every runtime length (including 0,
//! odd lengths, and partial tails) across arbitrary hardware `VLEN` with zero
//! scalar tail loop. All checks are strictly fail-closed: any unrecognized
//! operation, alias risk, call, trap, or unsupported edge keeps the loop scalar.

use super::*;
use abstract_operations::StructuralCopyPath;
use legalized_operations::{
    LegalizedExactIntegerOperator as ExactOp, LegalizedScalarComparison as Comparison,
    native_geometry::NativeBlock, native_geometry::NativeBody,
};
use semantic_vocabulary::{BlockId, IeeeFloatFormat, IntegerValue};
use target_vocabulary::IeeeFloatArithmeticOperation;
use terminal_psi::{StructuralAccess, StructuralPathSegment};

const MAX_RVV_PLACES: usize = 8; // a0..a7
const MAX_RVV_VREGS: usize = 32; // v0..v31

/// Caller-saved GPRs reserved for base pointers inside a leaf RVV loop.
const PTR_REGS: [u8; MAX_RVV_PLACES] = [10, 11, 12, 13, 14, 15, 16, 17]; // a0..a7
/// Loop-remaining element count (`rem`), active `vl`, and `vl * elem_bytes`.
const REM_REG: Register = Fixed(5); // t0
const VL_REG: Register = Fixed(6); // t1
const VL_BYTES_REG: Register = Fixed(7); // t2

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PlaceAccessKind {
    ElementView,
    ByteSequence,
    FixedArray,
}

#[derive(Clone, Copy, Debug)]
struct LoopPlace {
    place: PlaceId,
    kind: PlaceAccessKind,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BroadcastSource {
    IntValue(ValueId),
    IntConstant(i64),
    FloatValue(ValueId),
    FloatConstant(i64),
}

#[derive(Clone, Copy, Debug)]
enum VecExpr {
    Load {
        place_index: usize,
    },
    Broadcast {
        broadcast_index: usize,
    },
    Binary {
        op: VectorBinaryOp,
        left: usize,
        right: usize,
    },
    /// `acc_node + (mul_left * mul_right)` lowered to `vmacc.vv` when `acc_node`
    /// is single-use and not a hoisted broadcast.
    MultiplyAccumulate {
        acc: usize,
        mul_left: usize,
        mul_right: usize,
    },
}

#[derive(Clone, Copy, Debug)]
enum LoopOutput {
    Map {
        dst_place_index: usize,
        root_expr: usize,
    },
    Reduce {
        acc_value: ValueId,
        acc_type: ClosedScalarType,
        /// `Some((left, right))` when the reduction step is `acc +% (left *% right)`,
        /// otherwise `None` and `addend_expr` is added via `vadd.vv`.
        macc_operands: Option<(usize, usize)>,
        addend_expr: usize,
    },
}

pub(super) struct RvvLoopPlan {
    pub(super) header_block: BlockId,
    /// All body blocks replaced by the RVV loop inside `header_block`.
    pub(super) body_blocks: Vec<BlockId>,
    /// Index of the final `Compare` instruction in `header_block` (elided and
    /// replaced by `bge`/`bgeu iv, limit, exit_label`).
    compare_inst_index: usize,
    iv: ValueId,
    limit: ValueId,
    iv_signed: bool,
    width: VectorElementWidth,
    places: Vec<LoopPlace>,
    broadcasts: Vec<BroadcastSource>,
    exprs: Vec<VecExpr>,
    output: LoopOutput,
}

fn element_width_for_type(value_type: ClosedScalarType) -> Option<(VectorElementWidth, bool)> {
    match value_type {
        ClosedScalarType::Integer(integer) => match integer.bits() {
            8 => Some((VectorElementWidth::E8, false)),
            16 => Some((VectorElementWidth::E16, false)),
            32 => Some((VectorElementWidth::E32, false)),
            64 => Some((VectorElementWidth::E64, false)),
            _ => None,
        },
        ClosedScalarType::IeeeFloat(IeeeFloatFormat::Binary32) => {
            Some((VectorElementWidth::E32, true))
        }
        ClosedScalarType::UnsizedBoolean
        | ClosedScalarType::BooleanBits(_)
        | ClosedScalarType::IeeeFloat(_)
        | ClosedScalarType::Callable(_) => None,
    }
}

fn integer_constant_i64(value: IntegerValue) -> Option<i64> {
    match value {
        IntegerValue::Signed(value) => i64::try_from(value).ok(),
        IntegerValue::Unsigned(value) => u64::try_from(value)
            .ok()
            .map(|unsigned_value| unsigned_value as i64),
    }
}

fn header_structural_access(
    function: &NativeBody<'_>,
    header: &NativeBlock<'_>,
    place: PlaceId,
) -> Option<StructuralAccess> {
    if let Some(param) = header
        .structural_parameters
        .iter()
        .find(|parameter| parameter.place == place)
    {
        return Some(param.access);
    }
    if let Some(contract) = &function.structural
        && let Some(param) = contract
            .parameters
            .iter()
            .find(|parameter| parameter.semantic.place == place)
    {
        return Some(param.semantic.access);
    }
    None
}

fn block_has_value_parameter(
    function: &NativeBody<'_>,
    block: &NativeBlock<'_>,
    value: ValueId,
) -> bool {
    if block
        .parameters
        .iter()
        .any(|parameter| parameter.value == value)
    {
        return true;
    }
    block.id == function.entry_block
        && function
            .parameters
            .iter()
            .any(|parameter| parameter.value == value)
}

fn any_outside_block_matches(
    function: &NativeBody<'_>,
    header_id: BlockId,
    body_blocks: &[BlockId],
    mut matches_inst: impl FnMut(NativeRow<'_>) -> bool,
    mut matches_term: impl FnMut(&Terminator) -> bool,
) -> bool {
    for block in &function.blocks {
        if block.id == header_id || body_blocks.contains(&block.id) {
            continue;
        }
        if block.instructions.iter().any(&mut matches_inst) || matches_term(&block.terminator) {
            return true;
        }
    }
    false
}

fn value_used_outside(
    function: &NativeBody<'_>,
    header_id: BlockId,
    body_blocks: &[BlockId],
    target: ValueId,
) -> bool {
    any_outside_block_matches(
        function,
        header_id,
        body_blocks,
        |inst| inst.references_value(target),
        |term| term.references_value(target),
    )
}

fn any_body_def_used_outside(
    function: &NativeBody<'_>,
    header_id: BlockId,
    body_blocks: &[BlockId],
    body_defs: &[(ValueId, usize)],
) -> bool {
    if body_defs.is_empty() {
        return false;
    }
    any_outside_block_matches(
        function,
        header_id,
        body_blocks,
        |inst| {
            body_defs
                .iter()
                .any(|&(target, _)| inst.references_value(target))
        },
        |term| {
            body_defs
                .iter()
                .any(|&(target, _)| term.references_value(target))
        },
    )
}

/// Pure instructions that may appear unreferenced inside a vectorized loop body
/// (for example `terminates by` ranking arithmetic, redundant `ElementViewLength`,
/// view-descriptor copies, or element borrow setup).
fn is_pure_ignorable_body_inst(kind: &Kind) -> bool {
    matches!(
        kind,
        Kind::Constant(_)
            | Kind::ElementViewLength { .. }
            | Kind::ByteSequenceLength { .. }
            | Kind::ExactBinary { .. }
            | Kind::WrappingAdd { .. }
            | Kind::WrappingSubtract { .. }
            | Kind::StructuralLeafCopy { .. }
            | Kind::EstablishReference { .. }
            | Kind::BorrowAt { .. }
            | Kind::ReleaseReference { .. }
            | Kind::EstablishTrivialAffineLocal { .. }
            | Kind::EstablishStructuralLocal { .. }
    )
}

fn resolve_place_alias(aliases: &[(PlaceId, PlaceId)], mut place: PlaceId) -> PlaceId {
    for _ in 0..8 {
        if let Some(&(_, target)) = aliases.iter().find(|&&(from, _)| from == place) {
            if target == place {
                break;
            }
            place = target;
        } else {
            break;
        }
    }
    place
}

/// Detect all vectorizable counted loops in `function`.
pub(super) fn detect_rvv_loops(
    selector: &Selector<'_>,
    function: &NativeBody<'_>,
) -> Vec<RvvLoopPlan> {
    let mut pred_counts: Vec<(BlockId, usize)> = function
        .blocks
        .iter()
        .map(|block| {
            (
                block.id,
                if block.id == function.entry_block {
                    1
                } else {
                    0
                },
            )
        })
        .collect();
    for block in &function.blocks {
        let mut add_pred = |target: BlockId| {
            if let Some((_, count)) = pred_counts.iter_mut().find(|(id, _)| *id == target) {
                *count += 1;
            }
        };
        match &block.terminator {
            Terminator::Jump { successor, .. } => add_pred(successor.target),
            Terminator::Conditional {
                when_true,
                when_false,
                ..
            } => {
                add_pred(when_true.target);
                add_pred(when_false.target);
            }
            Terminator::StructuralCase { cases, .. } => {
                for case in cases.iter() {
                    add_pred(case.target);
                }
            }
            Terminator::EliminateEmpty { .. }
            | Terminator::InvokeNoNormal { .. }
            | Terminator::ExternalCompletion { .. }
            | Terminator::Crash { .. }
            | Terminator::PrivilegeExit { .. }
            | Terminator::Return(_)
            | Terminator::ReturnCleanup { .. } => {}
        }
    }

    let mut plans = Vec::new();
    for header in &function.blocks {
        if let Some(plan) = try_analyze_header(selector, function, header, &pred_counts) {
            plans.push(plan);
        }
    }
    plans
}

fn try_analyze_header(
    selector: &Selector<'_>,
    function: &NativeBody<'_>,
    header: &NativeBlock<'_>,
    pred_counts: &[(BlockId, usize)],
) -> Option<RvvLoopPlan> {
    // 1. Header terminator must be Conditional(cond, when_true -> body_start, when_false -> exit).
    let Terminator::Conditional {
        condition,
        when_true,
        when_false,
        ..
    } = &header.terminator
    else {
        return None;
    };
    if !is_trivial_edge(when_true)
        || when_true.target == header.id
        || when_false.target == header.id
        || when_false.target == when_true.target
    {
        return None;
    }

    // Follow a linear chain of single-predecessor body blocks `B1 -> B2 -> ... -> H`.
    let mut body_blocks: Vec<BlockId> = Vec::new();
    let mut body_insts: Vec<NativeRow<'_>> = Vec::new();
    let mut current_id = when_true.target;
    let mut backedge_opt: Option<&LegalizedScalarSuccessor> = None;
    let mut place_aliases: Vec<(PlaceId, PlaceId)> = Vec::new();
    let mut pending_edge_elem_refs: Vec<(PlaceId, PlaceId, PlaceAccessKind, ValueId, u32)> =
        Vec::new();
    for _ in 0..8 {
        let preds = pred_counts
            .iter()
            .find(|(id, _)| *id == current_id)
            .map(|&(_, c)| c)?;
        if preds != 1 || body_blocks.contains(&current_id) {
            return None;
        }
        let block = function
            .blocks
            .iter()
            .find(|block| block.id == current_id)?;
        body_blocks.push(current_id);
        body_insts.extend(block.instructions.iter());
        let Terminator::Jump { successor, .. } = &block.terminator else {
            return None;
        };
        if !successor.cleanup_calls.is_empty() {
            return None;
        }
        if successor.target == header.id {
            backedge_opt = Some(successor);
            break;
        }
        // Internal body edge: allow trivial structural forwarding or indexed
        // element borrow (`&out[iv]` passed as IndirectPointer to the store block).
        if !successor.bindings.is_empty() {
            return None;
        }
        for sb in &successor.structural_bindings {
            let source = resolve_place_alias(&place_aliases, sb.semantic.argument.place);
            match sb.semantic.argument.path.as_slice() {
                [] if sb.indices.is_empty() => {
                    place_aliases.push((sb.semantic.parameter, source));
                }
                [StructuralPathSegment::RuntimeIndex { .. }] => {
                    let [runtime] = sb.indices.as_ref() else {
                        return None;
                    };
                    let kind = selector
                        .local_slot(source)
                        .ok()
                        .map(|slot| {
                            if selector.is_view_or_byte_sequence_place(slot) {
                                PlaceAccessKind::ElementView
                            } else {
                                PlaceAccessKind::FixedArray
                            }
                        })
                        .unwrap_or(PlaceAccessKind::FixedArray);
                    pending_edge_elem_refs.push((
                        sb.semantic.parameter,
                        source,
                        kind,
                        runtime.operand.value,
                        runtime.stride,
                    ));
                }
                _ => return None,
            }
        }
        current_id = successor.target;
    }
    let backedge = backedge_opt?;
    if body_blocks.contains(&when_false.target) {
        return None;
    }

    // 2. Find the `Compare(LessThan, iv, limit)` defining `condition` in `header`.
    let (compare_inst_index, iv, limit, iv_signed) = header
        .instructions
        .iter()
        .enumerate()
        .find_map(|(inst_index, inst)| {
            let inst_result = inst.result?;
            if inst_result.value != *condition {
                return None;
            }
            if let Kind::Compare {
                predicate: Comparison::LessThan,
                operand_type,
                right_operand_type,
                left,
                right,
            } = inst.kind().as_ref()
            {
                let left_signed = matches!(
                    operand_type,
                    ClosedScalarType::Integer(int) if matches!(int.sign(), IntegerSign::Signed)
                );
                let right_signed = matches!(
                    right_operand_type,
                    ClosedScalarType::Integer(int) if matches!(int.sign(), IntegerSign::Signed)
                );
                if left_signed != right_signed {
                    return None;
                }
                if !matches!(operand_type, ClosedScalarType::Integer(int) if int.bits() == 64) {
                    return None;
                }
                Some((inst_index, *left, *right, left_signed))
            } else {
                None
            }
        })?;
    if header
        .instructions
        .slice(compare_inst_index + 1..header.instructions.len())
        .iter()
        .any(|inst| inst.references_value(*condition))
        || when_false
            .bindings
            .iter()
            .any(|binding| binding.argument == *condition)
        || value_used_outside(function, header.id, &body_blocks, *condition)
    {
        return None;
    }
    if !block_has_value_parameter(function, header, iv) || iv == limit {
        return None;
    }

    // Collect view-descriptor copies (`StructuralLeafCopy`) and element-borrow
    // references (`EstablishReference` and internal edge `[RuntimeIndex]` bindings)
    // across the body chain.
    let mut elem_refs: Vec<(PlaceId, PlaceId, PlaceAccessKind, u32)> = Vec::new();
    for (param, base, kind, index_val, stride) in pending_edge_elem_refs {
        if index_val != iv {
            return None;
        }
        elem_refs.push((param, base, kind, stride));
    }
    for inst in &body_insts {
        match inst.kind().as_ref() {
            Kind::StructuralLeafCopy {
                result: res,
                source,
                path,
                byte_offset: 0,
                indices,
                ..
            } if indices.is_empty()
                && matches!(path, StructuralCopyPath::Ordinary(segs) if segs.is_empty()) =>
            {
                let resolved_source = resolve_place_alias(&place_aliases, *source);
                place_aliases.push((res.place, resolved_source));
            }
            Kind::EstablishReference {
                result: res,
                source,
                indices,
                ..
            } => {
                if let [StructuralPathSegment::RuntimeIndex { .. }] = source.path.as_slice()
                    && let [runtime] = indices.as_ref()
                    && runtime.operand.value == iv
                {
                    let base = resolve_place_alias(&place_aliases, source.place);
                    let kind = selector
                        .local_slot(base)
                        .ok()
                        .map(|slot| {
                            if selector.is_view_or_byte_sequence_place(slot) {
                                PlaceAccessKind::ElementView
                            } else {
                                PlaceAccessKind::FixedArray
                            }
                        })
                        .unwrap_or(PlaceAccessKind::FixedArray);
                    elem_refs.push((res.place, base, kind, runtime.stride));
                }
            }
            Kind::InstallStaticInterrupt { .. }
            | Kind::StaticInterrupt { .. }
            | Kind::AccessLifecycle { .. }
            | Kind::EstablishActivationClaim { .. }
            | Kind::ReleaseActivationClaim { .. }
            | Kind::SplitActivationClaim { .. }
            | Kind::MergeActivationClaim { .. }
            | Kind::CoreResidentStore { .. }
            | Kind::CoreResidentLoad { .. }
            | Kind::CoreResidentProject { .. }
            | Kind::EstablishNativeCodeLayout { .. }
            | Kind::ProgramImageAddress { .. }
            | Kind::MachineAddress { .. }
            | Kind::ObserveStorageLocation { .. }
            | Kind::ActivateTaskRegister { .. }
            | Kind::ReloadSegmentDescriptors { .. }
            | Kind::ReadSegmentSelector { .. }
            | Kind::ReadTaskRegister { .. }
            | Kind::GlobalDescriptorTable { .. }
            | Kind::FxState { .. }
            | Kind::RegisterAccess { .. }
            | Kind::PortWrite { .. }
            | Kind::AccessorScalarAccess { .. }
            | Kind::AtomicFence { .. }
            | Kind::SelectMachine { .. }
            | Kind::FloatResultPolicy { .. }
            | Kind::AtomicAccess { .. }
            | Kind::IeeeFloatCompare { .. }
            | Kind::IeeeFloatClassify { .. }
            | Kind::NearestIeeeFloatArithmetic { .. }
            | Kind::EstablishByteSequenceConcatenation { .. }
            | Kind::PackedIntegerUnary { .. }
            | Kind::PackedIntegerBinary { .. }
            | Kind::PackedFloatUnary { .. }
            | Kind::PackedFloatBinary { .. }
            | Kind::PackedIntegerTernary { .. }
            | Kind::PackedFloatTernary { .. }
            | Kind::EstablishStructuralArray { .. }
            | Kind::EstablishScalarArray { .. }
            | Kind::EstablishRecord { .. }
            | Kind::EstablishZeroedStructural { .. }
            | Kind::EstablishStructuralLocal { .. }
            | Kind::EstablishCase { .. }
            | Kind::EstablishAccessReference { .. }
            | Kind::ElementViewFixedArray { .. }
            | Kind::BorrowAt { .. }
            | Kind::UpgradeMutability { .. }
            | Kind::ReleaseReference { .. }
            | Kind::EstablishPrimitiveLocal { .. }
            | Kind::PrimitiveLocalStore { .. }
            | Kind::PrimitiveScalarRead { .. }
            | Kind::StructuralScalarFieldRead { .. }
            | Kind::StructuralByteSequenceFieldRead { .. }
            | Kind::StructuralByteSequenceFieldLength { .. }
            | Kind::ByteSequenceStore { .. }
            | Kind::StructuralByteSequenceFieldStore { .. }
            | Kind::StructuralByteViewFieldStore { .. }
            | Kind::StructuralByteSequenceFieldByteStore { .. }
            | Kind::StructuralCaseMembership { .. }
            | Kind::StructuralLeafCopy { .. }
            | Kind::StoreStructuralField { .. }
            | Kind::DecomposeStructuralValue { .. }
            | Kind::EstablishTrivialAffineLocal { .. }
            | Kind::WriteOnlyPrimitiveStore { .. }
            | Kind::HostedWriteByteI32 { .. }
            | Kind::AlphaConsoleReadByte { .. }
            | Kind::AlphaConsoleWriteByte { .. }
            | Kind::StructuralScalarFieldStore { .. }
            | Kind::EstablishByteSequenceLiteral { .. }
            | Kind::ByteSequenceSubslice { .. }
            | Kind::ByteSequenceWrite { .. }
            | Kind::ByteSequenceRead { .. }
            | Kind::ByteSequenceLength { .. }
            | Kind::ByteSequencePredicate { .. }
            | Kind::ByteSequenceEqual { .. }
            | Kind::EstablishElementView { .. }
            | Kind::ElementViewWrite { .. }
            | Kind::ElementViewSubslice { .. }
            | Kind::ElementViewRead { .. }
            | Kind::ElementViewLength { .. }
            | Kind::Constant(_)
            | Kind::WideIntegerConstant { .. }
            | Kind::BooleanNot { .. }
            | Kind::IntegerWiden { .. }
            | Kind::ScalarRepresentationView { .. }
            | Kind::ScalarSelect { .. }
            | Kind::ScalarClassify { .. }
            | Kind::ScalarDeclassify { .. }
            | Kind::IntegerExactCast { .. }
            | Kind::Call(_)
            | Kind::BoundarySettlement(_)
            | Kind::NormalizedForeignCall(_)
            | Kind::SaturatingBinary { .. }
            | Kind::TrappingBinary { .. }
            | Kind::TrappingConvert { .. }
            | Kind::WrappingRemainder { .. }
            | Kind::WrappingDivide { .. }
            | Kind::WrappingAdd { .. }
            | Kind::WrappingSubtract { .. }
            | Kind::WrappingMultiply { .. }
            | Kind::WrappingShiftLeft { .. }
            | Kind::WrappingShiftRight { .. }
            | Kind::ExactShiftLeft { .. }
            | Kind::ExactShiftRight { .. }
            | Kind::ExactBinary { .. }
            | Kind::BitwiseAnd { .. }
            | Kind::BitwiseOr { .. }
            | Kind::BitwiseXor { .. }
            | Kind::BitwiseNot { .. }
            | Kind::BitOp { .. }
            | Kind::Compare { .. } => {}
        }
    }

    // 3. All structural bindings on the backedge must resolve to identity.
    for binding in &backedge.structural_bindings {
        if !binding.semantic.argument.path.is_empty() {
            return None;
        }
        let resolved = resolve_place_alias(&place_aliases, binding.semantic.argument.place);
        if resolved != binding.semantic.parameter {
            return None;
        }
    }

    // Classify backedge scalar bindings: one `iv -> iv_next`, at most one
    // reduction `acc -> acc_next`, all others identity.
    let mut iv_next: Option<ValueId> = None;
    let mut reduction_binding: Option<(ValueId, ValueId)> = None;
    for binding in &backedge.bindings {
        if binding.parameter == iv {
            iv_next = Some(binding.argument);
        } else if binding.argument == binding.parameter {
            continue;
        } else if reduction_binding.is_none() {
            reduction_binding = Some((binding.parameter, binding.argument));
        } else {
            return None;
        }
    }
    let iv_next = iv_next?;
    if iv_next == iv {
        return None;
    }

    let mut body_defs: Vec<(ValueId, usize)> = Vec::new();
    for (inst_index, inst) in body_insts.iter().enumerate() {
        if let Some(inst_result) = inst.result {
            body_defs.push((inst_result.value, inst_index));
        }
    }
    let find_body_def = |value: ValueId| -> Option<usize> {
        body_defs
            .iter()
            .find_map(|&(id, inst_index)| (id == value).then_some(inst_index))
    };

    // 4. Verify `iv_next == iv + 1` (or `1 + iv`).
    let iv_next_idx = find_body_def(iv_next)?;
    let iv_one_const_idx = match body_insts[iv_next_idx].kind().as_ref() {
        Kind::ExactBinary {
            operator: ExactOp::Add,
            left,
            right,
            ..
        }
        | Kind::WrappingAdd { left, right } => {
            let other = if *left == iv {
                *right
            } else if *right == iv {
                *left
            } else {
                return None;
            };
            let const_idx = find_body_def(other)?;
            match *body_insts[const_idx].kind() {
                Kind::Constant(value) if integer_constant_i64(value) == Some(1) => const_idx,
                Kind::InstallStaticInterrupt { .. }
                | Kind::StaticInterrupt { .. }
                | Kind::AccessLifecycle { .. }
                | Kind::EstablishActivationClaim { .. }
                | Kind::ReleaseActivationClaim { .. }
                | Kind::SplitActivationClaim { .. }
                | Kind::MergeActivationClaim { .. }
                | Kind::CoreResidentStore { .. }
                | Kind::CoreResidentLoad { .. }
                | Kind::CoreResidentProject { .. }
                | Kind::EstablishNativeCodeLayout { .. }
                | Kind::ProgramImageAddress { .. }
                | Kind::MachineAddress { .. }
                | Kind::ObserveStorageLocation { .. }
                | Kind::ActivateTaskRegister { .. }
                | Kind::ReloadSegmentDescriptors { .. }
                | Kind::ReadSegmentSelector { .. }
                | Kind::ReadTaskRegister { .. }
                | Kind::GlobalDescriptorTable { .. }
                | Kind::FxState { .. }
                | Kind::RegisterAccess { .. }
                | Kind::PortWrite { .. }
                | Kind::AccessorScalarAccess { .. }
                | Kind::AtomicFence { .. }
                | Kind::SelectMachine { .. }
                | Kind::FloatResultPolicy { .. }
                | Kind::AtomicAccess { .. }
                | Kind::IeeeFloatCompare { .. }
                | Kind::IeeeFloatClassify { .. }
                | Kind::NearestIeeeFloatArithmetic { .. }
                | Kind::EstablishByteSequenceConcatenation { .. }
                | Kind::PackedIntegerUnary { .. }
                | Kind::PackedIntegerBinary { .. }
                | Kind::PackedFloatUnary { .. }
                | Kind::PackedFloatBinary { .. }
                | Kind::PackedIntegerTernary { .. }
                | Kind::PackedFloatTernary { .. }
                | Kind::EstablishStructuralArray { .. }
                | Kind::EstablishScalarArray { .. }
                | Kind::EstablishRecord { .. }
                | Kind::EstablishZeroedStructural { .. }
                | Kind::EstablishStructuralLocal { .. }
                | Kind::EstablishCase { .. }
                | Kind::EstablishAccessReference { .. }
                | Kind::ElementViewFixedArray { .. }
                | Kind::BorrowAt { .. }
                | Kind::UpgradeMutability { .. }
                | Kind::EstablishReference { .. }
                | Kind::ReleaseReference { .. }
                | Kind::EstablishPrimitiveLocal { .. }
                | Kind::PrimitiveLocalStore { .. }
                | Kind::PrimitiveScalarRead { .. }
                | Kind::StructuralScalarFieldRead { .. }
                | Kind::StructuralByteSequenceFieldRead { .. }
                | Kind::StructuralByteSequenceFieldLength { .. }
                | Kind::ByteSequenceStore { .. }
                | Kind::StructuralByteSequenceFieldStore { .. }
                | Kind::StructuralByteViewFieldStore { .. }
                | Kind::StructuralByteSequenceFieldByteStore { .. }
                | Kind::StructuralCaseMembership { .. }
                | Kind::StructuralLeafCopy { .. }
                | Kind::StoreStructuralField { .. }
                | Kind::DecomposeStructuralValue { .. }
                | Kind::EstablishTrivialAffineLocal { .. }
                | Kind::WriteOnlyPrimitiveStore { .. }
                | Kind::HostedWriteByteI32 { .. }
                | Kind::AlphaConsoleReadByte { .. }
                | Kind::AlphaConsoleWriteByte { .. }
                | Kind::StructuralScalarFieldStore { .. }
                | Kind::EstablishByteSequenceLiteral { .. }
                | Kind::ByteSequenceSubslice { .. }
                | Kind::ByteSequenceWrite { .. }
                | Kind::ByteSequenceRead { .. }
                | Kind::ByteSequenceLength { .. }
                | Kind::ByteSequencePredicate { .. }
                | Kind::ByteSequenceEqual { .. }
                | Kind::EstablishElementView { .. }
                | Kind::ElementViewWrite { .. }
                | Kind::ElementViewSubslice { .. }
                | Kind::ElementViewRead { .. }
                | Kind::ElementViewLength { .. }
                | Kind::Constant(_)
                | Kind::WideIntegerConstant { .. }
                | Kind::BooleanNot { .. }
                | Kind::IntegerWiden { .. }
                | Kind::ScalarRepresentationView { .. }
                | Kind::ScalarSelect { .. }
                | Kind::ScalarClassify { .. }
                | Kind::ScalarDeclassify { .. }
                | Kind::IntegerExactCast { .. }
                | Kind::Call(_)
                | Kind::BoundarySettlement(_)
                | Kind::NormalizedForeignCall(_)
                | Kind::SaturatingBinary { .. }
                | Kind::TrappingBinary { .. }
                | Kind::TrappingConvert { .. }
                | Kind::WrappingRemainder { .. }
                | Kind::WrappingDivide { .. }
                | Kind::WrappingAdd { .. }
                | Kind::WrappingSubtract { .. }
                | Kind::WrappingMultiply { .. }
                | Kind::WrappingShiftLeft { .. }
                | Kind::WrappingShiftRight { .. }
                | Kind::ExactShiftLeft { .. }
                | Kind::ExactShiftRight { .. }
                | Kind::ExactBinary { .. }
                | Kind::BitwiseAnd { .. }
                | Kind::BitwiseOr { .. }
                | Kind::BitwiseXor { .. }
                | Kind::BitwiseNot { .. }
                | Kind::BitOp { .. }
                | Kind::Compare { .. } => return None,
            }
        }
        Kind::InstallStaticInterrupt { .. }
        | Kind::StaticInterrupt { .. }
        | Kind::AccessLifecycle { .. }
        | Kind::EstablishActivationClaim { .. }
        | Kind::ReleaseActivationClaim { .. }
        | Kind::SplitActivationClaim { .. }
        | Kind::MergeActivationClaim { .. }
        | Kind::CoreResidentStore { .. }
        | Kind::CoreResidentLoad { .. }
        | Kind::CoreResidentProject { .. }
        | Kind::EstablishNativeCodeLayout { .. }
        | Kind::ProgramImageAddress { .. }
        | Kind::MachineAddress { .. }
        | Kind::ObserveStorageLocation { .. }
        | Kind::ActivateTaskRegister { .. }
        | Kind::ReloadSegmentDescriptors { .. }
        | Kind::ReadSegmentSelector { .. }
        | Kind::ReadTaskRegister { .. }
        | Kind::GlobalDescriptorTable { .. }
        | Kind::FxState { .. }
        | Kind::RegisterAccess { .. }
        | Kind::PortWrite { .. }
        | Kind::AccessorScalarAccess { .. }
        | Kind::AtomicFence { .. }
        | Kind::SelectMachine { .. }
        | Kind::FloatResultPolicy { .. }
        | Kind::AtomicAccess { .. }
        | Kind::IeeeFloatCompare { .. }
        | Kind::IeeeFloatClassify { .. }
        | Kind::NearestIeeeFloatArithmetic { .. }
        | Kind::EstablishByteSequenceConcatenation { .. }
        | Kind::PackedIntegerUnary { .. }
        | Kind::PackedIntegerBinary { .. }
        | Kind::PackedFloatUnary { .. }
        | Kind::PackedFloatBinary { .. }
        | Kind::PackedIntegerTernary { .. }
        | Kind::PackedFloatTernary { .. }
        | Kind::EstablishStructuralArray { .. }
        | Kind::EstablishScalarArray { .. }
        | Kind::EstablishRecord { .. }
        | Kind::EstablishZeroedStructural { .. }
        | Kind::EstablishStructuralLocal { .. }
        | Kind::EstablishCase { .. }
        | Kind::EstablishAccessReference { .. }
        | Kind::ElementViewFixedArray { .. }
        | Kind::BorrowAt { .. }
        | Kind::UpgradeMutability { .. }
        | Kind::EstablishReference { .. }
        | Kind::ReleaseReference { .. }
        | Kind::EstablishPrimitiveLocal { .. }
        | Kind::PrimitiveLocalStore { .. }
        | Kind::PrimitiveScalarRead { .. }
        | Kind::StructuralScalarFieldRead { .. }
        | Kind::StructuralByteSequenceFieldRead { .. }
        | Kind::StructuralByteSequenceFieldLength { .. }
        | Kind::ByteSequenceStore { .. }
        | Kind::StructuralByteSequenceFieldStore { .. }
        | Kind::StructuralByteViewFieldStore { .. }
        | Kind::StructuralByteSequenceFieldByteStore { .. }
        | Kind::StructuralCaseMembership { .. }
        | Kind::StructuralLeafCopy { .. }
        | Kind::StoreStructuralField { .. }
        | Kind::DecomposeStructuralValue { .. }
        | Kind::EstablishTrivialAffineLocal { .. }
        | Kind::WriteOnlyPrimitiveStore { .. }
        | Kind::HostedWriteByteI32 { .. }
        | Kind::AlphaConsoleReadByte { .. }
        | Kind::AlphaConsoleWriteByte { .. }
        | Kind::StructuralScalarFieldStore { .. }
        | Kind::EstablishByteSequenceLiteral { .. }
        | Kind::ByteSequenceSubslice { .. }
        | Kind::ByteSequenceWrite { .. }
        | Kind::ByteSequenceRead { .. }
        | Kind::ByteSequenceLength { .. }
        | Kind::ByteSequencePredicate { .. }
        | Kind::ByteSequenceEqual { .. }
        | Kind::EstablishElementView { .. }
        | Kind::ElementViewWrite { .. }
        | Kind::ElementViewSubslice { .. }
        | Kind::ElementViewRead { .. }
        | Kind::ElementViewLength { .. }
        | Kind::Constant(_)
        | Kind::WideIntegerConstant { .. }
        | Kind::BooleanNot { .. }
        | Kind::IntegerWiden { .. }
        | Kind::ScalarRepresentationView { .. }
        | Kind::ScalarSelect { .. }
        | Kind::ScalarClassify { .. }
        | Kind::ScalarDeclassify { .. }
        | Kind::IntegerExactCast { .. }
        | Kind::Call(_)
        | Kind::BoundarySettlement(_)
        | Kind::NormalizedForeignCall(_)
        | Kind::SaturatingBinary { .. }
        | Kind::TrappingBinary { .. }
        | Kind::TrappingConvert { .. }
        | Kind::WrappingRemainder { .. }
        | Kind::WrappingDivide { .. }
        | Kind::WrappingSubtract { .. }
        | Kind::WrappingMultiply { .. }
        | Kind::WrappingShiftLeft { .. }
        | Kind::WrappingShiftRight { .. }
        | Kind::ExactShiftLeft { .. }
        | Kind::ExactShiftRight { .. }
        | Kind::ExactBinary { .. }
        | Kind::BitwiseAnd { .. }
        | Kind::BitwiseOr { .. }
        | Kind::BitwiseXor { .. }
        | Kind::BitwiseNot { .. }
        | Kind::BitOp { .. }
        | Kind::Compare { .. } => return None,
    };

    // 5. Inspect all side-effecting instructions in `body_insts`:
    //    - Map: exactly 1 element store, 0 reduction bindings.
    //    - Reduction: 0 stores, 1 reduction binding.
    let mut store_info: Option<(usize, PlaceId, PlaceAccessKind, ValueId, ClosedScalarType)> = None;
    for (inst_index, inst) in body_insts.iter().enumerate() {
        match inst.kind().as_ref() {
            Kind::ElementViewWrite {
                destination,
                index,
                path,
                indices,
                value,
                ..
            } => {
                if store_info.is_some()
                    || reduction_binding.is_some()
                    || !destination.path.is_empty()
                    || !path.is_empty()
                    || !indices.is_empty()
                    || *index != iv
                {
                    return None;
                }
                let ty = selector.value_type(*value)?;
                let base = resolve_place_alias(&place_aliases, destination.place);
                store_info = Some((inst_index, base, PlaceAccessKind::ElementView, *value, ty));
            }
            Kind::ByteSequenceWrite {
                destination,
                indices,
                index,
                value,
                ..
            } => {
                if store_info.is_some()
                    || reduction_binding.is_some()
                    || !destination.path.is_empty()
                    || !indices.is_empty()
                    || *index != iv
                {
                    return None;
                }
                let ty = selector.value_type(*value)?;
                let base = resolve_place_alias(&place_aliases, destination.place);
                store_info = Some((inst_index, base, PlaceAccessKind::ByteSequence, *value, ty));
            }
            Kind::StructuralScalarFieldStore {
                destination,
                path,
                value,
                byte_offset,
                indices,
                ..
            }
            | Kind::WriteOnlyPrimitiveStore {
                destination,
                path,
                value,
                byte_offset,
                indices,
                ..
            } => {
                if store_info.is_some() || reduction_binding.is_some() || *byte_offset != 0 {
                    return None;
                }
                let ty = ClosedScalarType::try_from(value.scalar_type).ok()?;
                let (element_width, _) = element_width_for_type(ty)?;
                let expected_stride = 1u32 << element_width.byte_shift();
                let dst_place = resolve_place_alias(&place_aliases, destination.place());
                match path.as_ref() {
                    [StructuralPathSegment::RuntimeIndex { .. }] => {
                        let [runtime] = indices.as_ref() else {
                            return None;
                        };
                        if runtime.operand.value != iv || runtime.stride != expected_stride {
                            return None;
                        }
                        let kind = selector
                            .local_slot(dst_place)
                            .ok()
                            .map(|slot| {
                                if selector.is_view_or_byte_sequence_place(slot) {
                                    PlaceAccessKind::ElementView
                                } else {
                                    PlaceAccessKind::FixedArray
                                }
                            })
                            .unwrap_or(PlaceAccessKind::FixedArray);
                        store_info = Some((inst_index, dst_place, kind, value.value, ty));
                    }
                    [StructuralPathSegment::Referent] | [] if indices.is_empty() => {
                        let &(_, base, kind, stride) = elem_refs
                            .iter()
                            .find(|&&(place_id, _, _, _)| place_id == dst_place)?;
                        if stride != expected_stride {
                            return None;
                        }
                        store_info = Some((inst_index, base, kind, value.value, ty));
                    }
                    _ => return None,
                }
            }
            Kind::PrimitiveLocalStore { destination, value } => {
                if store_info.is_some() || reduction_binding.is_some() {
                    return None;
                }
                let ty = ClosedScalarType::try_from(value.scalar_type).ok()?;
                let (element_width, _) = element_width_for_type(ty)?;
                let expected_stride = 1u32 << element_width.byte_shift();
                let dst_place = resolve_place_alias(&place_aliases, *destination);
                let &(_, base, kind, stride) = elem_refs
                    .iter()
                    .find(|&&(place_id, _, _, _)| place_id == dst_place)?;
                if stride != expected_stride {
                    return None;
                }
                store_info = Some((inst_index, base, kind, value.value, ty));
            }
            other @ (Kind::InstallStaticInterrupt { .. }
            | Kind::StaticInterrupt { .. }
            | Kind::AccessLifecycle { .. }
            | Kind::EstablishActivationClaim { .. }
            | Kind::ReleaseActivationClaim { .. }
            | Kind::SplitActivationClaim { .. }
            | Kind::MergeActivationClaim { .. }
            | Kind::CoreResidentStore { .. }
            | Kind::CoreResidentLoad { .. }
            | Kind::CoreResidentProject { .. }
            | Kind::EstablishNativeCodeLayout { .. }
            | Kind::ProgramImageAddress { .. }
            | Kind::MachineAddress { .. }
            | Kind::ObserveStorageLocation { .. }
            | Kind::ActivateTaskRegister { .. }
            | Kind::ReloadSegmentDescriptors { .. }
            | Kind::ReadSegmentSelector { .. }
            | Kind::ReadTaskRegister { .. }
            | Kind::GlobalDescriptorTable { .. }
            | Kind::FxState { .. }
            | Kind::RegisterAccess { .. }
            | Kind::PortWrite { .. }
            | Kind::AccessorScalarAccess { .. }
            | Kind::AtomicFence { .. }
            | Kind::SelectMachine { .. }
            | Kind::FloatResultPolicy { .. }
            | Kind::AtomicAccess { .. }
            | Kind::IeeeFloatCompare { .. }
            | Kind::IeeeFloatClassify { .. }
            | Kind::NearestIeeeFloatArithmetic { .. }
            | Kind::EstablishByteSequenceConcatenation { .. }
            | Kind::PackedIntegerUnary { .. }
            | Kind::PackedIntegerBinary { .. }
            | Kind::PackedFloatUnary { .. }
            | Kind::PackedFloatBinary { .. }
            | Kind::PackedIntegerTernary { .. }
            | Kind::PackedFloatTernary { .. }
            | Kind::EstablishStructuralArray { .. }
            | Kind::EstablishScalarArray { .. }
            | Kind::EstablishRecord { .. }
            | Kind::EstablishZeroedStructural { .. }
            | Kind::EstablishStructuralLocal { .. }
            | Kind::EstablishCase { .. }
            | Kind::EstablishAccessReference { .. }
            | Kind::ElementViewFixedArray { .. }
            | Kind::BorrowAt { .. }
            | Kind::UpgradeMutability { .. }
            | Kind::EstablishReference { .. }
            | Kind::ReleaseReference { .. }
            | Kind::EstablishPrimitiveLocal { .. }
            | Kind::PrimitiveScalarRead { .. }
            | Kind::StructuralScalarFieldRead { .. }
            | Kind::StructuralByteSequenceFieldRead { .. }
            | Kind::StructuralByteSequenceFieldLength { .. }
            | Kind::ByteSequenceStore { .. }
            | Kind::StructuralByteSequenceFieldStore { .. }
            | Kind::StructuralByteViewFieldStore { .. }
            | Kind::StructuralByteSequenceFieldByteStore { .. }
            | Kind::StructuralCaseMembership { .. }
            | Kind::StructuralLeafCopy { .. }
            | Kind::StoreStructuralField { .. }
            | Kind::DecomposeStructuralValue { .. }
            | Kind::EstablishTrivialAffineLocal { .. }
            | Kind::HostedWriteByteI32 { .. }
            | Kind::AlphaConsoleReadByte { .. }
            | Kind::AlphaConsoleWriteByte { .. }
            | Kind::EstablishByteSequenceLiteral { .. }
            | Kind::ByteSequenceSubslice { .. }
            | Kind::ByteSequenceRead { .. }
            | Kind::ByteSequenceLength { .. }
            | Kind::ByteSequencePredicate { .. }
            | Kind::ByteSequenceEqual { .. }
            | Kind::EstablishElementView { .. }
            | Kind::ElementViewSubslice { .. }
            | Kind::ElementViewRead { .. }
            | Kind::ElementViewLength { .. }
            | Kind::Constant(_)
            | Kind::WideIntegerConstant { .. }
            | Kind::BooleanNot { .. }
            | Kind::IntegerWiden { .. }
            | Kind::ScalarRepresentationView { .. }
            | Kind::ScalarSelect { .. }
            | Kind::ScalarClassify { .. }
            | Kind::ScalarDeclassify { .. }
            | Kind::IntegerExactCast { .. }
            | Kind::Call(_)
            | Kind::BoundarySettlement(_)
            | Kind::NormalizedForeignCall(_)
            | Kind::SaturatingBinary { .. }
            | Kind::TrappingBinary { .. }
            | Kind::TrappingConvert { .. }
            | Kind::WrappingRemainder { .. }
            | Kind::WrappingDivide { .. }
            | Kind::WrappingAdd { .. }
            | Kind::WrappingSubtract { .. }
            | Kind::WrappingMultiply { .. }
            | Kind::WrappingShiftLeft { .. }
            | Kind::WrappingShiftRight { .. }
            | Kind::ExactShiftLeft { .. }
            | Kind::ExactShiftRight { .. }
            | Kind::ExactBinary { .. }
            | Kind::BitwiseAnd { .. }
            | Kind::BitwiseOr { .. }
            | Kind::BitwiseXor { .. }
            | Kind::BitwiseNot { .. }
            | Kind::BitOp { .. }
            | Kind::Compare { .. }) => {
                if inst.result.is_none() && !is_pure_ignorable_body_inst(other) {
                    return None;
                }
            }
        }
    }

    let (width, is_float, dst_place_opt) = match (&store_info, reduction_binding) {
        (Some((_, dst_place, _, _, ty)), None) => {
            let access = header_structural_access(function, header, *dst_place)?;
            if !matches!(
                access,
                StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
            ) {
                return None;
            }
            let (element_width, is_float_type) = element_width_for_type(*ty)?;
            (element_width, is_float_type, Some(*dst_place))
        }
        (None, Some((acc_val, _))) => {
            if !block_has_value_parameter(function, header, acc_val) {
                return None;
            }
            let ty = selector.value_type(acc_val)?;
            let (element_width, is_float_type) = element_width_for_type(ty)?;
            if is_float_type {
                return None;
            }
            (element_width, false, None)
        }
        _ => return None,
    };

    // 6. Build the pure vector expression DAG.
    let mut places: Vec<LoopPlace> = Vec::new();
    let mut broadcasts: Vec<BroadcastSource> = Vec::new();
    let mut exprs: Vec<VecExpr> = Vec::new();
    let mut value_to_expr: Vec<(ValueId, usize)> = Vec::new();
    let mut visited_insts = vec![false; body_insts.len()];
    visited_insts[iv_next_idx] = true;
    visited_insts[iv_one_const_idx] = true;

    let mut intern_place = |place: PlaceId, kind: PlaceAccessKind| -> Option<usize> {
        let place = resolve_place_alias(&place_aliases, place);
        let access = header_structural_access(function, header, place)?;
        if Some(place) != dst_place_opt
            && !matches!(
                access,
                StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
            )
        {
            return None;
        }
        if let Some(position) = places.iter().position(|entry| entry.place == place) {
            return Some(position);
        }
        if places.len() >= MAX_RVV_PLACES {
            return None;
        }
        let position = places.len();
        places.push(LoopPlace { place, kind });
        Some(position)
    };

    fn intern_broadcast(broadcasts: &mut Vec<BroadcastSource>, source: BroadcastSource) -> usize {
        if let Some(position) = broadcasts.iter().position(|&existing| existing == source) {
            return position;
        }
        let position = broadcasts.len();
        broadcasts.push(source);
        position
    }

    struct VecExprEnv<'a> {
        iv: ValueId,
        width: VectorElementWidth,
        is_float: bool,
        selector: &'a Selector<'a>,
        body_insts: &'a [NativeRow<'a>],
        body_defs: &'a [(ValueId, usize)],
        place_aliases: &'a [(PlaceId, PlaceId)],
    }

    fn build_expr(
        value: ValueId,
        env: &VecExprEnv<'_>,
        visited_insts: &mut [bool],
        intern_place: &mut impl FnMut(PlaceId, PlaceAccessKind) -> Option<usize>,
        broadcasts: &mut Vec<BroadcastSource>,
        exprs: &mut Vec<VecExpr>,
        value_to_expr: &mut Vec<(ValueId, usize)>,
    ) -> Option<usize> {
        let VecExprEnv {
            iv,
            width,
            is_float,
            selector,
            body_insts,
            body_defs,
            place_aliases,
        } = *env;
        if let Some(&(_, expr_idx)) = value_to_expr
            .iter()
            .find(|&&(value_id, _)| value_id == value)
        {
            return Some(expr_idx);
        }
        let val_ty = selector.value_type(value)?;
        let (val_width, val_float) = element_width_for_type(val_ty)?;
        if val_width != width || val_float != is_float {
            return None;
        }
        let Some(&(_, inst_idx)) = body_defs.iter().find(|&&(value_id, _)| value_id == value)
        else {
            let b_src = if is_float {
                BroadcastSource::FloatValue(value)
            } else {
                BroadcastSource::IntValue(value)
            };
            let b_idx = intern_broadcast(broadcasts, b_src);
            let e_idx = exprs.len();
            exprs.push(VecExpr::Broadcast {
                broadcast_index: b_idx,
            });
            value_to_expr.push((value, e_idx));
            return Some(e_idx);
        };
        visited_insts[inst_idx] = true;
        let inst = body_insts[inst_idx];
        let expr = match inst.kind().as_ref() {
            Kind::Constant(constant) => {
                let bits = integer_constant_i64(*constant)?;
                let b_src = if is_float {
                    BroadcastSource::FloatConstant(bits)
                } else {
                    BroadcastSource::IntConstant(bits)
                };
                let b_idx = intern_broadcast(broadcasts, b_src);
                VecExpr::Broadcast {
                    broadcast_index: b_idx,
                }
            }
            Kind::ElementViewRead {
                source,
                index,
                path,
                indices,
                ..
            } => {
                if !source.path.is_empty()
                    || !path.is_empty()
                    || !indices.is_empty()
                    || *index != iv
                {
                    return None;
                }
                let p_idx = intern_place(source.place, PlaceAccessKind::ElementView)?;
                VecExpr::Load { place_index: p_idx }
            }
            Kind::ByteSequenceRead {
                source,
                indices,
                index,
                ..
            } => {
                if !source.path.is_empty() || !indices.is_empty() || *index != iv {
                    return None;
                }
                let p_idx = intern_place(source.place, PlaceAccessKind::ByteSequence)?;
                VecExpr::Load { place_index: p_idx }
            }
            Kind::PrimitiveScalarRead {
                source,
                path,
                indices,
                ..
            } => {
                let [StructuralPathSegment::RuntimeIndex { .. }] = path.as_ref() else {
                    return None;
                };
                let [runtime] = indices.as_ref() else {
                    return None;
                };
                if runtime.operand.value != iv || runtime.stride != (1u32 << width.byte_shift()) {
                    return None;
                }
                let base = resolve_place_alias(place_aliases, *source);
                let kind = selector
                    .local_slot(base)
                    .ok()
                    .map(|slot| {
                        if selector.is_view_or_byte_sequence_place(slot) {
                            PlaceAccessKind::ElementView
                        } else {
                            PlaceAccessKind::FixedArray
                        }
                    })
                    .unwrap_or(PlaceAccessKind::FixedArray);
                let p_idx = intern_place(base, kind)?;
                VecExpr::Load { place_index: p_idx }
            }
            Kind::WrappingAdd { left, right }
            | Kind::WrappingSubtract { left, right }
            | Kind::WrappingMultiply { left, right }
            | Kind::BitwiseAnd { left, right }
            | Kind::BitwiseOr { left, right }
            | Kind::BitwiseXor { left, right }
                if !is_float =>
            {
                let binary_op = match *inst.kind() {
                    Kind::WrappingAdd { .. } => VectorBinaryOp::Add,
                    Kind::WrappingSubtract { .. } => VectorBinaryOp::Sub,
                    Kind::WrappingMultiply { .. } => VectorBinaryOp::Mul,
                    Kind::BitwiseAnd { .. } => VectorBinaryOp::And,
                    Kind::BitwiseOr { .. } => VectorBinaryOp::Or,
                    Kind::BitwiseXor { .. } => VectorBinaryOp::Xor,
                    Kind::InstallStaticInterrupt { .. }
                    | Kind::StaticInterrupt { .. }
                    | Kind::AccessLifecycle { .. }
                    | Kind::EstablishActivationClaim { .. }
                    | Kind::ReleaseActivationClaim { .. }
                    | Kind::SplitActivationClaim { .. }
                    | Kind::MergeActivationClaim { .. }
                    | Kind::CoreResidentStore { .. }
                    | Kind::CoreResidentLoad { .. }
                    | Kind::CoreResidentProject { .. }
                    | Kind::EstablishNativeCodeLayout { .. }
                    | Kind::ProgramImageAddress { .. }
                    | Kind::MachineAddress { .. }
                    | Kind::ObserveStorageLocation { .. }
                    | Kind::ActivateTaskRegister { .. }
                    | Kind::ReloadSegmentDescriptors { .. }
                    | Kind::ReadSegmentSelector { .. }
                    | Kind::ReadTaskRegister { .. }
                    | Kind::GlobalDescriptorTable { .. }
                    | Kind::FxState { .. }
                    | Kind::RegisterAccess { .. }
                    | Kind::PortWrite { .. }
                    | Kind::AccessorScalarAccess { .. }
                    | Kind::AtomicFence { .. }
                    | Kind::SelectMachine { .. }
                    | Kind::FloatResultPolicy { .. }
                    | Kind::AtomicAccess { .. }
                    | Kind::IeeeFloatCompare { .. }
                    | Kind::IeeeFloatClassify { .. }
                    | Kind::NearestIeeeFloatArithmetic { .. }
                    | Kind::EstablishByteSequenceConcatenation { .. }
                    | Kind::PackedIntegerUnary { .. }
                    | Kind::PackedIntegerBinary { .. }
                    | Kind::PackedFloatUnary { .. }
                    | Kind::PackedFloatBinary { .. }
                    | Kind::PackedIntegerTernary { .. }
                    | Kind::PackedFloatTernary { .. }
                    | Kind::EstablishStructuralArray { .. }
                    | Kind::EstablishScalarArray { .. }
                    | Kind::EstablishRecord { .. }
                    | Kind::EstablishZeroedStructural { .. }
                    | Kind::EstablishStructuralLocal { .. }
                    | Kind::EstablishCase { .. }
                    | Kind::EstablishAccessReference { .. }
                    | Kind::ElementViewFixedArray { .. }
                    | Kind::BorrowAt { .. }
                    | Kind::UpgradeMutability { .. }
                    | Kind::EstablishReference { .. }
                    | Kind::ReleaseReference { .. }
                    | Kind::EstablishPrimitiveLocal { .. }
                    | Kind::PrimitiveLocalStore { .. }
                    | Kind::PrimitiveScalarRead { .. }
                    | Kind::StructuralScalarFieldRead { .. }
                    | Kind::StructuralByteSequenceFieldRead { .. }
                    | Kind::StructuralByteSequenceFieldLength { .. }
                    | Kind::ByteSequenceStore { .. }
                    | Kind::StructuralByteSequenceFieldStore { .. }
                    | Kind::StructuralByteViewFieldStore { .. }
                    | Kind::StructuralByteSequenceFieldByteStore { .. }
                    | Kind::StructuralCaseMembership { .. }
                    | Kind::StructuralLeafCopy { .. }
                    | Kind::StoreStructuralField { .. }
                    | Kind::DecomposeStructuralValue { .. }
                    | Kind::EstablishTrivialAffineLocal { .. }
                    | Kind::WriteOnlyPrimitiveStore { .. }
                    | Kind::HostedWriteByteI32 { .. }
                    | Kind::AlphaConsoleReadByte { .. }
                    | Kind::AlphaConsoleWriteByte { .. }
                    | Kind::StructuralScalarFieldStore { .. }
                    | Kind::EstablishByteSequenceLiteral { .. }
                    | Kind::ByteSequenceSubslice { .. }
                    | Kind::ByteSequenceWrite { .. }
                    | Kind::ByteSequenceRead { .. }
                    | Kind::ByteSequenceLength { .. }
                    | Kind::ByteSequencePredicate { .. }
                    | Kind::ByteSequenceEqual { .. }
                    | Kind::EstablishElementView { .. }
                    | Kind::ElementViewWrite { .. }
                    | Kind::ElementViewSubslice { .. }
                    | Kind::ElementViewRead { .. }
                    | Kind::ElementViewLength { .. }
                    | Kind::Constant(_)
                    | Kind::WideIntegerConstant { .. }
                    | Kind::BooleanNot { .. }
                    | Kind::IntegerWiden { .. }
                    | Kind::ScalarRepresentationView { .. }
                    | Kind::ScalarSelect { .. }
                    | Kind::ScalarClassify { .. }
                    | Kind::ScalarDeclassify { .. }
                    | Kind::IntegerExactCast { .. }
                    | Kind::Call(_)
                    | Kind::BoundarySettlement(_)
                    | Kind::NormalizedForeignCall(_)
                    | Kind::SaturatingBinary { .. }
                    | Kind::TrappingBinary { .. }
                    | Kind::TrappingConvert { .. }
                    | Kind::WrappingRemainder { .. }
                    | Kind::WrappingDivide { .. }
                    | Kind::WrappingShiftLeft { .. }
                    | Kind::WrappingShiftRight { .. }
                    | Kind::ExactShiftLeft { .. }
                    | Kind::ExactShiftRight { .. }
                    | Kind::ExactBinary { .. }
                    | Kind::BitwiseNot { .. }
                    | Kind::BitOp { .. }
                    | Kind::Compare { .. } => unreachable!(),
                };
                let left_expr = build_expr(
                    *left,
                    env,
                    visited_insts,
                    intern_place,
                    broadcasts,
                    exprs,
                    value_to_expr,
                )?;
                let right_expr = build_expr(
                    *right,
                    env,
                    visited_insts,
                    intern_place,
                    broadcasts,
                    exprs,
                    value_to_expr,
                )?;
                VecExpr::Binary {
                    op: binary_op,
                    left: left_expr,
                    right: right_expr,
                }
            }
            Kind::NearestIeeeFloatArithmetic {
                realization,
                arguments,
                ..
            } if is_float && realization.format == IeeeFloatFormat::Binary32 => {
                let binary_op = match realization.operation {
                    IeeeFloatArithmeticOperation::Add => VectorBinaryOp::FloatAdd,
                    IeeeFloatArithmeticOperation::Subtract => VectorBinaryOp::FloatSub,
                    IeeeFloatArithmeticOperation::Multiply => VectorBinaryOp::FloatMul,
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
                };
                let [left, right] = *arguments.as_ref() else {
                    return None;
                };
                let left_expr = build_expr(
                    left,
                    env,
                    visited_insts,
                    intern_place,
                    broadcasts,
                    exprs,
                    value_to_expr,
                )?;
                let right_expr = build_expr(
                    right,
                    env,
                    visited_insts,
                    intern_place,
                    broadcasts,
                    exprs,
                    value_to_expr,
                )?;
                VecExpr::Binary {
                    op: binary_op,
                    left: left_expr,
                    right: right_expr,
                }
            }
            Kind::InstallStaticInterrupt { .. }
            | Kind::StaticInterrupt { .. }
            | Kind::AccessLifecycle { .. }
            | Kind::EstablishActivationClaim { .. }
            | Kind::ReleaseActivationClaim { .. }
            | Kind::SplitActivationClaim { .. }
            | Kind::MergeActivationClaim { .. }
            | Kind::CoreResidentStore { .. }
            | Kind::CoreResidentLoad { .. }
            | Kind::CoreResidentProject { .. }
            | Kind::EstablishNativeCodeLayout { .. }
            | Kind::ProgramImageAddress { .. }
            | Kind::MachineAddress { .. }
            | Kind::ObserveStorageLocation { .. }
            | Kind::ActivateTaskRegister { .. }
            | Kind::ReloadSegmentDescriptors { .. }
            | Kind::ReadSegmentSelector { .. }
            | Kind::ReadTaskRegister { .. }
            | Kind::GlobalDescriptorTable { .. }
            | Kind::FxState { .. }
            | Kind::RegisterAccess { .. }
            | Kind::PortWrite { .. }
            | Kind::AccessorScalarAccess { .. }
            | Kind::AtomicFence { .. }
            | Kind::SelectMachine { .. }
            | Kind::FloatResultPolicy { .. }
            | Kind::AtomicAccess { .. }
            | Kind::IeeeFloatCompare { .. }
            | Kind::IeeeFloatClassify { .. }
            | Kind::NearestIeeeFloatArithmetic { .. }
            | Kind::EstablishByteSequenceConcatenation { .. }
            | Kind::PackedIntegerUnary { .. }
            | Kind::PackedIntegerBinary { .. }
            | Kind::PackedFloatUnary { .. }
            | Kind::PackedFloatBinary { .. }
            | Kind::PackedIntegerTernary { .. }
            | Kind::PackedFloatTernary { .. }
            | Kind::EstablishStructuralArray { .. }
            | Kind::EstablishScalarArray { .. }
            | Kind::EstablishRecord { .. }
            | Kind::EstablishZeroedStructural { .. }
            | Kind::EstablishStructuralLocal { .. }
            | Kind::EstablishCase { .. }
            | Kind::EstablishAccessReference { .. }
            | Kind::ElementViewFixedArray { .. }
            | Kind::BorrowAt { .. }
            | Kind::UpgradeMutability { .. }
            | Kind::EstablishReference { .. }
            | Kind::ReleaseReference { .. }
            | Kind::EstablishPrimitiveLocal { .. }
            | Kind::PrimitiveLocalStore { .. }
            | Kind::StructuralScalarFieldRead { .. }
            | Kind::StructuralByteSequenceFieldRead { .. }
            | Kind::StructuralByteSequenceFieldLength { .. }
            | Kind::ByteSequenceStore { .. }
            | Kind::StructuralByteSequenceFieldStore { .. }
            | Kind::StructuralByteViewFieldStore { .. }
            | Kind::StructuralByteSequenceFieldByteStore { .. }
            | Kind::StructuralCaseMembership { .. }
            | Kind::StructuralLeafCopy { .. }
            | Kind::StoreStructuralField { .. }
            | Kind::DecomposeStructuralValue { .. }
            | Kind::EstablishTrivialAffineLocal { .. }
            | Kind::WriteOnlyPrimitiveStore { .. }
            | Kind::HostedWriteByteI32 { .. }
            | Kind::AlphaConsoleReadByte { .. }
            | Kind::AlphaConsoleWriteByte { .. }
            | Kind::StructuralScalarFieldStore { .. }
            | Kind::EstablishByteSequenceLiteral { .. }
            | Kind::ByteSequenceSubslice { .. }
            | Kind::ByteSequenceWrite { .. }
            | Kind::ByteSequenceLength { .. }
            | Kind::ByteSequencePredicate { .. }
            | Kind::ByteSequenceEqual { .. }
            | Kind::EstablishElementView { .. }
            | Kind::ElementViewWrite { .. }
            | Kind::ElementViewSubslice { .. }
            | Kind::ElementViewLength { .. }
            | Kind::WideIntegerConstant { .. }
            | Kind::BooleanNot { .. }
            | Kind::IntegerWiden { .. }
            | Kind::ScalarRepresentationView { .. }
            | Kind::ScalarSelect { .. }
            | Kind::ScalarClassify { .. }
            | Kind::ScalarDeclassify { .. }
            | Kind::IntegerExactCast { .. }
            | Kind::Call(_)
            | Kind::BoundarySettlement(_)
            | Kind::NormalizedForeignCall(_)
            | Kind::SaturatingBinary { .. }
            | Kind::TrappingBinary { .. }
            | Kind::TrappingConvert { .. }
            | Kind::WrappingRemainder { .. }
            | Kind::WrappingDivide { .. }
            | Kind::WrappingAdd { .. }
            | Kind::WrappingSubtract { .. }
            | Kind::WrappingMultiply { .. }
            | Kind::WrappingShiftLeft { .. }
            | Kind::WrappingShiftRight { .. }
            | Kind::ExactShiftLeft { .. }
            | Kind::ExactShiftRight { .. }
            | Kind::ExactBinary { .. }
            | Kind::BitwiseAnd { .. }
            | Kind::BitwiseOr { .. }
            | Kind::BitwiseXor { .. }
            | Kind::BitwiseNot { .. }
            | Kind::BitOp { .. }
            | Kind::Compare { .. } => return None,
        };
        let e_idx = exprs.len();
        exprs.push(expr);
        value_to_expr.push((value, e_idx));
        Some(e_idx)
    }

    let expr_env = VecExprEnv {
        iv,
        width,
        is_float,
        selector,
        body_insts: &body_insts,
        body_defs: &body_defs,
        place_aliases: &place_aliases,
    };

    let output = match (store_info, reduction_binding) {
        (Some((store_idx, dst_place, dst_kind, stored_val, _)), None) => {
            visited_insts[store_idx] = true;
            let dst_place_index = intern_place(dst_place, dst_kind)?;
            let root_expr = build_expr(
                stored_val,
                &expr_env,
                &mut visited_insts,
                &mut intern_place,
                &mut broadcasts,
                &mut exprs,
                &mut value_to_expr,
            )?;
            if !is_float {
                fuse_map_vmacc(&mut exprs);
            }
            LoopOutput::Map {
                dst_place_index,
                root_expr,
            }
        }
        (None, Some((acc_value, acc_next))) => {
            let acc_type = selector.value_type(acc_value)?;
            let acc_next_idx = find_body_def(acc_next)?;
            visited_insts[acc_next_idx] = true;
            let Kind::WrappingAdd { left, right } = *body_insts[acc_next_idx].kind() else {
                return None;
            };
            let addend_val = if left == acc_value {
                right
            } else if right == acc_value {
                left
            } else {
                return None;
            };
            let addend_expr = build_expr(
                addend_val,
                &expr_env,
                &mut visited_insts,
                &mut intern_place,
                &mut broadcasts,
                &mut exprs,
                &mut value_to_expr,
            )?;
            let macc_operands = match exprs[addend_expr] {
                VecExpr::Binary {
                    op: VectorBinaryOp::Mul,
                    left: ml,
                    right: mr,
                } => Some((ml, mr)),
                VecExpr::Load { .. }
                | VecExpr::Broadcast { .. }
                | VecExpr::Binary { .. }
                | VecExpr::MultiplyAccumulate { .. } => None,
            };
            LoopOutput::Reduce {
                acc_value,
                acc_type,
                macc_operands,
                addend_expr,
            }
        }
        _ => return None,
    };

    // Fail closed if ANY unvisited instruction in `body_insts` is not pure, or if
    // any body-defined value escapes outside the loop.
    for (inst_index, &visited) in visited_insts.iter().enumerate() {
        if !visited && !is_pure_ignorable_body_inst(body_insts[inst_index].kind().as_ref()) {
            return None;
        }
    }
    if any_body_def_used_outside(function, header.id, &body_blocks, &body_defs) {
        return None;
    }
    let reserved_vregs =
        usize::from(matches!(output, LoopOutput::Reduce { .. })) + broadcasts.len();
    if reserved_vregs + exprs.len() > MAX_RVV_VREGS || places.is_empty() {
        return None;
    }

    Some(RvvLoopPlan {
        header_block: header.id,
        body_blocks,
        compare_inst_index,
        iv,
        limit,
        iv_signed,
        width,
        places,
        broadcasts,
        exprs,
        output,
    })
}

/// Fuse integer `acc_node + (mul_left * mul_right)` into `VecExpr::MultiplyAccumulate`
/// when both the multiply node and `acc_node` are single-use and `acc_node` is not a
/// hoisted broadcast (which must stay intact across iterations).
fn fuse_map_vmacc(exprs: &mut [VecExpr]) {
    let mut use_count = vec![0usize; exprs.len()];
    for expression in exprs.iter() {
        match *expression {
            VecExpr::Binary { left, right, .. } => {
                use_count[left] += 1;
                use_count[right] += 1;
            }
            VecExpr::MultiplyAccumulate {
                acc,
                mul_left,
                mul_right,
            } => {
                use_count[acc] += 1;
                use_count[mul_left] += 1;
                use_count[mul_right] += 1;
            }
            VecExpr::Load { .. } | VecExpr::Broadcast { .. } => {}
        }
    }
    for expression_index in 0..exprs.len() {
        let VecExpr::Binary {
            op: VectorBinaryOp::Add,
            left,
            right,
        } = exprs[expression_index]
        else {
            continue;
        };
        let try_fuse = |mul_idx: usize, acc_idx: usize, exprs: &[VecExpr]| -> Option<VecExpr> {
            if use_count[mul_idx] != 1 || use_count[acc_idx] != 1 {
                return None;
            }
            if matches!(exprs[acc_idx], VecExpr::Broadcast { .. }) {
                return None;
            }
            if let VecExpr::Binary {
                op: VectorBinaryOp::Mul,
                left: ml,
                right: mr,
            } = exprs[mul_idx]
            {
                Some(VecExpr::MultiplyAccumulate {
                    acc: acc_idx,
                    mul_left: ml,
                    mul_right: mr,
                })
            } else {
                None
            }
        };
        if let Some(fused) = try_fuse(left, right, exprs).or_else(|| try_fuse(right, left, exprs)) {
            exprs[expression_index] = fused;
        }
    }
}

impl Selector<'_> {
    pub(super) fn emit_rvv_loop(
        &mut self,
        header: &NativeBlock<'_>,
        plan: &RvvLoopPlan,
    ) -> Result<(), String> {
        let Terminator::Conditional { when_false, .. } = &header.terminator else {
            return Err("RVV loop header missing conditional terminator".into());
        };
        for (instruction_index, instruction) in header.instructions.iter().enumerate() {
            if instruction_index == plan.compare_inst_index {
                continue;
            }
            self.operation(instruction)?;
        }
        self.emit_rvv_loop_body(when_false, plan)
    }

    fn emit_rvv_loop_body(
        &mut self,
        when_false: &LegalizedScalarSuccessor,
        plan: &RvvLoopPlan,
    ) -> Result<(), String> {
        let rvv_loop_label = self.label();
        let rvv_exit_label = self.label();
        let exit_cond = if plan.iv_signed {
            Condition::GreaterEqual
        } else {
            Condition::GreaterEqualUnsigned
        };
        self.emit(
            Operation::Branch(exit_cond, rvv_exit_label),
            NONE,
            Value(plan.iv),
            Value(plan.limit),
        );

        self.emit(
            Operation::Binary(Alu::Sub),
            REM_REG,
            Value(plan.limit),
            Value(plan.iv),
        );
        let shift = plan.width.byte_shift();
        if shift == 0 {
            self.copy(VL_BYTES_REG, Value(plan.iv));
        } else {
            self.unary(Operation::ShiftLeft(shift), VL_BYTES_REG, Value(plan.iv));
        }

        for (place_index, lp) in plan.places.iter().enumerate() {
            let pointer_register = Fixed(PTR_REGS[place_index]);
            let slot = self.address_of_place(lp.place, pointer_register)?;
            match lp.kind {
                PlaceAccessKind::ElementView => {
                    if let Some(ty) = slot.structural_type {
                        self.deref_if_view_descriptor(ty, pointer_register);
                    }
                }
                PlaceAccessKind::ByteSequence => {
                    self.unary(
                        Operation::Load(Access::Double, 0),
                        pointer_register,
                        pointer_register,
                    );
                }
                PlaceAccessKind::FixedArray => {}
            }
            self.emit(
                Operation::Binary(Alu::Add),
                pointer_register,
                pointer_register,
                VL_BYTES_REG,
            );
        }

        let is_reduction = matches!(plan.output, LoopOutput::Reduce { .. });
        let broadcast_vbase: u8 = u8::from(is_reduction);
        let temp_vbase: u8 = broadcast_vbase + plan.broadcasts.len() as u8;

        if is_reduction || !plan.broadcasts.is_empty() {
            let init_tail = if is_reduction {
                VectorTailPolicy::Undisturbed
            } else {
                VectorTailPolicy::Agnostic
            };
            self.unary(
                Operation::VectorSetLength(plan.width, init_tail),
                VL_REG,
                Fixed(ZERO),
            );
            if is_reduction {
                self.unary(
                    Operation::VectorBroadcastInt,
                    Register::FixedVector(0),
                    Fixed(ZERO),
                );
            }
            for (b_idx, b_src) in plan.broadcasts.iter().enumerate() {
                let vdst = Register::FixedVector(broadcast_vbase + b_idx as u8);
                match *b_src {
                    BroadcastSource::IntValue(value) => {
                        self.unary(Operation::VectorBroadcastInt, vdst, Value(value));
                    }
                    BroadcastSource::IntConstant(0) => {
                        self.unary(Operation::VectorBroadcastInt, vdst, Fixed(ZERO));
                    }
                    BroadcastSource::IntConstant(bits) => {
                        self.constant(VL_BYTES_REG, bits);
                        self.unary(Operation::VectorBroadcastInt, vdst, VL_BYTES_REG);
                    }
                    BroadcastSource::FloatValue(value) => {
                        self.unary(Operation::VectorBroadcastFloat, vdst, Value(value));
                    }
                    BroadcastSource::FloatConstant(bits) => {
                        let source_gpr = if bits == 0 {
                            Fixed(ZERO)
                        } else {
                            self.constant(VL_BYTES_REG, bits);
                            VL_BYTES_REG
                        };
                        self.unary(
                            Operation::FloatMove(FloatMoveOp::SingleFromInt),
                            F_TEMP0,
                            source_gpr,
                        );
                        self.unary(Operation::VectorBroadcastFloat, vdst, F_TEMP0);
                    }
                }
            }
        }

        let loop_tail = if is_reduction {
            VectorTailPolicy::Undisturbed
        } else {
            VectorTailPolicy::Agnostic
        };
        self.simple(Operation::Label(rvv_loop_label));
        self.unary(
            Operation::VectorSetLength(plan.width, loop_tail),
            VL_REG,
            REM_REG,
        );

        let mut expression_vregs = vec![0u8; plan.exprs.len()];
        let mut next_temp = temp_vbase;
        let skip_root_mul = match plan.output {
            LoopOutput::Reduce {
                macc_operands: Some(_),
                addend_expr,
                ..
            } => Some(addend_expr),
            LoopOutput::Map { .. } | LoopOutput::Reduce { .. } => None,
        };
        let live = mark_live_exprs(&plan.exprs, &plan.output);

        for (expression_index, expression) in plan.exprs.iter().enumerate() {
            if !live[expression_index] || skip_root_mul == Some(expression_index) {
                continue;
            }
            match *expression {
                VecExpr::Broadcast { broadcast_index } => {
                    expression_vregs[expression_index] = broadcast_vbase + broadcast_index as u8;
                }
                VecExpr::Load { place_index } => {
                    let virtual_register = next_temp;
                    next_temp += 1;
                    expression_vregs[expression_index] = virtual_register;
                    self.unary(
                        Operation::VectorLoad(plan.width),
                        Register::FixedVector(virtual_register),
                        Fixed(PTR_REGS[place_index]),
                    );
                }
                VecExpr::Binary {
                    op: binary_op,
                    left,
                    right,
                } => {
                    let virtual_register = next_temp;
                    next_temp += 1;
                    expression_vregs[expression_index] = virtual_register;
                    self.emit(
                        Operation::VectorBinary(binary_op),
                        Register::FixedVector(virtual_register),
                        Register::FixedVector(expression_vregs[left]),
                        Register::FixedVector(expression_vregs[right]),
                    );
                }
                VecExpr::MultiplyAccumulate {
                    acc,
                    mul_left,
                    mul_right,
                } => {
                    let vdst = expression_vregs[acc];
                    expression_vregs[expression_index] = vdst;
                    self.emit(
                        Operation::VectorBinary(VectorBinaryOp::MultiplyAccumulate),
                        Register::FixedVector(vdst),
                        Register::FixedVector(expression_vregs[mul_left]),
                        Register::FixedVector(expression_vregs[mul_right]),
                    );
                }
            }
        }

        match plan.output {
            LoopOutput::Map {
                dst_place_index,
                root_expr,
            } => {
                self.emit(
                    Operation::VectorStore(plan.width),
                    NONE,
                    Fixed(PTR_REGS[dst_place_index]),
                    Register::FixedVector(expression_vregs[root_expr]),
                );
            }
            LoopOutput::Reduce {
                macc_operands: Some((ml, mr)),
                ..
            } => {
                self.emit(
                    Operation::VectorBinary(VectorBinaryOp::MultiplyAccumulate),
                    Register::FixedVector(0),
                    Register::FixedVector(expression_vregs[ml]),
                    Register::FixedVector(expression_vregs[mr]),
                );
            }
            LoopOutput::Reduce { addend_expr, .. } => {
                self.emit(
                    Operation::VectorBinary(VectorBinaryOp::Add),
                    Register::FixedVector(0),
                    Register::FixedVector(0),
                    Register::FixedVector(expression_vregs[addend_expr]),
                );
            }
        }

        let step_register = if shift == 0 {
            VL_REG
        } else {
            self.unary(Operation::ShiftLeft(shift), VL_BYTES_REG, VL_REG);
            VL_BYTES_REG
        };
        for &pointer_reg in PTR_REGS.iter().take(plan.places.len()) {
            let pointer_register = Fixed(pointer_reg);
            self.emit(
                Operation::Binary(Alu::Add),
                pointer_register,
                pointer_register,
                step_register,
            );
        }
        self.emit(Operation::Binary(Alu::Sub), REM_REG, REM_REG, VL_REG);
        self.emit(
            Operation::Branch(Condition::NotEqual, rvv_loop_label),
            NONE,
            REM_REG,
            Fixed(ZERO),
        );

        if let LoopOutput::Reduce {
            acc_value,
            acc_type,
            ..
        } = plan.output
        {
            self.unary(
                Operation::VectorSetLength(plan.width, VectorTailPolicy::Agnostic),
                VL_REG,
                Fixed(ZERO),
            );
            self.unary(
                Operation::VectorMoveFromScalar,
                Register::FixedVector(1),
                Value(acc_value),
            );
            self.emit(
                Operation::VectorBinary(VectorBinaryOp::ReduceSum),
                Register::FixedVector(1),
                Register::FixedVector(0),
                Register::FixedVector(1),
            );
            self.unary(
                Operation::VectorMoveToScalar,
                Parameter(acc_value),
                Register::FixedVector(1),
            );
            self.normalize(Parameter(acc_value), Value(acc_value), acc_type);
        }

        self.copy(Parameter(plan.iv), Value(plan.limit));

        self.simple(Operation::Label(rvv_exit_label));
        self.successor(when_false)?;
        Ok(())
    }
}

/// Reverse-topological O(N) liveness sweep over `exprs` (children always precede parents).
fn mark_live_exprs(expressions: &[VecExpr], output: &LoopOutput) -> Vec<bool> {
    let mut live = vec![false; expressions.len()];
    match *output {
        LoopOutput::Map { root_expr, .. } => {
            if let Some(slot) = live.get_mut(root_expr) {
                *slot = true;
            }
        }
        LoopOutput::Reduce {
            macc_operands: Some((ml, mr)),
            ..
        } => {
            if let Some(slot) = live.get_mut(ml) {
                *slot = true;
            }
            if let Some(slot) = live.get_mut(mr) {
                *slot = true;
            }
        }
        LoopOutput::Reduce { addend_expr, .. } => {
            if let Some(slot) = live.get_mut(addend_expr) {
                *slot = true;
            }
        }
    }
    for expression_index in (0..expressions.len()).rev() {
        if !live[expression_index] {
            continue;
        }
        match expressions[expression_index] {
            VecExpr::Binary { left, right, .. } => {
                live[left] = true;
                live[right] = true;
            }
            VecExpr::MultiplyAccumulate {
                acc,
                mul_left,
                mul_right,
            } => {
                live[acc] = true;
                live[mul_left] = true;
                live[mul_right] = true;
            }
            VecExpr::Load { .. } | VecExpr::Broadcast { .. } => {}
        }
    }
    live
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::isa_riscv64::MachineId;
    use semantic_vocabulary::{ClosedIntegerType, EdgeId, IntegerSign};

    #[test]
    fn fuse_map_vmacc_respects_single_use_and_preserves_hoisted_broadcasts() {
        // `load(0) + (load(1) * bcast(0))` -> fused into `MultiplyAccumulate`.
        let mut exprs = vec![
            VecExpr::Load { place_index: 0 },
            VecExpr::Load { place_index: 1 },
            VecExpr::Broadcast { broadcast_index: 0 },
            VecExpr::Binary {
                op: VectorBinaryOp::Mul,
                left: 1,
                right: 2,
            },
            VecExpr::Binary {
                op: VectorBinaryOp::Add,
                left: 0,
                right: 3,
            },
        ];
        fuse_map_vmacc(&mut exprs);
        assert!(matches!(
            exprs[4],
            VecExpr::MultiplyAccumulate {
                acc: 0,
                mul_left: 1,
                mul_right: 2,
            }
        ));
        let live = mark_live_exprs(
            &exprs,
            &LoopOutput::Map {
                dst_place_index: 0,
                root_expr: 4,
            },
        );
        // Fused multiply node 3 is dead; loads 0, 1, broadcast 2, and macc 4 are live.
        assert_eq!(live, vec![true, true, true, false, true]);

        // Broadcast accumulator must NOT be overwritten by `vmacc.vv`.
        let mut bcast_acc = vec![
            VecExpr::Load { place_index: 0 },
            VecExpr::Broadcast { broadcast_index: 0 },
            VecExpr::Binary {
                op: VectorBinaryOp::Mul,
                left: 0,
                right: 0,
            },
            VecExpr::Binary {
                op: VectorBinaryOp::Add,
                left: 1,
                right: 2,
            },
        ];
        fuse_map_vmacc(&mut bcast_acc);
        assert!(matches!(
            bcast_acc[3],
            VecExpr::Binary {
                op: VectorBinaryOp::Add,
                ..
            }
        ));
    }

    #[test]
    fn emit_rvv_loop_elides_e8_step_copy_and_zero_constant_broadcast_materialization() {
        let machine = MachineId::new(1).unwrap();
        let entry = BlockId::new(1).unwrap();
        let exit = BlockId::new(2).unwrap();
        let iv = ValueId::new(1).unwrap();
        let limit = ValueId::new(2).unwrap();
        let p0 = PlaceId::new(1).unwrap();
        let p1 = PlaceId::new(2).unwrap();
        let u64_ty =
            ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let exit_edge = LegalizedScalarSuccessor {
            edge: EdgeId::new(2).unwrap(),
            target: exit,
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            work: Vec::new().into(),
            cleanup_calls: Vec::new().into(),
        };
        let mut data = Vec::new();
        let mut selector = Selector {
            machine,
            code: Vec::new(),
            locals: vec![
                LocalSlot {
                    place: p0,
                    slot_index: 0,
                    byte_size: 16,
                    alignment: 8,
                    kind: PlaceKind::Owned,
                    structural_type: None,
                },
                LocalSlot {
                    place: p1,
                    slot_index: 1,
                    byte_size: 16,
                    alignment: 8,
                    kind: PlaceKind::Owned,
                    structural_type: None,
                },
            ],
            local_layouts: vec![(16, 8), (16, 8)],
            sret_slot: None,
            parallel_scalar_slots: Vec::new(),
            parallel_structural_slots: Vec::new(),
            float_values: Vec::new(),
            value_types: vec![(iv, u64_ty), (limit, u64_ty)],
            resolver: None,
            layouts: None,
            data: &mut data,
            label_count: 0,
        };
        let plan = RvvLoopPlan {
            header_block: entry,
            body_blocks: Vec::new(),
            compare_inst_index: usize::MAX,
            iv,
            limit,
            iv_signed: false,
            width: VectorElementWidth::E8,
            places: vec![
                LoopPlace {
                    place: p0,
                    kind: PlaceAccessKind::FixedArray,
                },
                LoopPlace {
                    place: p1,
                    kind: PlaceAccessKind::FixedArray,
                },
            ],
            broadcasts: vec![
                BroadcastSource::IntConstant(0),
                BroadcastSource::FloatConstant(0),
            ],
            exprs: vec![
                VecExpr::Load { place_index: 0 },
                VecExpr::Broadcast { broadcast_index: 0 },
                VecExpr::Binary {
                    op: VectorBinaryOp::Add,
                    left: 0,
                    right: 1,
                },
            ],
            output: LoopOutput::Map {
                dst_place_index: 1,
                root_expr: 2,
            },
        };
        selector.emit_rvv_loop_body(&exit_edge, &plan).unwrap();
        let code = &selector.code;
        // Zero-constant broadcasts must NOT emit `Constant(0)` into `VL_BYTES_REG`.
        assert!(
            !code
                .iter()
                .any(|inst| matches!(inst.operation, Operation::Constant(0)))
        );
        assert!(code.iter().any(|inst| {
            matches!(inst.operation, Operation::VectorBroadcastInt) && inst.left == Fixed(ZERO)
        }));
        assert!(code.iter().any(|inst| {
            matches!(
                inst.operation,
                Operation::FloatMove(FloatMoveOp::SingleFromInt)
            ) && inst.left == Fixed(ZERO)
        }));
        // Inner E8 pointer advance must add `VL_REG` directly without copying to `VL_BYTES_REG`.
        assert!(code.iter().any(|inst| {
            matches!(inst.operation, Operation::Binary(Alu::Add))
                && inst.destination == Fixed(PTR_REGS[0])
                && inst.right == VL_REG
        }));
        assert!(!code.iter().any(|inst| {
            matches!(inst.operation, Operation::AddImmediate(0))
                && inst.destination == VL_BYTES_REG
                && inst.left == VL_REG
        }));
    }
}
