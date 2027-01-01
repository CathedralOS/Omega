// Target-gated algebraic, strength-reduction, range-based, and SIMD rewrite
// saturation rules over `AeGraph` for downstream DP extraction.

use operation_evidence::value_ranges::ValueRange;
use selected_instructions::{SelectI64Condition, ShiftDirection, ShiftedAluOp};

use super::RegFileClass;
use super::egraph::{AeGraph, EClassId, ENode, ENodeId, VectorLaneWidth};
use super::pure::PureOp;
use selected_instructions::{OperandValueWidth, ZeroIdentity};

/// Statically known outcome of an architectural compare immediately preceding a
/// pure region (`CompareI64`, `CompareI64Zero`, or `CompareI64Immediate`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct KnownFlagOutcome {
    pub(crate) lhs: u64,
    pub(crate) rhs: u64,
}

impl KnownFlagOutcome {
    #[inline]
    pub(crate) const fn eval(self, cond: SelectI64Condition) -> bool {
        match cond {
            SelectI64Condition::Equal => self.lhs == self.rhs,
            SelectI64Condition::NotEqual => self.lhs != self.rhs,
            SelectI64Condition::U64LessThan => self.lhs < self.rhs,
            SelectI64Condition::I64LessThan => (self.lhs as i64) < (self.rhs as i64),
            SelectI64Condition::U64GreaterOrEqual => self.lhs >= self.rhs,
            SelectI64Condition::I64GreaterOrEqual => (self.lhs as i64) >= (self.rhs as i64),
            SelectI64Condition::U64LessOrEqual => self.lhs <= self.rhs,
            SelectI64Condition::I64LessOrEqual => (self.lhs as i64) <= (self.rhs as i64),
            SelectI64Condition::U64GreaterThan => self.lhs > self.rhs,
            SelectI64Condition::I64GreaterThan => (self.lhs as i64) > (self.rhs as i64),
        }
    }
}

/// Target-specific legality flags governing which ISA-specialized e-nodes may
/// be registered during saturation.
#[derive(Debug, Clone, Copy)]
pub(crate) struct TargetRewriteCaps {
    /// Maximum shift for `AddShiftedLeftI64` (`63` on AArch64, `3` on x86-64, `0` if unavailable).
    pub(crate) max_add_shifted_left: u8,
    /// Whether `MultiplyAddI64` (`madd`) is available (AArch64).
    pub(crate) has_madd: bool,
    /// Whether `ShiftedAluI64` is available (AArch64).
    pub(crate) has_shifted_alu: bool,
    pub(crate) has_select_transform: bool,
    pub(crate) has_materialize_boolean: bool,
    pub(crate) architecture: target::Architecture,
    /// The row must preserve all live units in addition to encoding the offset.
    pub(crate) has_add_imm: bool,
    /// The target has a two-operand product row whose clobbers are safe here.
    pub(crate) has_mul_imm: bool,
    pub(crate) has_sub_imm: bool,
    /// Whether `Shift*I64Immediate` / `BitwiseAndI64Mask` are safe to introduce
    /// (always true on AArch64; on x86-64 requires condition flags not live).
    pub(crate) can_introduce_shift_or_mask: bool,
    /// Whether 128-bit `PackedMulAddI16x8Reg` / `PackedMulSubI16x8Reg` (`mla.8h` / `mls.8h`)
    /// is available as a single fused instruction (AArch64).
    pub(crate) has_vec_mul_add_i16x8: bool,
    /// Whether 128-bit `PackedMulAddI32x4Reg` / `PackedMulSubI32x4Reg` (`mla.4s` / `mls.4s`)
    /// is available as a single fused op (AArch64).
    pub(crate) has_vec_mul_add_i32x4: bool,
    /// Whether `PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg` (`sqshrun.8b`) is available (AArch64).
    pub(crate) has_vec_sra_narrow_u8x8: bool,
    /// Whether `PackedMaterializeZero` (`movi v, #0` / `pxor xmm, xmm`) is available.
    pub(crate) has_vec_zero: bool,
    pub(crate) has_sse_zero: bool,
    pub(crate) has_wide_zero: bool,
    pub(crate) has_zmm_zero: bool,
    /// Whether `PackedAddI16x8Reg` (`add.8h` / `vpaddw`) is available.
    pub(crate) has_vec_add_i16x8: bool,
    /// Whether `PackedSubI16x8Reg` (`sub.8h` / `vpsubw`) is available.
    pub(crate) has_vec_sub_i16x8: bool,
    /// Whether `PackedMulI16x8Reg` (`mul.8h` / `vpmullw`) is available.
    pub(crate) has_vec_mul_i16x8: bool,
    /// Whether `PackedShiftRightArithmeticI16x8Reg` (`sshr.8h` / `vpsraw`) is available.
    pub(crate) has_vec_sra_i16x8: bool,
    /// Whether `PackedPackI32x4PairToI16x8SaturatingReg` is available for recursive narrowing.
    pub(crate) has_vec_pack_i32x4_to_i16x8: bool,
    /// Statically known flag outcome from a preceding constant/self compare, if any.
    pub(crate) known_flags: Option<KnownFlagOutcome>,
}

impl TargetRewriteCaps {
    fn admits_subtract(self, magnitude: u64) -> bool {
        self.has_sub_imm
            && magnitude != 0
            && register_environment::admits_scalar_unsigned_immediate(self.architecture, magnitude)
    }

    fn admits_add(self, offset: i32) -> bool {
        self.has_add_imm
            && register_environment::admits_scalar_add_offset(self.architecture, offset)
    }
}

/// Reusable scratch buffers hoisted across all saturation rounds and nodes
/// so `saturate` avoids per-class and per-node `Vec` heap allocations.
#[derive(Default)]
struct RewriteScratch {
    nodes: Vec<ENodeId>, // Shared snapshot stack for current class, first operand, and second operand nodes so rewrites can mutate `eg`.
    known_bits: super::known_bits::KnownBitsScratch, // Reusable known-zero/one bit analysis scratch.
}

/// Reusable saturation buffers hoisted across pure regions.
#[derive(Default)]
pub(crate) struct SaturateScratch {
    pending_equivs: Vec<(EClassId, ENode)>,
    pending_unions: Vec<(EClassId, EClassId)>,
    rewrite: RewriteScratch,
}

/// Saturates `graph` up to `max_iters` rounds, stopping early at fixed point.
#[cfg(test)]
pub(crate) fn saturate(graph: &mut AeGraph, caps: TargetRewriteCaps, max_iters: usize) {
    let _ = SaturateScratch::default().saturate(graph, caps, max_iters);
}

impl SaturateScratch {
    /// Saturates `graph` up to `max_iters` rounds reusing `self` buffers, returning `true` iff
    /// any union or equivalent e-node was added.
    pub(crate) fn saturate(
        &mut self,
        graph: &mut AeGraph,
        caps: TargetRewriteCaps,
        max_iters: usize,
    ) -> bool {
        let scratch = self;
        let mut any_changed = false;
        for _ in 0..max_iters {
            scratch.pending_equivs.clear();
            scratch.pending_unions.clear();
            scratch.rewrite.known_bits.collect(
                graph,
                &mut scratch.pending_equivs,
                &mut scratch.pending_unions,
            );

            let class_count = graph.class_count();
            for class_raw in 0..class_count {
                let class = EClassId(class_raw as u32);
                if !graph.is_canonical(class) {
                    continue;
                }
                scratch.rewrite.nodes.clear();
                scratch
                    .rewrite
                    .nodes
                    .extend_from_slice(graph.class_nodes(class));
                let class_end = scratch.rewrite.nodes.len();
                for index in 0..class_end {
                    let node_id = scratch.rewrite.nodes[index];
                    let node = graph.node(node_id);
                    scratch.rewrite.nodes.truncate(class_end);
                    scratch.collect_node_rewrites(graph, class, node, caps, class_end);
                }
            }

            let mut changed = false;
            for (first, second) in scratch.pending_unions.drain(..) {
                if graph.union_acyclic(first, second) {
                    changed = true;
                }
            }
            for (class, node) in scratch.pending_equivs.drain(..) {
                if graph.add_equivalent(class, node) {
                    changed = true;
                }
            }
            if !changed {
                break;
            }
            any_changed = true;
            graph.rebuild();
        }
        any_changed
    }
}

fn balance_associative_chain(
    graph: &mut AeGraph,
    class: EClassId,
    left: EClassId,
    right: EClassId,
    decompose: impl Fn(ENode) -> Option<(EClassId, EClassId)>,
    construct: impl Fn(EClassId, EClassId) -> ENode,
    equivs: &mut Vec<(EClassId, ENode)>,
) {
    let has_op = |graph: &AeGraph, target: EClassId| {
        graph
            .class_nodes(target)
            .iter()
            .any(|&node_id| decompose(graph.node(node_id)).is_some())
    };
    let left_has_op = has_op(graph, left);
    let right_has_op = has_op(graph, right);

    // Balance a depth>=3 left-leaning chain `(((x op y) op b) op c)` -> `((x op y) op (b op c))`
    // only when the opposite side is a non-op leaf, so the balanced result reaches a fixed point
    // immediately in one round without e-graph blowup.
    if left_has_op && !right_has_op {
        let mut candidate = None;
        for &node_id in graph.class_nodes(left) {
            if let Some((inner_left, inner_right)) = decompose(graph.node(node_id))
                && inner_left != class
                && inner_right != class
                && inner_left != right
                && inner_right != right
            {
                if has_op(graph, inner_left) {
                    candidate = Some((inner_left, inner_right, right));
                    break;
                }
                if has_op(graph, inner_right) {
                    candidate = Some((inner_right, inner_left, right));
                    break;
                }
            }
        }
        if let Some((heavy_subtree, middle_leaf, outer_leaf)) = candidate {
            let right_pair = graph.add(construct(middle_leaf, outer_leaf));
            equivs.push((class, construct(heavy_subtree, right_pair)));
        }
    } else if right_has_op && !left_has_op {
        let mut candidate = None;
        for &node_id in graph.class_nodes(right) {
            if let Some((inner_left, inner_right)) = decompose(graph.node(node_id))
                && inner_left != class
                && inner_right != class
                && inner_left != left
                && inner_right != left
            {
                if has_op(graph, inner_right) {
                    candidate = Some((left, inner_left, inner_right));
                    break;
                }
                if has_op(graph, inner_left) {
                    candidate = Some((left, inner_right, inner_left));
                    break;
                }
            }
        }
        if let Some((outer_leaf, middle_leaf, heavy_subtree)) = candidate {
            let left_pair = graph.add(construct(outer_leaf, middle_leaf));
            equivs.push((class, construct(left_pair, heavy_subtree)));
        }
    }
}

enum Fold {
    Value(EClassId),
    Node(ENode),
}

fn algebraic_fold(graph: &AeGraph, node: ENode, caps: TargetRewriteCaps) -> Option<Fold> {
    let kind = if let ENode::PureOp(operation, children) = node {
        use selected_instructions::SelectedInstructionKind as Kind;
        let kind = operation.kind(&graph.forms);
        if operation.arity() == 1
            && matches!(
                kind,
                Kind::AddressOffset { byte_offset: 0 }
                    | Kind::BitwiseAndI64Immediate { mask: 0 }
                    | Kind::BitwiseOrI64Immediate { mask: 0 }
                    | Kind::BitwiseXorI64Immediate { mask: 0 }
                    | Kind::WrappingMultiplyI64Immediate { immediate: 0 }
            )
        {
            let properties = kind.algebraic_properties();
            return if properties.zero_absorbing {
                Some(Fold::Node(ENode::Const(0)))
            } else if properties.zero_identity != ZeroIdentity::None {
                Some(Fold::Value(children[0]))
            } else {
                None
            };
        }
        if operation.arity() != 2 {
            return None;
        }
        kind
    } else {
        node.binary_form()?
    };
    let properties = kind.algebraic_properties();
    let ([left, right, _], _) = node.children();
    let zero = |child| graph.const_val(child) == Some(0) || graph.is_vec_zero(child);
    if (properties.self_inverse_to_zero && left == right)
        || (properties.zero_absorbing && (zero(right) || (properties.commutative && zero(left))))
    {
        let replacement = match node.reg_class() {
            RegFileClass::Gpr => ENode::Const(0),
            RegFileClass::Vec128 if caps.has_vec_zero => ENode::VecZero,
            RegFileClass::Vec128 if caps.has_sse_zero => {
                ENode::PureOp(PureOp::SSE_ZERO, [EClassId(0); 3])
            }
            RegFileClass::Vec256 if caps.has_wide_zero => {
                ENode::PureOp(PureOp::ZERO256, [EClassId(0); 3])
            }
            RegFileClass::Vec512 if caps.has_zmm_zero => {
                ENode::PureOp(PureOp::ZERO512, [EClassId(0); 3])
            }
            RegFileClass::Vec128
            | RegFileClass::Vec256
            | RegFileClass::Vec512
            | RegFileClass::Float32
            | RegFileClass::Float64 => return None,
        };
        return Some(Fold::Node(replacement));
    }

    // Preserve normalization even when an identity returns a narrow
    // input. Word shifts write 32 bits and signed saturation sign-extends.
    let identity = |input| {
        use selected_instructions::SelectedInstructionKind as Kind;
        if properties.value_width != OperandValueWidth::Scalar32 {
            Fold::Value(input)
        } else if let Kind::SaturatingAdd { carrier } | Kind::SaturatingSubtract { carrier } = kind
        {
            let width = carrier.bits() as u8;
            Fold::Node(if carrier.is_signed() {
                ENode::Sext(input, width)
            } else {
                ENode::Zext(input, width)
            })
        } else {
            Fold::Node(ENode::Zext(input, 32))
        }
    };
    if (properties.idempotent && left == right)
        || (properties.zero_identity != ZeroIdentity::None && zero(right))
    {
        return Some(identity(left));
    }
    if properties.zero_identity == ZeroIdentity::BothOperands && zero(left) {
        return Some(identity(right));
    }

    // (a op b) op a. Only cancel through the very same associative
    // operation, including the carrier and every encoded immediate.
    if properties.associative
        && properties.commutative
        && (properties.idempotent
            || (properties.self_inverse_to_zero
                && properties.zero_identity == ZeroIdentity::BothOperands))
    {
        for (nested, repeated) in [(left, right), (right, left)] {
            for &member in graph.class_nodes(nested) {
                let inner = graph.node(member);
                let same_form = if let ENode::PureOp(inner_op, _) = inner {
                    matches!(node, ENode::PureOp(outer_op, _) if outer_op == inner_op)
                } else {
                    inner.binary_form() == Some(kind)
                };
                if same_form {
                    let ([first, second, _], _) = inner.children();
                    if first == repeated || second == repeated {
                        return Some(identity(if properties.idempotent {
                            nested
                        } else if first == repeated {
                            second
                        } else {
                            first
                        }));
                    }
                }
            }
        }
    }
    None
}

fn add_offset_alternatives(
    class: EClassId,
    base: EClassId,
    displacement: u64,
    caps: TargetRewriteCaps,
    alternatives: &mut Vec<(EClassId, ENode)>,
) {
    if let Ok(offset) = i32::try_from(displacement as i64)
        && caps.admits_add(offset)
    {
        alternatives.push((class, ENode::AddImm(base, offset)));
    }
    let magnitude = displacement.wrapping_neg();
    if caps.admits_subtract(magnitude) {
        alternatives.push((class, ENode::SubImm(base, magnitude as u32)));
    }
}

// An extension preserves the low bits. Bypassing a narrower producer
// would expose bits that it discarded.
fn bypass_inner_extension(
    graph: &AeGraph,
    class: EClassId,
    source: EClassId,
    width: u8,
    extend: fn(EClassId, u8) -> ENode,
    alternatives: &mut Vec<(EClassId, ENode)>,
) {
    for &child in graph.class_nodes(source) {
        let producer = graph.node(child);
        if let ENode::Zext(original, preserved)
        | ENode::Sext(original, preserved)
        | ENode::AndMask(original, preserved) = producer
            && producer.valid_projection_width()
            && width <= preserved
        {
            alternatives.push((class, extend(original, width)));
        }
    }
}

impl SaturateScratch {
    fn collect_node_rewrites(
        &mut self,
        graph: &mut AeGraph,
        class: EClassId,
        node: ENode,
        caps: TargetRewriteCaps,
        scratch_base: usize,
    ) {
        let node_scratch = &mut self.rewrite.nodes;
        let equivs = &mut self.pending_equivs;
        let unions = &mut self.pending_unions;
        if let Some(fold) = algebraic_fold(graph, node, caps) {
            match fold {
                Fold::Value(input) => unions.push((class, input)),
                Fold::Node(replacement) => equivs.push((class, replacement)),
            }
            return;
        }
        match node {
            ENode::External(_) | ENode::Const(_) => {}
            ENode::Zext(..) | ENode::Sext(..) | ENode::AndMask(..)
                if !node.valid_projection_width() => {}
            // Wrapping shifts mask the count. An invalid immediate cannot justify a rewrite.
            ENode::ShlImm(_, 64..)
            | ENode::ShrUImm(_, 64..)
            | ENode::ShrSImm(_, 64..)
            | ENode::AddShiftedLeft { shift: 64.., .. }
            | ENode::ShiftedAlu { shift: 64.., .. } => {}

            ENode::Add(left, right) => {
                let left_const = graph.const_val(left);
                let right_const = graph.const_val(right);
                if let (Some(left_value), Some(right_value)) = (left_const, right_const) {
                    equivs.push((class, ENode::Const(left_value.wrapping_add(right_value))));
                    return;
                }
                // x + x == x << 1
                if left == right && caps.can_introduce_shift_or_mask {
                    equivs.push((class, ENode::ShlImm(left, 1)));
                }
                balance_associative_chain(
                    graph,
                    class,
                    left,
                    right,
                    |node| {
                        if let ENode::Add(inner_left, inner_right) = node {
                            Some((inner_left, inner_right))
                        } else {
                            None
                        }
                    },
                    ENode::Add,
                    equivs,
                );
                // Immediate forms for `x + Const(c)`
                for (var, const_opt) in [(left, right_const), (right, left_const)] {
                    if let Some(constant) = const_opt {
                        add_offset_alternatives(class, var, constant, caps, equivs);
                    }
                }
                // Fuse `base + (idx << k)` -> `AddShiftedLeft(base, idx, k)`
                // and `addend + (lhs * rhs)` -> `Madd(lhs, rhs, addend)`
                // and `lhs + shift(rhs, k)` -> `ShiftedAlu(Add, dir, lhs, rhs, k)`
                // and x86-64 `lea` displacement reassociation:
                //   `(x + c1) + c2 -> AddImm(x, c1 + c2)`
                //   `(a + disp) + (b << k) -> AddImm(AddShiftedLeft(a, b, k), disp)`
                //   `(a + c1) + (b + c2) -> AddImm(Add(a, b), c1 + c2)`.
                if caps.max_add_shifted_left == 0
                    && !caps.has_add_imm
                    && !caps.has_shifted_alu
                    && !caps.has_madd
                {
                    return;
                }
                let pairs = [(left, right), (right, left)];
                let active_pairs = if left == right {
                    &pairs[..1]
                } else {
                    &pairs[..]
                };
                for &(other, operand) in active_pairs {
                    if !caps.has_add_imm || caps.architecture != target::Architecture::X86_64 {
                        // Read-only fast path (e.g. AArch64): no `graph.add` mutation, zero copy.
                        for &child_node_id in graph.class_nodes(operand) {
                            // Targeted fusion patterns for Add operands; other nodes do not fuse here.
                            match graph.node(child_node_id) {
                                ENode::ShlImm(index_class, shift)
                                    if shift >= 1 && shift <= caps.max_add_shifted_left =>
                                {
                                    equivs.push((
                                        class,
                                        ENode::AddShiftedLeft {
                                            base: other,
                                            index: index_class,
                                            shift,
                                        },
                                    ));
                                }
                                ENode::ShrUImm(rhs, shift)
                                    if caps.has_shifted_alu && (1..=63).contains(&shift) =>
                                {
                                    equivs.push((
                                        class,
                                        ENode::ShiftedAlu {
                                            op: ShiftedAluOp::Add,
                                            dir: ShiftDirection::RightUnsigned,
                                            lhs: other,
                                            rhs,
                                            shift,
                                        },
                                    ));
                                }
                                ENode::ShrSImm(rhs, shift)
                                    if caps.has_shifted_alu && (1..=63).contains(&shift) =>
                                {
                                    equivs.push((
                                        class,
                                        ENode::ShiftedAlu {
                                            op: ShiftedAluOp::Add,
                                            dir: ShiftDirection::RightSigned,
                                            lhs: other,
                                            rhs,
                                            shift,
                                        },
                                    ));
                                }
                                ENode::Mul(mul_left, mul_right) if caps.has_madd => {
                                    equivs.push((
                                        class,
                                        ENode::Madd {
                                            lhs: mul_left,
                                            rhs: mul_right,
                                            addend: other,
                                        },
                                    ));
                                }
                                ENode::External(_)
                                | ENode::Const(_)
                                | ENode::Add(..)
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
                                | ENode::Not(_)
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
                                | ENode::VecNarrowI16x8ToU8x8Sat(_)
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
                                | ENode::VecWidenU8x8ToI16x8(_)
                                | ENode::VecWidenLowI16x8ToI32x4(_)
                                | ENode::VecWidenHighI16x8ToI32x4(_)
                                | ENode::VecPackI32x4PairToI16x8Sat(..)
                                | ENode::VecSraI32x4(..)
                                | ENode::VecSatAddI16x8(..)
                                | ENode::VecSatSubI16x8(..) => {}
                            }
                        }
                        continue;
                    }
                    node_scratch.truncate(scratch_base);
                    node_scratch.extend_from_slice(graph.class_nodes(operand));
                    let operand_end = node_scratch.len();
                    for op_idx in scratch_base..operand_end {
                        let child_node_id = node_scratch[op_idx];
                        // Targeted fusion patterns for Add operands; other nodes do not fuse here.
                        match graph.node(child_node_id) {
                            ENode::ShlImm(index_class, shift)
                                if shift >= 1 && shift <= caps.max_add_shifted_left =>
                            {
                                equivs.push((
                                    class,
                                    ENode::AddShiftedLeft {
                                        base: other,
                                        index: index_class,
                                        shift,
                                    },
                                ));
                                node_scratch.truncate(operand_end);
                                node_scratch.extend_from_slice(graph.class_nodes(other));
                                for &other_node_id in &node_scratch[operand_end..] {
                                    if let ENode::AddImm(base_inner, disp) =
                                        graph.node(other_node_id)
                                    {
                                        let scaled = graph.add(ENode::AddShiftedLeft {
                                            base: base_inner,
                                            index: index_class,
                                            shift,
                                        });
                                        equivs.push((class, ENode::AddImm(scaled, disp)));
                                    }
                                }
                            }
                            ENode::AddImm(inner, inner_offset) => {
                                if let Some(other_const) = graph.const_val(other)
                                    && let Ok(other_i32) = i32::try_from(other_const as i64)
                                    && let Some(sum) = inner_offset.checked_add(other_i32)
                                {
                                    equivs.push((class, ENode::AddImm(inner, sum)));
                                }
                                if other > operand {
                                    node_scratch.truncate(operand_end);
                                    node_scratch.extend_from_slice(graph.class_nodes(other));
                                    for &other_node_id in &node_scratch[operand_end..] {
                                        if let ENode::AddImm(other_inner, other_offset) =
                                            graph.node(other_node_id)
                                            && let Some(sum) =
                                                inner_offset.checked_add(other_offset)
                                        {
                                            let inner_sum =
                                                graph.add(ENode::Add(inner, other_inner));
                                            equivs.push((class, ENode::AddImm(inner_sum, sum)));
                                        }
                                    }
                                }
                            }
                            ENode::ShrUImm(rhs, shift)
                                if caps.has_shifted_alu && (1..=63).contains(&shift) =>
                            {
                                equivs.push((
                                    class,
                                    ENode::ShiftedAlu {
                                        op: ShiftedAluOp::Add,
                                        dir: ShiftDirection::RightUnsigned,
                                        lhs: other,
                                        rhs,
                                        shift,
                                    },
                                ));
                            }
                            ENode::ShrSImm(rhs, shift)
                                if caps.has_shifted_alu && (1..=63).contains(&shift) =>
                            {
                                equivs.push((
                                    class,
                                    ENode::ShiftedAlu {
                                        op: ShiftedAluOp::Add,
                                        dir: ShiftDirection::RightSigned,
                                        lhs: other,
                                        rhs,
                                        shift,
                                    },
                                ));
                            }
                            ENode::Mul(mul_left, mul_right) if caps.has_madd => {
                                equivs.push((
                                    class,
                                    ENode::Madd {
                                        lhs: mul_left,
                                        rhs: mul_right,
                                        addend: other,
                                    },
                                ));
                            }
                            ENode::Sub(minuend, subtrahend) if subtrahend == other => {
                                unions.push((class, minuend));
                            }
                            ENode::External(_)
                            | ENode::Const(_)
                            | ENode::Add(..)
                            | ENode::Sub(..)
                            | ENode::Mul(..)
                            | ENode::MulImm(..)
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
                            | ENode::Not(_)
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
                            | ENode::VecNarrowI16x8ToU8x8Sat(_)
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
                            | ENode::VecWidenU8x8ToI16x8(_)
                            | ENode::VecWidenLowI16x8ToI32x4(_)
                            | ENode::VecWidenHighI16x8ToI32x4(_)
                            | ENode::VecPackI32x4PairToI16x8Sat(..)
                            | ENode::VecSraI32x4(..)
                            | ENode::VecSatAddI16x8(..)
                            | ENode::VecSatSubI16x8(..) => {}
                        }
                    }
                }
            }

            ENode::Sub(left, right) => {
                if left == right {
                    equivs.push((class, ENode::Const(0)));
                    return;
                }
                if let (Some(left_const), Some(right_const)) =
                    (graph.const_val(left), graph.const_val(right))
                {
                    equivs.push((class, ENode::Const(left_const.wrapping_sub(right_const))));
                    return;
                }
                for &left_node_id in graph.class_nodes(left) {
                    if let ENode::Add(add_left, add_right) = graph.node(left_node_id) {
                        if add_left == right {
                            unions.push((class, add_right));
                            return;
                        }
                        if add_right == right {
                            unions.push((class, add_left));
                            return;
                        }
                    }
                }
                if let Some(constant) = graph.const_val(right) {
                    if caps.admits_subtract(constant) {
                        equivs.push((class, ENode::SubImm(left, constant as u32)));
                    }
                    if let Ok(neg_offset) = i32::try_from(constant.wrapping_neg() as i64)
                        && caps.admits_add(neg_offset)
                    {
                        equivs.push((class, ENode::AddImm(left, neg_offset)));
                        // `(x + c1) - c2 -> AddImm(x, c1 - c2)`
                        for &lhs_node_id in graph.class_nodes(left) {
                            if let ENode::AddImm(inner, inner_offset) = graph.node(lhs_node_id)
                                && let Some(diff) = inner_offset.checked_add(neg_offset)
                                && caps.admits_add(diff)
                            {
                                equivs.push((class, ENode::AddImm(inner, diff)));
                            }
                        }
                    }
                }
                // Constant-factor `a - (x * C)` -> `Madd(x, Const(-C), a)` on AArch64.
                if caps.has_madd {
                    node_scratch.truncate(scratch_base);
                    node_scratch.extend_from_slice(graph.class_nodes(right));
                    for &child_node_id in &node_scratch[scratch_base..] {
                        if let ENode::Mul(mul_left, mul_right) = graph.node(child_node_id) {
                            let pairs = [(mul_left, mul_right), (mul_right, mul_left)];
                            let active = if mul_left == mul_right {
                                &pairs[..1]
                            } else {
                                &pairs[..]
                            };
                            for &(var, const_class) in active {
                                if let Some(constant) = graph.const_val(const_class)
                                    && constant != 0
                                    && !constant.is_power_of_two()
                                {
                                    let neg_const =
                                        graph.add(ENode::Const(constant.wrapping_neg()));
                                    equivs.push((
                                        class,
                                        ENode::Madd {
                                            lhs: var,
                                            rhs: neg_const,
                                            addend: left,
                                        },
                                    ));
                                }
                            }
                        }
                    }
                }
                if caps.has_shifted_alu {
                    for &child_node_id in graph.class_nodes(right) {
                        // Only immediate shifts fuse into AArch64 ShiftedAluI64.
                        let shifted = match graph.node(child_node_id) {
                            ENode::ShlImm(rhs, shift) => Some((ShiftDirection::Left, rhs, shift)),
                            ENode::ShrUImm(rhs, shift) => {
                                Some((ShiftDirection::RightUnsigned, rhs, shift))
                            }
                            ENode::ShrSImm(rhs, shift) => {
                                Some((ShiftDirection::RightSigned, rhs, shift))
                            }
                            ENode::External(_)
                            | ENode::Const(_)
                            | ENode::Add(..)
                            | ENode::Sub(..)
                            | ENode::Mul(..)
                            | ENode::MulImm(..)
                            | ENode::AddImm(..)
                            | ENode::SubImm(..)
                            | ENode::AddShiftedLeft { .. }
                            | ENode::ShiftedAlu { .. }
                            | ENode::Madd { .. }
                            | ENode::And(..)
                            | ENode::Or(..)
                            | ENode::Xor(..)
                            | ENode::Not(_)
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
                            | ENode::VecNarrowI16x8ToU8x8Sat(_)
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
                            | ENode::VecWidenU8x8ToI16x8(_)
                            | ENode::VecWidenLowI16x8ToI32x4(_)
                            | ENode::VecWidenHighI16x8ToI32x4(_)
                            | ENode::VecPackI32x4PairToI16x8Sat(..)
                            | ENode::VecSraI32x4(..)
                            | ENode::VecSatAddI16x8(..)
                            | ENode::VecSatSubI16x8(..) => None,
                        };
                        if let Some((direction, rhs, shift)) = shifted
                            && (1..=63).contains(&shift)
                        {
                            equivs.push((
                                class,
                                ENode::ShiftedAlu {
                                    op: ShiftedAluOp::Subtract,
                                    dir: direction,
                                    lhs: left,
                                    rhs,
                                    shift,
                                },
                            ));
                        }
                    }
                }
            }

            ENode::Mul(left, right) => {
                let left_const = graph.const_val(left);
                let right_const = graph.const_val(right);
                if let (Some(left_value), Some(right_value)) = (left_const, right_const) {
                    equivs.push((class, ENode::Const(left_value.wrapping_mul(right_value))));
                    return;
                }
                balance_associative_chain(
                    graph,
                    class,
                    left,
                    right,
                    |node| {
                        if let ENode::Mul(inner_left, inner_right) = node {
                            Some((inner_left, inner_right))
                        } else {
                            None
                        }
                    },
                    ENode::Mul,
                    equivs,
                );
                let pairs = [(left, right_const), (right, left_const)];
                let active = if left == right {
                    &pairs[..1]
                } else {
                    &pairs[..]
                };
                for &(var, const_opt) in active {
                    let Some(constant) = const_opt else {
                        continue;
                    };
                    if constant == 1 {
                        unions.push((class, var));
                    } else if constant.is_power_of_two() {
                        let shift = constant.trailing_zeros() as u8;
                        if (1..=63).contains(&shift) && caps.can_introduce_shift_or_mask {
                            equivs.push((class, ENode::ShlImm(var, shift)));
                        }
                    } else {
                        // IMUL sign-extends both immediate widths. Test the entire
                        // 64-bit bit pattern before admitting this alternative.
                        // Never emit 3-cycle IMUL for 0, 1, or power-of-2 factors.
                        if caps.has_mul_imm
                            && let Ok(factor) = i32::try_from(constant as i64)
                        {
                            equivs.push((class, ENode::MulImm(var, factor)));
                        }
                        // x - (x << shift) = x * (1 - 2^shift) modulo 2^64.
                        // Both ADD and SUB work at shift 63. Keep both choices.
                        let scale = 1u64.wrapping_sub(constant);
                        if caps.has_shifted_alu && scale.is_power_of_two() {
                            equivs.push((
                                class,
                                ENode::ShiftedAlu {
                                    op: ShiftedAluOp::Subtract,
                                    dir: ShiftDirection::Left,
                                    lhs: var,
                                    rhs: var,
                                    shift: scale.trailing_zeros() as u8,
                                },
                            ));
                        }
                        // Check `constant == (2^k + 1)` -> `AddShiftedLeft(var, var, k)` (3, 5, 9, ...)
                        // and `constant == (2^k + 1) * 2^s` -> `ShlImm(AddShiftedLeft(var, var, k), s)`.
                        let trailing_shift = constant.trailing_zeros() as u8;
                        let odd = constant >> trailing_shift;
                        if let Some(delta) = odd.checked_sub(1)
                            && delta.is_power_of_two()
                        {
                            let inner_shift = delta.trailing_zeros() as u8;
                            if inner_shift >= 1 && inner_shift <= caps.max_add_shifted_left {
                                if trailing_shift == 0 {
                                    equivs.push((
                                        class,
                                        ENode::AddShiftedLeft {
                                            base: var,
                                            index: var,
                                            shift: inner_shift,
                                        },
                                    ));
                                } else if trailing_shift <= 63 && caps.can_introduce_shift_or_mask {
                                    let scaled = graph.add(ENode::AddShiftedLeft {
                                        base: var,
                                        index: var,
                                        shift: inner_shift,
                                    });
                                    equivs.push((class, ENode::ShlImm(scaled, trailing_shift)));
                                }
                            }
                        }
                    }
                }
            }

            // Strength-reduce wrapping immediate multiplies by 0, 1, powers of
            // two, and `(2^k + 1) * 2^s` factors so pre-existing MulImm nodes
            // expose fast 1-2 cycle LEA/shift schedules alongside 3-cycle IMUL.
            ENode::MulImm(source, immediate) => {
                if immediate == 0 {
                    equivs.push((class, ENode::Const(0)));
                } else if immediate == 1 {
                    unions.push((class, source));
                } else if immediate > 1 {
                    let factor = immediate as u32 as u64;
                    if factor.is_power_of_two() {
                        let shift = factor.trailing_zeros() as u8;
                        if caps.can_introduce_shift_or_mask {
                            equivs.push((class, ENode::ShlImm(source, shift)));
                        }
                    } else {
                        let trailing_shift = factor.trailing_zeros() as u8;
                        let odd = factor >> trailing_shift;
                        if let Some(delta) = odd.checked_sub(1)
                            && delta.is_power_of_two()
                        {
                            let inner_shift = delta.trailing_zeros() as u8;
                            if inner_shift >= 1 && inner_shift <= caps.max_add_shifted_left {
                                if trailing_shift == 0 {
                                    equivs.push((
                                        class,
                                        ENode::AddShiftedLeft {
                                            base: source,
                                            index: source,
                                            shift: inner_shift,
                                        },
                                    ));
                                } else if trailing_shift <= 63 && caps.can_introduce_shift_or_mask {
                                    let scaled = graph.add(ENode::AddShiftedLeft {
                                        base: source,
                                        index: source,
                                        shift: inner_shift,
                                    });
                                    equivs.push((class, ENode::ShlImm(scaled, trailing_shift)));
                                }
                            }
                        }
                    }
                }
            }
            ENode::AddImm(operand, offset) => {
                if offset == 0 {
                    unions.push((class, operand));
                } else if let Some(operand_const) = graph.const_val(operand) {
                    equivs.push((
                        class,
                        ENode::Const(operand_const.wrapping_add(offset as i64 as u64)),
                    ));
                } else if caps.has_add_imm {
                    for &child_node_id in graph.class_nodes(operand) {
                        // Fold nested immediate add/sub chains; other operands stay unchanged.
                        match graph.node(child_node_id) {
                            ENode::AddImm(inner, inner_offset) => {
                                if let Some(sum) = inner_offset.checked_add(offset)
                                    && caps.admits_add(sum)
                                {
                                    equivs.push((class, ENode::AddImm(inner, sum)));
                                }
                            }
                            ENode::SubImm(inner, inner_immediate) => {
                                if let Ok(diff) =
                                    i32::try_from(i64::from(offset) - i64::from(inner_immediate))
                                    && caps.admits_add(diff)
                                {
                                    equivs.push((class, ENode::AddImm(inner, diff)));
                                }
                            }
                            ENode::External(_)
                            | ENode::Const(_)
                            | ENode::Add(..)
                            | ENode::Sub(..)
                            | ENode::Mul(..)
                            | ENode::MulImm(..)
                            | ENode::AddShiftedLeft { .. }
                            | ENode::ShiftedAlu { .. }
                            | ENode::Madd { .. }
                            | ENode::ShlImm(..)
                            | ENode::ShrUImm(..)
                            | ENode::ShrSImm(..)
                            | ENode::And(..)
                            | ENode::Or(..)
                            | ENode::Xor(..)
                            | ENode::Not(_)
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
                            | ENode::VecNarrowI16x8ToU8x8Sat(_)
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
                            | ENode::VecWidenU8x8ToI16x8(_)
                            | ENode::VecWidenLowI16x8ToI32x4(_)
                            | ENode::VecWidenHighI16x8ToI32x4(_)
                            | ENode::VecPackI32x4PairToI16x8Sat(..)
                            | ENode::VecSraI32x4(..)
                            | ENode::VecSatAddI16x8(..)
                            | ENode::VecSatSubI16x8(..) => {}
                        }
                    }
                }
            }

            ENode::SubImm(operand, imm) => {
                if imm == 0 {
                    unions.push((class, operand));
                } else if let Some(operand_const) = graph.const_val(operand) {
                    equivs.push((
                        class,
                        ENode::Const(operand_const.wrapping_sub(u64::from(imm))),
                    ));
                } else {
                    for &child_node_id in graph.class_nodes(operand) {
                        // Fold nested immediate sub/add chains; other operands stay unchanged.
                        match graph.node(child_node_id) {
                            ENode::SubImm(inner, inner_immediate) => {
                                let total = u64::from(inner_immediate) + u64::from(imm);
                                if caps.admits_subtract(total) {
                                    equivs.push((class, ENode::SubImm(inner, total as u32)));
                                } else if let Ok(neg) = i32::try_from(-(total as i64))
                                    && caps.admits_add(neg)
                                {
                                    equivs.push((class, ENode::AddImm(inner, neg)));
                                }
                            }
                            ENode::AddImm(inner, inner_offset) if caps.has_add_imm => {
                                if let Ok(diff) =
                                    i32::try_from(i64::from(inner_offset) - i64::from(imm))
                                    && caps.admits_add(diff)
                                {
                                    equivs.push((class, ENode::AddImm(inner, diff)));
                                }
                            }
                            ENode::External(_)
                            | ENode::Const(_)
                            | ENode::Add(..)
                            | ENode::Sub(..)
                            | ENode::Mul(..)
                            | ENode::MulImm(..)
                            | ENode::AddImm(..)
                            | ENode::AddShiftedLeft { .. }
                            | ENode::ShiftedAlu { .. }
                            | ENode::Madd { .. }
                            | ENode::ShlImm(..)
                            | ENode::ShrUImm(..)
                            | ENode::ShrSImm(..)
                            | ENode::And(..)
                            | ENode::Or(..)
                            | ENode::Xor(..)
                            | ENode::Not(_)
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
                            | ENode::VecNarrowI16x8ToU8x8Sat(_)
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
                            | ENode::VecWidenU8x8ToI16x8(_)
                            | ENode::VecWidenLowI16x8ToI32x4(_)
                            | ENode::VecWidenHighI16x8ToI32x4(_)
                            | ENode::VecPackI32x4PairToI16x8Sat(..)
                            | ENode::VecSraI32x4(..)
                            | ENode::VecSatAddI16x8(..)
                            | ENode::VecSatSubI16x8(..) => {}
                        }
                    }
                }
            }

            ENode::AddShiftedLeft { base, index, shift } => {
                if let (Some(base_const), Some(index_const)) =
                    (graph.const_val(base), graph.const_val(index))
                {
                    equivs.push((
                        class,
                        ENode::Const(
                            base_const.wrapping_add(index_const.wrapping_shl(u32::from(shift))),
                        ),
                    ));
                } else if let Some(value) = graph.const_val(index) {
                    let displacement = value.wrapping_shl(u32::from(shift));
                    if displacement == 0 {
                        unions.push((class, base));
                    } else {
                        add_offset_alternatives(class, base, displacement, caps, equivs);
                    }
                } else if graph.const_val(base) == Some(0) && caps.can_introduce_shift_or_mask {
                    equivs.push((class, ENode::ShlImm(index, shift)));
                } else {
                    for &child in graph.class_nodes(index) {
                        if let ENode::ShlImm(original, inner) = graph.node(child)
                            && let Some(combined) = inner.checked_add(shift)
                            && (1..=caps.max_add_shifted_left).contains(&combined)
                        {
                            equivs.push((
                                class,
                                ENode::AddShiftedLeft {
                                    base,
                                    index: original,
                                    shift: combined,
                                },
                            ));
                        }
                    }
                }
            }

            ENode::ShiftedAlu {
                op: operation,
                dir: direction,
                lhs,
                rhs,
                shift,
            } => {
                if let (Some(lhs_const), Some(rhs_const)) =
                    (graph.const_val(lhs), graph.const_val(rhs))
                {
                    let shifted = match direction {
                        ShiftDirection::Left => rhs_const.wrapping_shl(u32::from(shift)),
                        ShiftDirection::RightUnsigned => rhs_const.wrapping_shr(u32::from(shift)),
                        ShiftDirection::RightSigned => {
                            ((rhs_const as i64).wrapping_shr(u32::from(shift))) as u64
                        }
                    };
                    let folded = match operation {
                        ShiftedAluOp::Add => lhs_const.wrapping_add(shifted),
                        ShiftedAluOp::Subtract => lhs_const.wrapping_sub(shifted),
                        ShiftedAluOp::BitwiseAnd => lhs_const & shifted,
                        ShiftedAluOp::BitwiseOr => lhs_const | shifted,
                        ShiftedAluOp::BitwiseXor => lhs_const ^ shifted,
                    };
                    equivs.push((class, ENode::Const(folded)));
                } else if graph.const_val(rhs) == Some(0) {
                    match operation {
                        ShiftedAluOp::Add
                        | ShiftedAluOp::Subtract
                        | ShiftedAluOp::BitwiseOr
                        | ShiftedAluOp::BitwiseXor => unions.push((class, lhs)),
                        ShiftedAluOp::BitwiseAnd => equivs.push((class, ENode::Const(0))),
                    }
                } else if graph.const_val(lhs) == Some(0) && caps.can_introduce_shift_or_mask {
                    match operation {
                        ShiftedAluOp::Add | ShiftedAluOp::BitwiseOr | ShiftedAluOp::BitwiseXor => {
                            let shifted_node = match direction {
                                ShiftDirection::Left => ENode::ShlImm(rhs, shift),
                                ShiftDirection::RightUnsigned => ENode::ShrUImm(rhs, shift),
                                ShiftDirection::RightSigned => ENode::ShrSImm(rhs, shift),
                            };
                            equivs.push((class, shifted_node));
                        }
                        ShiftedAluOp::BitwiseAnd => equivs.push((class, ENode::Const(0))),
                        ShiftedAluOp::Subtract => {}
                    }
                }
            }

            ENode::Madd { lhs, rhs, addend } => {
                if let (Some(lhs_const), Some(rhs_const), Some(addend_const)) = (
                    graph.const_val(lhs),
                    graph.const_val(rhs),
                    graph.const_val(addend),
                ) {
                    equivs.push((
                        class,
                        ENode::Const(addend_const.wrapping_add(lhs_const.wrapping_mul(rhs_const))),
                    ));
                    return;
                }
                // Strength-reduce `addend + var * 2^k` -> `AddShiftedLeft(addend, var, k)`!
                let pairs = [(lhs, rhs), (rhs, lhs)];
                let active = if lhs == rhs { &pairs[..1] } else { &pairs[..] };
                for &(var, const_class) in active {
                    if let Some(constant) = graph.const_val(const_class) {
                        if constant == 0 {
                            unions.push((class, addend));
                        } else if constant == 1 {
                            equivs.push((class, ENode::Add(addend, var)));
                        } else if constant.is_power_of_two() {
                            let shift = constant.trailing_zeros() as u8;
                            if shift >= 1 && shift <= caps.max_add_shifted_left {
                                equivs.push((
                                    class,
                                    ENode::AddShiftedLeft {
                                        base: addend,
                                        index: var,
                                        shift,
                                    },
                                ));
                            }
                        }
                    }
                }
            }

            ENode::ShlImm(operand, shift_count) => {
                if let Some(operand_const) = graph.const_val(operand) {
                    equivs.push((
                        class,
                        ENode::Const(operand_const.wrapping_shl(u32::from(shift_count))),
                    ));
                    return;
                }
                // x86 shifts are destructive; a doubled address (`lea [a + a]`) can
                // avoid the input copy for shift 1 without paying 3-cycle IMUL latency.
                if caps.architecture == target::Architecture::X86_64
                    && shift_count == 1
                    && caps.max_add_shifted_left != 0
                {
                    equivs.push((class, ENode::Add(operand, operand)));
                }
                for &child_node_id in graph.class_nodes(operand) {
                    if let ENode::ShlImm(inner, inner_count @ 0..=63) = graph.node(child_node_id) {
                        let sum = u16::from(inner_count) + u16::from(shift_count);
                        if sum >= 64 {
                            equivs.push((class, ENode::Const(0)));
                        } else if caps.can_introduce_shift_or_mask {
                            equivs.push((class, ENode::ShlImm(inner, sum as u8)));
                        }
                    }
                }
            }

            ENode::ShrUImm(operand, shift_count) => {
                if let Some(operand_const) = graph.const_val(operand) {
                    equivs.push((
                        class,
                        ENode::Const(operand_const.wrapping_shr(u32::from(shift_count))),
                    ));
                    return;
                }
                for &child_node_id in graph.class_nodes(operand) {
                    if let ENode::ShlImm(source, left @ (32 | 48 | 56)) = graph.node(child_node_id)
                        && left == shift_count
                    {
                        equivs.push((class, ENode::Zext(source, 64 - left)));
                    }
                    if let ENode::ShrUImm(inner, inner_count @ 0..=63) = graph.node(child_node_id) {
                        let sum = u16::from(inner_count) + u16::from(shift_count);
                        if sum >= 64 {
                            equivs.push((class, ENode::Const(0)));
                        } else if caps.can_introduce_shift_or_mask {
                            equivs.push((class, ENode::ShrUImm(inner, sum as u8)));
                        }
                    }
                }
            }

            ENode::ShrSImm(operand, shift_count) => {
                if let Some(operand_const) = graph.const_val(operand) {
                    equivs.push((
                        class,
                        ENode::Const(
                            ((operand_const as i64).wrapping_shr(u32::from(shift_count))) as u64,
                        ),
                    ));
                    return;
                }
                // ProvedValueRanges rule: if `0 <= operand <= i64::MAX`, sign bit is 0 so
                // arithmetic right shift equals logical right shift!
                if let Some(range) = graph.value_range(operand)
                    && range.min >= 0
                    && range.max <= i128::from(i64::MAX)
                    && caps.can_introduce_shift_or_mask
                {
                    equivs.push((class, ENode::ShrUImm(operand, shift_count)));
                }
                for &child_node_id in graph.class_nodes(operand) {
                    if let ENode::ShlImm(source, left @ (32 | 48 | 56)) = graph.node(child_node_id)
                        && left == shift_count
                    {
                        equivs.push((class, ENode::Sext(source, 64 - left)));
                    }
                    if let ENode::ShrSImm(inner, inner_count @ 0..=63) = graph.node(child_node_id)
                        && caps.can_introduce_shift_or_mask
                    {
                        let sum = (u16::from(inner_count) + u16::from(shift_count)).min(63) as u8;
                        equivs.push((class, ENode::ShrSImm(inner, sum)));
                    }
                }
            }

            ENode::And(left, right) => {
                if left != right {
                    balance_associative_chain(
                        graph,
                        class,
                        left,
                        right,
                        |node| {
                            if let ENode::And(inner_left, inner_right) = node {
                                Some((inner_left, inner_right))
                            } else {
                                None
                            }
                        },
                        ENode::And,
                        equivs,
                    );
                }
                if let (Some(left_const), Some(right_const)) =
                    (graph.const_val(left), graph.const_val(right))
                {
                    equivs.push((class, ENode::Const(left_const & right_const)));
                    return;
                }
                for (var, const_class) in [(left, right), (right, left)] {
                    if let Some(constant) = graph.const_val(const_class) {
                        if constant == u64::MAX {
                            unions.push((class, var));
                        } else {
                            if let Some(next) = constant.checked_add(1)
                                && next.is_power_of_two()
                            {
                                let width = next.trailing_zeros() as u8;
                                // Zero-extension preserves flags even where an AND
                                // would clobber them. The x86-64 mask immediate also
                                // sign-extends, so it cannot express a low 32-bit mask.
                                if super::egraph::valid_extension_width(width) {
                                    equivs.push((class, ENode::Zext(var, width)));
                                }
                                if (1..=63).contains(&width) && caps.can_introduce_shift_or_mask {
                                    equivs.push((class, ENode::AndMask(var, width)));
                                }
                            }
                            // Redundant double mask: `(x & C1) & C2 -> x & (C1 & C2)`.
                            node_scratch.truncate(scratch_base);
                            node_scratch.extend_from_slice(graph.class_nodes(var));
                            for &child_node_id in &node_scratch[scratch_base..] {
                                let child = graph.node(child_node_id);
                                let inner_masked =
                                    if let ENode::And(inner_left, inner_right) = child {
                                        if let Some(inner_const) = graph.const_val(inner_right) {
                                            Some((inner_left, inner_const))
                                        } else {
                                            graph
                                                .const_val(inner_left)
                                                .map(|inner_const| (inner_right, inner_const))
                                        }
                                    } else if let ENode::AndMask(inner_operand, width)
                                    | ENode::Zext(inner_operand, width) = child
                                        && child.valid_projection_width()
                                    {
                                        Some((inner_operand, u64::MAX >> (64 - width)))
                                    } else {
                                        None
                                    };
                                if let Some((inner_value, inner_mask)) = inner_masked {
                                    let combined = inner_mask & constant;
                                    if combined == 0 {
                                        equivs.push((class, ENode::Const(0)));
                                    } else if combined == inner_mask {
                                        unions.push((class, var));
                                    } else {
                                        let combined_const = graph.add(ENode::Const(combined));
                                        equivs
                                            .push((class, ENode::And(inner_value, combined_const)));
                                    }
                                }
                            }
                        }
                    }
                }
                if caps.has_shifted_alu {
                    add_shifted_bitwise_rewrites(
                        graph,
                        class,
                        ShiftedAluOp::BitwiseAnd,
                        left,
                        right,
                        equivs,
                    );
                }
            }

            ENode::Or(left, right) => {
                if left != right {
                    balance_associative_chain(
                        graph,
                        class,
                        left,
                        right,
                        |node| {
                            if let ENode::Or(inner_left, inner_right) = node {
                                Some((inner_left, inner_right))
                            } else {
                                None
                            }
                        },
                        ENode::Or,
                        equivs,
                    );
                }
                if let (Some(left_const), Some(right_const)) =
                    (graph.const_val(left), graph.const_val(right))
                {
                    equivs.push((class, ENode::Const(left_const | right_const)));
                    return;
                }
                if graph.const_val(left) == Some(u64::MAX)
                    || graph.const_val(right) == Some(u64::MAX)
                {
                    equivs.push((class, ENode::Const(u64::MAX)));
                }
                // Associative constant fold: `(x | C1) | C2 -> x | (C1 | C2)`.
                for (var, const_class) in [(left, right), (right, left)] {
                    if let Some(outer_mask) = graph.const_val(const_class)
                        && outer_mask != 0
                        && outer_mask != u64::MAX
                    {
                        node_scratch.truncate(scratch_base);
                        node_scratch.extend_from_slice(graph.class_nodes(var));
                        for &child_node_id in &node_scratch[scratch_base..] {
                            if let ENode::Or(inner_left, inner_right) = graph.node(child_node_id) {
                                let inner_or =
                                    if let Some(inner_mask) = graph.const_val(inner_right) {
                                        Some((inner_left, inner_mask))
                                    } else {
                                        graph
                                            .const_val(inner_left)
                                            .map(|inner_mask| (inner_right, inner_mask))
                                    };
                                if let Some((inner_value, inner_mask)) = inner_or {
                                    let combined = inner_mask | outer_mask;
                                    if combined == u64::MAX {
                                        equivs.push((class, ENode::Const(u64::MAX)));
                                    } else if combined == inner_mask {
                                        unions.push((class, var));
                                    } else {
                                        let combined_const = graph.add(ENode::Const(combined));
                                        equivs
                                            .push((class, ENode::Or(inner_value, combined_const)));
                                    }
                                }
                            }
                        }
                    }
                }
                if caps.has_shifted_alu {
                    add_shifted_bitwise_rewrites(
                        graph,
                        class,
                        ShiftedAluOp::BitwiseOr,
                        left,
                        right,
                        equivs,
                    );
                }
            }

            ENode::Xor(left, right) => {
                if left != right {
                    balance_associative_chain(
                        graph,
                        class,
                        left,
                        right,
                        |node| {
                            if let ENode::Xor(inner_left, inner_right) = node {
                                Some((inner_left, inner_right))
                            } else {
                                None
                            }
                        },
                        ENode::Xor,
                        equivs,
                    );
                }
                if let (Some(left_const), Some(right_const)) =
                    (graph.const_val(left), graph.const_val(right))
                {
                    equivs.push((class, ENode::Const(left_const ^ right_const)));
                    return;
                }
                for (source, mask) in [(left, right), (right, left)] {
                    match graph.const_val(mask) {
                        Some(u64::MAX) => equivs.push((class, ENode::Not(source))),
                        Some(outer_mask) => {
                            // Associative constant fold: `(x ^ C1) ^ C2 -> x ^ (C1 ^ C2)`.
                            node_scratch.truncate(scratch_base);
                            node_scratch.extend_from_slice(graph.class_nodes(source));
                            for &child_node_id in &node_scratch[scratch_base..] {
                                if let ENode::Xor(inner_left, inner_right) =
                                    graph.node(child_node_id)
                                {
                                    let inner_xor =
                                        if let Some(inner_mask) = graph.const_val(inner_right) {
                                            Some((inner_left, inner_mask))
                                        } else {
                                            graph
                                                .const_val(inner_left)
                                                .map(|inner_mask| (inner_right, inner_mask))
                                        };
                                    if let Some((inner_value, inner_mask)) = inner_xor {
                                        let combined = inner_mask ^ outer_mask;
                                        if combined == 0 {
                                            unions.push((class, inner_value));
                                        } else {
                                            let combined_const = graph.add(ENode::Const(combined));
                                            equivs.push((
                                                class,
                                                ENode::Xor(inner_value, combined_const),
                                            ));
                                        }
                                    }
                                }
                            }
                        }
                        None => {}
                    }
                }
                if caps.has_shifted_alu {
                    add_shifted_bitwise_rewrites(
                        graph,
                        class,
                        ShiftedAluOp::BitwiseXor,
                        left,
                        right,
                        equivs,
                    );
                }
            }

            ENode::Not(operand) => {
                if let Some(operand_const) = graph.const_val(operand) {
                    equivs.push((class, ENode::Const(!operand_const)));
                    return;
                }
                // Double negation: `~(~x) == x`
                for &child_node_id in graph.class_nodes(operand) {
                    if let ENode::Not(inner) = graph.node(child_node_id) {
                        unions.push((class, inner));
                    }
                }
            }

            ENode::ExtractBits(input, shift, width) => {
                if super::egraph::valid_extract(shift, width)
                    && let Some(value) = graph.const_val(input)
                {
                    equivs.push((
                        class,
                        ENode::Const((value >> shift) & (u64::MAX >> (64 - width))),
                    ));
                }
            }
            ENode::AndMask(operand, bits) | ENode::Zext(operand, bits) => {
                if let Some(operand_const) = graph.const_val(operand) {
                    let mask = u64::MAX >> (64 - bits);
                    equivs.push((class, ENode::Const(operand_const & mask)));
                    return;
                }
                // Only bits within the original word survive the projection.
                // For a signed shift the mask must discard all sign fill.
                // Keep the shift available to any other live users.
                if caps.architecture == target::Architecture::Aarch64
                    && caps.can_introduce_shift_or_mask
                {
                    for &child in graph.class_nodes(operand) {
                        if let ENode::ShrUImm(input, shift) | ENode::ShrSImm(input, shift) =
                            graph.node(child)
                            && super::egraph::valid_extract(shift, bits)
                        {
                            equivs.push((class, ENode::ExtractBits(input, shift, bits)));
                        }
                    }
                }
                // An incoming immediate mask can also be a zero-extension.
                if matches!(node, ENode::AndMask(..)) && super::egraph::valid_extension_width(bits)
                {
                    equivs.push((class, ENode::Zext(operand, bits)));
                }
                bypass_inner_extension(
                    graph,
                    class,
                    operand,
                    bits,
                    if matches!(node, ENode::Zext(..)) {
                        ENode::Zext
                    } else {
                        ENode::AndMask
                    },
                    equivs,
                );
                // If the value already fits, either operation is redundant.
                if let Some(range) = graph.value_range(operand)
                    && let Some(ubits) = range.unsigned_bit_width()
                    && ubits <= bits
                {
                    unions.push((class, operand));
                }
            }

            ENode::Sext(operand, bits) => {
                if let Some(operand_const) = graph.const_val(operand) {
                    let shift = 64 - u32::from(bits);
                    let extended_value = (((operand_const << shift) as i64) >> shift) as u64;
                    equivs.push((class, ENode::Const(extended_value)));
                    return;
                }
                bypass_inner_extension(graph, class, operand, bits, ENode::Sext, equivs);
                // ProvedValueRanges rule: if `signed_bit_width(operand) <= bits`, sign-extension is a no-op!
                if let Some(range) = graph.value_range(operand)
                    && let Some(sbits) = range.signed_bit_width()
                    && sbits <= bits
                {
                    unions.push((class, operand));
                }
            }

            ENode::Select {
                transform: Some(_), ..
            } => {}
            ENode::Select {
                transform: None,
                cond,
                true_val,
                false_val,
            } => {
                // `select(c, x, x) -> x` (including after algebraic simplification).
                if true_val == false_val {
                    unions.push((class, true_val));
                    return;
                }
                // Constant-condition select: `select(1, a, b) -> a`, `select(0, a, b) -> b`.
                if let Some(flags) = caps.known_flags {
                    if flags.eval(cond) {
                        unions.push((class, true_val));
                    } else {
                        unions.push((class, false_val));
                    }
                    return;
                }
                // Boolean select: `select(cond, 1, 0) -> MaterializeBool(cond)` and
                // `select(cond, 0, 1) -> MaterializeBool(cond.invert())` (`setcc`/`cset`).
                if caps.has_materialize_boolean {
                    match (graph.const_val(true_val), graph.const_val(false_val)) {
                        (Some(1), Some(0))
                            if super::emit_rows::materialize_boolean_kind(cond).is_some() =>
                        {
                            equivs.push((class, ENode::MaterializeBool(cond)));
                        }
                        (Some(0), Some(1)) => {
                            let inverted = cond.invert();
                            if super::emit_rows::materialize_boolean_kind(inverted).is_some() {
                                equivs.push((class, ENode::MaterializeBool(inverted)));
                            }
                        }
                        (Some(_) | None, Some(_) | None) => {}
                    }
                }
                if caps.has_select_transform {
                    use selected_instructions::SelectArmTransform;
                    for (cond, plain, arm) in [
                        (cond, true_val, false_val),
                        (cond.invert(), false_val, true_val),
                    ] {
                        for &id in graph.class_nodes(arm) {
                            // Only these scalar producers fit the transformed arm.
                            let (transform, input) = match graph.node(id) {
                                ENode::AddImm(operand, 1) => {
                                    (SelectArmTransform::Increment, operand)
                                }
                                ENode::Add(operand, one) if graph.const_val(one) == Some(1) => {
                                    (SelectArmTransform::Increment, operand)
                                }
                                ENode::Add(one, operand) if graph.const_val(one) == Some(1) => {
                                    (SelectArmTransform::Increment, operand)
                                }
                                ENode::Not(operand) => (SelectArmTransform::Invert, operand),
                                ENode::Sub(zero, operand) if graph.const_val(zero) == Some(0) => {
                                    (SelectArmTransform::Negate, operand)
                                }
                                ENode::External(_)
                                | ENode::Const(_)
                                | ENode::Add(..)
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
                                | ENode::VecNarrowI16x8ToU8x8Sat(_)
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
                                | ENode::VecWidenU8x8ToI16x8(_)
                                | ENode::VecWidenLowI16x8ToI32x4(_)
                                | ENode::VecWidenHighI16x8ToI32x4(_)
                                | ENode::VecPackI32x4PairToI16x8Sat(..)
                                | ENode::VecSraI32x4(..)
                                | ENode::VecSatAddI16x8(..)
                                | ENode::VecSatSubI16x8(..) => continue,
                            };
                            equivs.push((
                                class,
                                ENode::Select {
                                    transform: Some(transform),
                                    cond,
                                    true_val: plain,
                                    false_val: input,
                                },
                            ));
                        }
                    }
                }
            }

            ENode::MaterializeBool(cond) => {
                if let Some(flags) = caps.known_flags {
                    equivs.push((class, ENode::Const(u64::from(flags.eval(cond)))));
                }
            }

            // All value laws for these nodes were applied above.
            ENode::ExternalVec(_)
            | ENode::ExternalBank(..)
            | ENode::VecZero
            | ENode::PureOp(..)
            | ENode::VecMulI16x8(..)
            | ENode::VecMulI32x4(..)
            | ENode::VecXorU64x2(..)
            | ENode::VecXorU32x4(..)
            | ENode::VecAndU32x4(..)
            | ENode::VecAndI16x8(..)
            | ENode::VecOrU32x4(..) => {}

            ENode::VecAddI16x8(left, right) => {
                if caps.has_vec_mul_add_i16x8 {
                    let pairs = [(left, right), (right, left)];
                    let active = if left == right {
                        &pairs[..1]
                    } else {
                        &pairs[..]
                    };
                    for &(other, operand) in active {
                        for &child_node_id in graph.class_nodes(operand) {
                            if let ENode::VecMulI16x8(mul_left, mul_right) =
                                graph.node(child_node_id)
                            {
                                equivs.push((
                                    class,
                                    ENode::VecMulAddI16x8 {
                                        lhs: mul_left,
                                        rhs: mul_right,
                                        addend: other,
                                    },
                                ));
                            }
                        }
                    }
                }
            }

            ENode::VecSubI16x8(left, right) => {
                if caps.has_vec_mul_add_i16x8 {
                    for &child_node_id in graph.class_nodes(right) {
                        if let ENode::VecMulI16x8(mul_left, mul_right) = graph.node(child_node_id) {
                            equivs.push((
                                class,
                                ENode::VecMulSubI16x8 {
                                    lhs: mul_left,
                                    rhs: mul_right,
                                    minuend: left,
                                },
                            ));
                        }
                    }
                }
            }

            ENode::VecMulAddI16x8 { lhs, rhs, addend } => {
                if graph.is_vec_zero(lhs) || graph.is_vec_zero(rhs) {
                    unions.push((class, addend));
                }
            }

            ENode::VecMulSubI16x8 { lhs, rhs, minuend } => {
                if graph.is_vec_zero(lhs) || graph.is_vec_zero(rhs) {
                    unions.push((class, minuend));
                }
            }

            ENode::VecSraI16x8(operand, _) => {
                if graph.is_vec_zero(operand) && caps.has_vec_zero {
                    equivs.push((class, ENode::VecZero));
                }
            }

            ENode::VecNarrowI16x8ToU8x8Sat(operand) => {
                if graph.is_vec_zero(operand) && caps.has_vec_zero {
                    equivs.push((class, ENode::VecZero));
                    return;
                }
                if caps.has_vec_sra_narrow_u8x8 {
                    for &child_node_id in graph.class_nodes(operand) {
                        if let ENode::VecSraI16x8(source, count) = graph.node(child_node_id)
                            && (1..=8).contains(&count)
                        {
                            equivs.push((class, ENode::VecSraNarrowI16x8ToU8x8Sat(source, count)));
                        }
                    }
                }
            }

            ENode::VecSraNarrowI16x8ToU8x8Sat(operand, _) => {
                if graph.is_vec_zero(operand) && caps.has_vec_zero {
                    equivs.push((class, ENode::VecZero));
                }
            }

            ENode::VecAddU32x4(left, right) => {
                if caps.has_vec_mul_add_i32x4 {
                    let pairs = [(left, right), (right, left)];
                    let active = if left == right {
                        &pairs[..1]
                    } else {
                        &pairs[..]
                    };
                    for &(other, operand) in active {
                        for &child_node_id in graph.class_nodes(operand) {
                            if let ENode::VecMulI32x4(mul_left, mul_right) =
                                graph.node(child_node_id)
                            {
                                equivs.push((
                                    class,
                                    ENode::VecMulAddI32x4 {
                                        lhs: mul_left,
                                        rhs: mul_right,
                                        addend: other,
                                    },
                                ));
                            }
                        }
                    }
                }
            }

            ENode::VecSubI32x4(left, right) => {
                // `mls.4s` shares `mla.4s`'s register row; wrapping i32 lanes make
                // `minuend - lhs * rhs` bit-exact with the unfused pair.
                if caps.has_vec_mul_add_i32x4 {
                    for &child_node_id in graph.class_nodes(right) {
                        if let ENode::VecMulI32x4(mul_left, mul_right) = graph.node(child_node_id) {
                            equivs.push((
                                class,
                                ENode::VecMulSubI32x4 {
                                    lhs: mul_left,
                                    rhs: mul_right,
                                    minuend: left,
                                },
                            ));
                        }
                    }
                }
            }

            ENode::VecMulAddI32x4 { lhs, rhs, addend } => {
                if graph.is_vec_zero(lhs) || graph.is_vec_zero(rhs) {
                    unions.push((class, addend));
                }
            }

            ENode::VecMulSubI32x4 { lhs, rhs, minuend } => {
                if graph.is_vec_zero(lhs) || graph.is_vec_zero(rhs) {
                    unions.push((class, minuend));
                }
            }

            ENode::VecAddF32x4(..)
            | ENode::VecSubF32x4(..)
            | ENode::VecMulF32x4(..)
            | ENode::VecFmaF32x4 { .. }
            | ENode::VecAddF64x2(..)
            | ENode::VecSubF64x2(..)
            | ENode::VecMulF64x2(..)
            | ENode::VecFmaF64x2 { .. } => {
                // IEEE-754 floating-point ops preserve exact rounding and signed-zero/NaN
                // semantics: CSE/GVN (via hash-consing) and Sethi-Ullman vector
                // register-pressure scheduling apply without altering rounding.
            }

            ENode::VecWidenU8x8ToI16x8(operand)
            | ENode::VecWidenLowI16x8ToI32x4(operand)
            | ENode::VecWidenHighI16x8ToI32x4(operand)
            | ENode::VecSraI32x4(operand, _) => {
                if graph.is_vec_zero(operand) && caps.has_vec_zero {
                    equivs.push((class, ENode::VecZero));
                }
            }

            ENode::VecSatAddI16x8(left, right) => {
                // Range-proven non-overflowing saturating add -> exact `VecAddI16x8`.
                // Both operands must already lie in signed `i16`; otherwise an unsigned
                // value such as `40_000` (`-25_536i16`) plus `-10_000` sums to `30_000`
                // mathematically while hardware saturating add clamps to `-32_768`.
                if caps.has_vec_add_i16x8
                    && let (Some(left_range), Some(right_range)) = (
                        graph.value_range_for_lane(left, VectorLaneWidth::Lane16),
                        graph.value_range_for_lane(right, VectorLaneWidth::Lane16),
                    )
                    && fits_in_i16(left_range)
                    && fits_in_i16(right_range)
                    && let (Some(low), Some(high)) = (
                        left_range.min.checked_add(right_range.min),
                        left_range.max.checked_add(right_range.max),
                    )
                    && low >= i128::from(i16::MIN)
                    && high <= i128::from(i16::MAX)
                {
                    equivs.push((class, ENode::VecAddI16x8(left, right)));
                }
            }

            ENode::VecSatSubI16x8(left, right) => {
                // Range-proven non-overflowing saturating sub -> exact `VecSubI16x8`.
                // Both operands must already lie in signed `i16`.
                if caps.has_vec_sub_i16x8
                    && let (Some(left_range), Some(right_range)) = (
                        graph.value_range_for_lane(left, VectorLaneWidth::Lane16),
                        graph.value_range_for_lane(right, VectorLaneWidth::Lane16),
                    )
                    && fits_in_i16(left_range)
                    && fits_in_i16(right_range)
                    && let (Some(low), Some(high)) = (
                        left_range.min.checked_sub(right_range.max),
                        left_range.max.checked_sub(right_range.min),
                    )
                    && low >= i128::from(i16::MIN)
                    && high <= i128::from(i16::MAX)
                {
                    equivs.push((class, ENode::VecSubI16x8(left, right)));
                }
            }

            ENode::VecPackI32x4PairToI16x8Sat(low, high) => {
                if graph.is_vec_zero(low) && graph.is_vec_zero(high) && caps.has_vec_zero {
                    equivs.push((class, ENode::VecZero));
                    return;
                }
                // Identity round-trip: `Pack(WidenLow(x), WidenHigh(x)) == x`.
                if let Some(widened) = match_widen_pair(graph, low, high) {
                    unions.push((class, widened));
                    return;
                }
                // Range-proven SIMD width narrowing (`i32x4` pair -> `i16x8` 2x lane throughput):
                // Only fires when `ProvedValueRanges` / interval transfer proves BOTH halves
                // stay strictly inside `[-32768, 32767]` so 16-bit arithmetic cannot overflow
                // and produces bit-for-bit identical lanes to saturating 32-bit pack.
                if !class_fits_in_i16(graph, low) || !class_fits_in_i16(graph, high) {
                    return;
                }
                node_scratch.truncate(scratch_base);
                node_scratch.extend_from_slice(graph.class_nodes(low));
                let low_end = node_scratch.len();
                node_scratch.extend_from_slice(graph.class_nodes(high));
                for &low_node_id in &node_scratch[scratch_base..low_end] {
                    let low_node = graph.node(low_node_id);
                    for &high_node_id in &node_scratch[low_end..] {
                        let high_node = graph.node(high_node_id);
                        // Only matching i32x4 arithmetic pairs narrow to 2x-throughput i16x8.
                        match (low_node, high_node) {
                            (
                                ENode::VecAddU32x4(low_left, low_right),
                                ENode::VecAddU32x4(high_left, high_right),
                            ) if caps.has_vec_add_i16x8 => {
                                if let Some((narrow_left, narrow_right)) =
                                    resolve_commutative_narrow_pair(
                                        graph, low_left, low_right, high_left, high_right, caps,
                                    )
                                {
                                    equivs.push((
                                        class,
                                        ENode::VecAddI16x8(narrow_left, narrow_right),
                                    ));
                                }
                            }
                            (
                                ENode::VecSubI32x4(low_left, low_right),
                                ENode::VecSubI32x4(high_left, high_right),
                            ) if caps.has_vec_sub_i16x8 => {
                                if let (Some(narrow_left), Some(narrow_right)) = (
                                    resolve_narrow_i16x8_operand(graph, low_left, high_left, caps),
                                    resolve_narrow_i16x8_operand(
                                        graph, low_right, high_right, caps,
                                    ),
                                ) {
                                    equivs.push((
                                        class,
                                        ENode::VecSubI16x8(narrow_left, narrow_right),
                                    ));
                                }
                            }
                            (
                                ENode::VecMulI32x4(low_left, low_right),
                                ENode::VecMulI32x4(high_left, high_right),
                            ) if caps.has_vec_mul_i16x8 => {
                                if let Some((narrow_left, narrow_right)) =
                                    resolve_commutative_narrow_pair(
                                        graph, low_left, low_right, high_left, high_right, caps,
                                    )
                                {
                                    equivs.push((
                                        class,
                                        ENode::VecMulI16x8(narrow_left, narrow_right),
                                    ));
                                }
                            }
                            (
                                ENode::VecMulAddI32x4 {
                                    lhs: low_left,
                                    rhs: low_right,
                                    addend: low_addend,
                                },
                                ENode::VecMulAddI32x4 {
                                    lhs: high_left,
                                    rhs: high_right,
                                    addend: high_addend,
                                },
                            ) if caps.has_vec_mul_add_i16x8 => {
                                if let (Some((narrow_left, narrow_right)), Some(narrow_addend)) = (
                                    resolve_commutative_narrow_pair(
                                        graph, low_left, low_right, high_left, high_right, caps,
                                    ),
                                    resolve_narrow_i16x8_operand(
                                        graph,
                                        low_addend,
                                        high_addend,
                                        caps,
                                    ),
                                ) {
                                    equivs.push((
                                        class,
                                        ENode::VecMulAddI16x8 {
                                            lhs: narrow_left,
                                            rhs: narrow_right,
                                            addend: narrow_addend,
                                        },
                                    ));
                                }
                            }
                            (
                                ENode::VecSraI32x4(low_operand, low_shift),
                                ENode::VecSraI32x4(high_operand, high_shift),
                            ) if low_shift == high_shift
                                && (1..=15).contains(&low_shift)
                                && caps.has_vec_sra_i16x8 =>
                            {
                                if let Some(narrow_operand) = resolve_narrow_i16x8_operand(
                                    graph,
                                    low_operand,
                                    high_operand,
                                    caps,
                                ) {
                                    equivs.push((
                                        class,
                                        ENode::VecSraI16x8(narrow_operand, low_shift),
                                    ));
                                }
                            }
                            (
                                ENode::External(..)
                                | ENode::Const(..)
                                | ENode::Add(..)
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
                                | ENode::MaterializeBool(..)
                                | ENode::ExternalVec(..)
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
                                | ENode::VecSatSubI16x8(..),
                                ENode::External(..)
                                | ENode::Const(..)
                                | ENode::Add(..)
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
                                | ENode::MaterializeBool(..)
                                | ENode::ExternalVec(..)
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
                                | ENode::VecSatSubI16x8(..),
                            ) => {}
                        }
                    }
                }
            }
        }
    }
}

#[inline]
const fn fits_in_i16(range: ValueRange) -> bool {
    range.min >= i16::MIN as i128 && range.max <= i16::MAX as i128
}

#[inline]
fn class_fits_in_i16(graph: &AeGraph, class: EClassId) -> bool {
    graph
        .value_range_for_lane(class, VectorLaneWidth::Lane32)
        .is_some_and(fits_in_i16)
}

/// Returns `Some(widened)` iff `low` contains `VecWidenLowI16x8ToI32x4(widened)` and `high`
/// contains `VecWidenHighI16x8ToI32x4(widened)` for the same canonical `i16x8` class `widened`.
fn match_widen_pair(graph: &AeGraph, low: EClassId, high: EClassId) -> Option<EClassId> {
    for &low_node_id in graph.class_nodes(low) {
        if let ENode::VecWidenLowI16x8ToI32x4(low_source) = graph.node(low_node_id) {
            let low_canon = graph.find_const(low_source);
            for &high_node_id in graph.class_nodes(high) {
                if let ENode::VecWidenHighI16x8ToI32x4(high_source) = graph.node(high_node_id)
                    && graph.find_const(high_source) == low_canon
                {
                    return Some(low_canon);
                }
            }
        }
    }
    None
}

/// Resolves a `(low, high)` `i32x4` operand pair into an equivalent `i16x8`
/// e-class when both halves are proved to fit in signed `i16`.
fn resolve_narrow_i16x8_operand(
    graph: &mut AeGraph,
    low: EClassId,
    high: EClassId,
    caps: TargetRewriteCaps,
) -> Option<EClassId> {
    if graph.is_vec_zero(low) && graph.is_vec_zero(high) && caps.has_vec_zero {
        return Some(graph.add(ENode::VecZero));
    }
    if let Some(widened) = match_widen_pair(graph, low, high) {
        return Some(widened);
    }
    if caps.has_vec_pack_i32x4_to_i16x8
        && class_fits_in_i16(graph, low)
        && class_fits_in_i16(graph, high)
    {
        return Some(graph.add(ENode::VecPackI32x4PairToI16x8Sat(low, high)));
    }
    None
}

/// Resolves commutative `(low_left, low_right)` + `(high_left, high_right)` pairs,
/// trying both direct and swapped operand alignments so canonical e-class ordering never blocks narrowing.
fn resolve_commutative_narrow_pair(
    graph: &mut AeGraph,
    low_left: EClassId,
    low_right: EClassId,
    high_left: EClassId,
    high_right: EClassId,
    caps: TargetRewriteCaps,
) -> Option<(EClassId, EClassId)> {
    // Prefer direct widen-pair match first to avoid synthesizing intermediate packs.
    if let (Some(narrow_left), Some(narrow_right)) = (
        match_widen_pair(graph, low_left, high_left),
        match_widen_pair(graph, low_right, high_right),
    ) {
        return Some((narrow_left, narrow_right));
    }
    if let (Some(narrow_left), Some(narrow_right)) = (
        match_widen_pair(graph, low_left, high_right),
        match_widen_pair(graph, low_right, high_left),
    ) {
        return Some((narrow_left, narrow_right));
    }
    if let (Some(narrow_left), Some(narrow_right)) = (
        resolve_narrow_i16x8_operand(graph, low_left, high_left, caps),
        resolve_narrow_i16x8_operand(graph, low_right, high_right, caps),
    ) {
        return Some((narrow_left, narrow_right));
    }
    if let (Some(narrow_left), Some(narrow_right)) = (
        resolve_narrow_i16x8_operand(graph, low_left, high_right, caps),
        resolve_narrow_i16x8_operand(graph, low_right, high_left, caps),
    ) {
        return Some((narrow_left, narrow_right));
    }
    None
}

fn add_shifted_bitwise_rewrites(
    graph: &AeGraph,
    class: EClassId,
    operation: ShiftedAluOp,
    left: EClassId,
    right: EClassId,
    equivs: &mut Vec<(EClassId, ENode)>,
) {
    let pairs = [(left, right), (right, left)];
    let active = if left == right {
        &pairs[..1]
    } else {
        &pairs[..]
    };
    for &(lhs, operand) in active {
        for &child_node_id in graph.class_nodes(operand) {
            #[allow(clippy::wildcard_enum_match_arm)]
            // Only immediate shifts fuse into AArch64 bitwise ShiftedAluI64.
            let shifted = match graph.node(child_node_id) {
                ENode::ShlImm(rhs, shift) => Some((ShiftDirection::Left, rhs, shift)),
                ENode::ShrUImm(rhs, shift) => Some((ShiftDirection::RightUnsigned, rhs, shift)),
                ENode::ShrSImm(rhs, shift) => Some((ShiftDirection::RightSigned, rhs, shift)),
                _ => None,
            };
            if let Some((direction, rhs, shift)) = shifted
                && (1..=63).contains(&shift)
            {
                equivs.push((
                    class,
                    ENode::ShiftedAlu {
                        op: operation,
                        dir: direction,
                        lhs,
                        rhs,
                        shift,
                    },
                ));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::aegraph::{EmitRows, optimize_function_aegraph, tests::build_single_block_fn};
    use register_environment::baseline_target_register_environment;
    use selected_instructions::{
        SelectedInstruction, SelectedInstructionId, SelectedInstructionKind,
        SelectedInstructionProvenance, VirtualRegisterId, verify_selected_function_invariants,
    };
    use target::NativeTarget;

    #[test]
    fn encoded_zero_uses_the_right_operand_law() {
        use SelectedInstructionKind as Kind;
        let target = NativeTarget::linux_x64();
        let environment = baseline_target_register_environment(target).unwrap();
        let rows = EmitRows::resolve(
            &environment,
            &environment.selected_keys(),
            target.architecture,
        )
        .unwrap();
        let caps = rows.rewrite_caps(&[], None);
        let mut graph = AeGraph::with_capacity(8);
        let input = graph.add(ENode::External(VirtualRegisterId(0)));
        for (kind, absorbs) in [
            (Kind::AddressOffset { byte_offset: 0 }, false),
            (Kind::BitwiseOrI64Immediate { mask: 0 }, false),
            (Kind::BitwiseXorI64Immediate { mask: 0 }, false),
            (Kind::BitwiseAndI64Immediate { mask: 0 }, true),
            (Kind::WrappingMultiplyI64Immediate { immediate: 0 }, true),
        ] {
            let node = graph.pure_node(kind, RegFileClass::Gpr, &[input]).unwrap();
            let fold = algebraic_fold(&graph, node, caps);
            if absorbs {
                assert!(matches!(fold, Some(Fold::Node(ENode::Const(0)))));
            } else {
                assert!(matches!(fold, Some(Fold::Value(value)) if value == input));
            }
        }
        let node = graph
            .pure_node(
                Kind::AddressOffset { byte_offset: 1 },
                RegFileClass::Gpr,
                &[input],
            )
            .unwrap();
        assert!(algebraic_fold(&graph, node, caps).is_none());
    }

    #[test]
    fn extension_rewrites_require_encodable_widths() {
        let target = NativeTarget::linux_arm64();
        let environment = baseline_target_register_environment(target).unwrap();
        let rows = EmitRows::resolve(
            &environment,
            &environment.selected_keys(),
            target.architecture,
        )
        .unwrap();
        let caps = rows.rewrite_caps(&[], None);
        let extensions: [fn(EClassId, u8) -> ENode; 2] = [ENode::Zext, ENode::Sext];
        for extend in extensions {
            for width in 0..=u8::MAX {
                let mut graph = AeGraph::with_capacity(12);
                let original = graph.add(ENode::External(VirtualRegisterId(1)));
                let inner = graph.add(extend(original, width));
                let value = 0xdead_beef_8000_8080u64;
                let constant = graph.add(ENode::Const(value));
                let mut check = |node: ENode, expected: Option<ENode>| {
                    let class = graph.add(node);
                    let mut scratch = SaturateScratch::default();
                    scratch.collect_node_rewrites(&mut graph, class, node, caps, 0);
                    if expected.is_none() {
                        assert!(
                            scratch.pending_unions.is_empty(),
                            "{node:?} at width {width}"
                        );
                    }
                    assert_eq!(
                        scratch.pending_equivs,
                        expected.map(|result| (class, result)).as_slice(),
                        "{node:?} at width {width}"
                    );
                };
                for outer in extensions {
                    check(
                        outer(inner, 8),
                        matches!(width, 8 | 16 | 32).then(|| outer(original, 8)),
                    );
                }
                let direct = extend(constant, width);
                let folded = if let ENode::Zext(_, width) = direct {
                    match width {
                        8 => Some(u64::from(value as u8)),
                        16 => Some(u64::from(value as u16)),
                        32 => Some(u64::from(value as u32)),
                        _ => None,
                    }
                } else if let ENode::Sext(_, width) = direct {
                    match width {
                        8 => Some(value as i8 as u64),
                        16 => Some(value as i16 as u64),
                        32 => Some(value as i32 as u64),
                        _ => None,
                    }
                } else {
                    None
                };
                assert_eq!(
                    rows.can_emit_node(direct, &[]),
                    folded.is_some(),
                    "{direct:?}"
                );
                check(direct, folded.map(ENode::Const));
            }
        }
    }

    #[test]
    fn nested_shift_rewrites_require_two_valid_counts() {
        let target = NativeTarget::linux_arm64();
        let environment = baseline_target_register_environment(target).unwrap();
        let rows = EmitRows::resolve(
            &environment,
            &environment.selected_keys(),
            target.architecture,
        )
        .unwrap();
        let caps = rows.rewrite_caps(&[], None);
        let shifts: [fn(EClassId, u8) -> ENode; 3] =
            [ENode::ShlImm, ENode::ShrUImm, ENode::ShrSImm];
        for shift in shifts {
            for inner_count in 0..=u8::MAX {
                let mut graph = AeGraph::with_capacity(258);
                let source = graph.add(ENode::External(VirtualRegisterId(1)));
                let inner = graph.add(shift(source, inner_count));
                let mut scratch = SaturateScratch::default();
                for outer_count in 0..=u8::MAX {
                    let node = shift(inner, outer_count);
                    let class = graph.add(node);
                    scratch.pending_equivs.clear();
                    scratch.pending_unions.clear();
                    scratch.rewrite.nodes.clear();
                    scratch.collect_node_rewrites(&mut graph, class, node, caps, 0);
                    assert!(
                        scratch.pending_unions.is_empty(),
                        "{node:?}, inner {inner_count}"
                    );
                    if inner_count >= 64 || outer_count >= 64 {
                        assert!(
                            scratch.pending_equivs.is_empty(),
                            "{node:?}, inner {inner_count}: {:?}",
                            scratch.pending_equivs
                        );
                        continue;
                    }
                    // At width, logical shifts have lost every bit. Signed shifts retain the sign.
                    let total = inner_count + outer_count;
                    let expected = if matches!(node, ENode::ShrSImm(..)) {
                        ENode::ShrSImm(source, total.min(63))
                    } else if total >= 64 {
                        ENode::Const(0)
                    } else {
                        shift(source, total)
                    };
                    assert_eq!(
                        scratch.pending_equivs,
                        [(class, expected)],
                        "{node:?}, inner {inner_count}"
                    );
                }
            }
        }
    }

    #[test]
    fn saturation_requires_valid_mask_and_extension_widths() {
        let target = NativeTarget::linux_arm64();
        let environment = baseline_target_register_environment(target).unwrap();
        let rows = EmitRows::resolve(
            &environment,
            &environment.selected_keys(),
            target.architecture,
        )
        .unwrap();
        let caps = rows.rewrite_caps(&[], None);
        for width in 0..=u8::MAX {
            let mut graph = AeGraph::with_capacity(16);
            let word = graph.add(ENode::Const(u64::MAX));
            let one = graph.add(ENode::Const(1));
            let mask = graph.add(ENode::AndMask(word, width));
            let extension = graph.add(ENode::Zext(one, width));
            let input = graph.add(ENode::External(VirtualRegisterId(1)));
            let inner = graph.add(ENode::AndMask(input, width));
            let outer = graph.add(ENode::Zext(inner, 8));
            let bypass = graph.add(ENode::Zext(input, 8));
            saturate(&mut graph, caps, 4);

            let extended = matches!(width, 8 | 16 | 32).then_some(1);
            assert_eq!(
                graph.const_val(graph.find_const(extension)),
                extended,
                "extension {width}"
            );
            let masked = (1..=64)
                .contains(&width)
                .then(|| ((1u128 << width) - 1) as u64);
            assert_eq!(
                graph.const_val(graph.find_const(mask)),
                masked,
                "mask {width}"
            );
            assert_eq!(
                graph.find_const(outer) == graph.find_const(bypass),
                (8..=64).contains(&width),
                "bypass {width}"
            );
        }
    }

    #[test]
    fn shifted_alu_constants_preserve_operand_order_and_shift_width() {
        let target = NativeTarget::linux_arm64();
        let environment = baseline_target_register_environment(target).unwrap();
        let rows = EmitRows::resolve(
            &environment,
            &environment.selected_keys(),
            target.architecture,
        )
        .unwrap();
        let caps = rows.rewrite_caps(&[], None);
        let left = 0xac5a_96f0_9e32_71d3_u64;
        for right in [0x9234_5678_9abc_def1_u64, 0x7234_5678_9abc_def1] {
            let mut graph = AeGraph::with_capacity(1024);
            let lhs = graph.add(ENode::Const(left));
            let rhs = graph.add(ENode::Const(right));
            let mut check = |node: ENode, expected: Option<u64>| {
                let class = graph.add(node);
                let mut scratch = SaturateScratch::default();
                scratch.collect_node_rewrites(&mut graph, class, node, caps, 0);
                assert!(scratch.pending_unions.is_empty(), "{node:?}");
                if let Some(value) = expected {
                    assert_eq!(
                        scratch.pending_equivs,
                        [(class, ENode::Const(value))],
                        "{node:?}"
                    );
                } else {
                    assert!(
                        scratch.pending_equivs.is_empty(),
                        "{node:?} produced {:?}",
                        scratch.pending_equivs
                    );
                }
            };
            for shift in 64..=u8::MAX {
                check(ENode::ShlImm(rhs, shift), None);
                check(ENode::ShrUImm(rhs, shift), None);
                check(ENode::ShrSImm(rhs, shift), None);
                check(
                    ENode::AddShiftedLeft {
                        base: lhs,
                        index: rhs,
                        shift,
                    },
                    None,
                );
            }
            for shift in 0..=u8::MAX {
                let reference_count = shift.min(63);
                // Widen before shifting to keep the reference independent of wrapping counts.
                let unsigned = u128::from(right);
                let signed = i128::from(right as i64);
                for (direction, shifted) in [
                    (ShiftDirection::Left, (unsigned << reference_count) as u64),
                    (
                        ShiftDirection::RightUnsigned,
                        (unsigned >> reference_count) as u64,
                    ),
                    (
                        ShiftDirection::RightSigned,
                        (signed >> reference_count) as u64,
                    ),
                ] {
                    for (operation, expected) in [
                        (ShiftedAluOp::Add, left.wrapping_add(shifted)),
                        (ShiftedAluOp::Subtract, left.wrapping_sub(shifted)),
                        (ShiftedAluOp::BitwiseAnd, left & shifted),
                        (ShiftedAluOp::BitwiseOr, left | shifted),
                        (ShiftedAluOp::BitwiseXor, left ^ shifted),
                    ] {
                        let node = ENode::ShiftedAlu {
                            op: operation,
                            dir: direction,
                            lhs,
                            rhs,
                            shift,
                        };
                        check(node, (shift < 64).then_some(expected));
                    }
                }
            }
        }
    }

    #[test]
    fn x86_low_masks_emit_zero_extensions_only_at_supported_widths() {
        let target = NativeTarget::windows_x64();
        let environment = baseline_target_register_environment(target).unwrap();
        let rows = EmitRows::resolve(
            &environment,
            &environment.selected_keys(),
            target.architecture,
        )
        .unwrap();
        for (width, expected) in [
            (8, SelectedInstructionKind::ZeroExtendU8),
            (16, SelectedInstructionKind::ZeroExtendU16),
            (32, SelectedInstructionKind::ZeroExtendU32),
            (33, SelectedInstructionKind::BitwiseAndI64),
        ] {
            let selected = |node, id| {
                rows.build_instruction(
                    node,
                    VirtualRegisterId(id + 1),
                    SelectedInstructionId(id),
                    SelectedInstructionProvenance::default(),
                    |class| Some(VirtualRegisterId(class.0)),
                )
                .unwrap()
            };
            let instructions = vec![
                selected(ENode::Const((1u64 << width) - 1), 0),
                selected(ENode::And(EClassId(0), EClassId(1)), 1),
            ];
            let (mut function, environment, keys, class) =
                build_single_block_fn(target, 1, 2, instructions, VirtualRegisterId(2));
            let changed =
                optimize_function_aegraph(&mut function, &environment, &keys, class, None);
            assert_eq!(changed, width != 33);
            let body = &function.blocks[0].instructions;
            assert_eq!(body.len(), if changed { 1 } else { 2 });
            assert_eq!(body.last().unwrap().kind, expected);
            verify_selected_function_invariants(&function).unwrap();
        }
    }

    #[test]
    fn saturating_i16_rewrites_reject_out_of_carrier_operands() {
        let target = NativeTarget::linux_arm64();
        let environment = baseline_target_register_environment(target).unwrap();
        let rows = EmitRows::resolve(
            &environment,
            &environment.selected_keys(),
            target.architecture,
        )
        .unwrap();
        let caps = rows.rewrite_caps(&[], None);
        let mut graph = AeGraph::with_capacity(16);
        let unsigned_lane = graph.add(ENode::ExternalVec(VirtualRegisterId(0)));
        let neg_signed = graph.add(ENode::ExternalVec(VirtualRegisterId(1)));
        let pos_signed = graph.add(ENode::ExternalVec(VirtualRegisterId(2)));
        let small_signed = graph.add(ENode::ExternalVec(VirtualRegisterId(3)));
        graph.refine_value_range(unsigned_lane, ValueRange::new(40_000, 40_000).unwrap());
        graph.refine_value_range(neg_signed, ValueRange::new(-10_000, -10_000).unwrap());
        graph.refine_value_range(pos_signed, ValueRange::new(10_000, 10_000).unwrap());
        graph.refine_value_range(small_signed, ValueRange::new(-1_000, 1_000).unwrap());

        // `40_000u16` is `-25_536i16`: `-25_536 + (-10_000)` saturates to `-32_768`,
        // while wrapping add produces `+30_000`. Must NOT rewrite to `VecAddI16x8`.
        let unsafe_add = graph.add(ENode::VecSatAddI16x8(unsigned_lane, neg_signed));
        // `-25_536 - 10_000` saturates to `-32_768`, while wrapping sub produces `+30_000`.
        let unsafe_sub = graph.add(ENode::VecSatSubI16x8(unsigned_lane, pos_signed));
        // Valid in-`i16` non-overflowing operands still rewrite cleanly.
        let safe_add = graph.add(ENode::VecSatAddI16x8(small_signed, pos_signed));
        let safe_sub = graph.add(ENode::VecSatSubI16x8(small_signed, pos_signed));

        saturate(&mut graph, caps, 4);
        let has_wrapping = |class: EClassId| {
            graph
                .class_nodes(graph.find_const(class))
                .iter()
                .any(|&id| {
                    matches!(
                        graph.node(id),
                        ENode::VecAddI16x8(..) | ENode::VecSubI16x8(..)
                    )
                })
        };
        assert!(!has_wrapping(unsafe_add));
        assert!(!has_wrapping(unsafe_sub));
        assert!(has_wrapping(safe_add));
        assert!(has_wrapping(safe_sub));
    }

    #[test]
    fn vector_rewrites_reject_cross_lane_width_range_relaxation_and_narrowing() {
        let target = NativeTarget::linux_arm64();
        let environment = baseline_target_register_environment(target).unwrap();
        let rows = EmitRows::resolve(
            &environment,
            &environment.selected_keys(),
            target.architecture,
        )
        .unwrap();
        let caps = rows.rewrite_caps(&[], None);
        let mut graph = AeGraph::with_capacity(24);
        let raw_bytes = graph.add(ENode::ExternalVec(VirtualRegisterId(0)));

        // `widened_i16` has `Lane16` range `[0, 255]`.
        let widened_i16 = graph.add(ENode::VecWidenU8x8ToI16x8(raw_bytes));

        // Negative 1: packing `widened_i16` as `i32x4` can produce `32767` in a lane;
        // saturating add of the packed result with itself MUST NOT relax to wrapping add.
        let cross_packed = graph.add(ENode::VecPackI32x4PairToI16x8Sat(widened_i16, widened_i16));
        let cross_sat_add = graph.add(ENode::VecSatAddI16x8(cross_packed, cross_packed));

        // Negative 2: `VecAddU32x4(widened_i16, widened_i16)` packed to `i16x8` MUST NOT
        // narrow to `VecAddI16x8(Pack, Pack)` because `[1, 1]` i16 lanes represent `65537i32`.
        let cross_u32_add = graph.add(ENode::VecAddU32x4(widened_i16, widened_i16));
        let cross_narrow_pack = graph.add(ENode::VecPackI32x4PairToI16x8Sat(
            cross_u32_add,
            cross_u32_add,
        ));

        // Positive 1: matching `Lane16` inputs `[0, 255]` DO relax `VecSatAddI16x8` to `VecAddI16x8`.
        let safe_sat_add = graph.add(ENode::VecSatAddI16x8(widened_i16, widened_i16));

        // Positive 2: matching `Lane32` inputs `[0, 255]` from `VecWidenLowI16x8ToI32x4`
        // DO narrow `VecPackI32x4PairToI16x8Sat(VecAddU32x4(a, b), ...)` to `VecAddI16x8`.
        let widened_i32 = graph.add(ENode::VecWidenLowI16x8ToI32x4(widened_i16));
        let safe_u32_add = graph.add(ENode::VecAddU32x4(widened_i32, widened_i32));
        let safe_narrow_pack = graph.add(ENode::VecPackI32x4PairToI16x8Sat(
            safe_u32_add,
            safe_u32_add,
        ));

        saturate(&mut graph, caps, 4);
        let has_wrapping_i16_add = |class: EClassId| {
            graph
                .class_nodes(graph.find_const(class))
                .iter()
                .any(|&id| matches!(graph.node(id), ENode::VecAddI16x8(..)))
        };
        assert!(!has_wrapping_i16_add(cross_sat_add));
        assert!(!has_wrapping_i16_add(cross_narrow_pack));
        assert!(has_wrapping_i16_add(safe_sat_add));
        assert!(has_wrapping_i16_add(safe_narrow_pack));
    }

    #[test]
    fn select_boolean_lowers_to_materialize_boolean_across_targets() {
        for target in [NativeTarget::windows_x64(), NativeTarget::linux_arm64()] {
            let environment = baseline_target_register_environment(target).unwrap();
            let keys = environment.selected_keys();
            let rows = EmitRows::resolve(&environment, &keys, target.architecture).unwrap();
            let select_row = environment.constraint(keys.select_i64.unwrap()).unwrap();
            let mat_row = environment.constraint(keys.materialize_i64).unwrap();
            let cmp_row = environment.constraint(keys.compare_i64).unwrap();

            let make_ops = |row: &register_model::RegisterInstructionConstraint,
                            vregs: &[VirtualRegisterId]| {
                row.operands
                    .iter()
                    .zip(vregs)
                    .map(
                        |(operand, &virtual_register)| selected_instructions::SelectedOperand {
                            operand: operand.operand,
                            virtual_register,
                            class: operand.class,
                            access: operand.access,
                            early_clobber: operand.early_clobber,
                            fixed_view: operand.fixed_view,
                            tied_to: operand.tied_to,
                        },
                    )
                    .collect::<Vec<_>>()
            };

            let build_case = |cond: SelectI64Condition, true_const: u64, false_const: u64| {
                let instructions = vec![
                    SelectedInstruction {
                        id: SelectedInstructionId(0),
                        kind: SelectedInstructionKind::MaterializeI64 {
                            value:
                                selected_instructions::SelectedInt64Immediate::from_integer_value(
                                    semantic_vocabulary::IntegerValue::Unsigned(u128::from(
                                        true_const,
                                    )),
                                )
                                .expect("selected immediate fits 64 bits"),
                        },
                        constraint: keys.materialize_i64,
                        operands: (make_ops(mat_row, &[VirtualRegisterId(2)])).into(),
                        implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
                        clobbers: (mat_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(1),
                        kind: SelectedInstructionKind::MaterializeI64 {
                            value:
                                selected_instructions::SelectedInt64Immediate::from_integer_value(
                                    semantic_vocabulary::IntegerValue::Unsigned(u128::from(
                                        false_const,
                                    )),
                                )
                                .expect("selected immediate fits 64 bits"),
                        },
                        constraint: keys.materialize_i64,
                        operands: (make_ops(mat_row, &[VirtualRegisterId(3)])).into(),
                        implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
                        clobbers: (mat_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(2),
                        kind: SelectedInstructionKind::CompareI64,
                        constraint: keys.compare_i64,
                        operands: (make_ops(
                            cmp_row,
                            &[VirtualRegisterId(0), VirtualRegisterId(1)],
                        ))
                        .into(),
                        implicit_uses: (cmp_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (cmp_row.implicit_defs.as_slice()).into(),
                        clobbers: (cmp_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(3),
                        kind: SelectedInstructionKind::SelectI64 { condition: cond },
                        constraint: keys.select_i64.unwrap(),
                        operands: (make_ops(
                            select_row,
                            &[
                                VirtualRegisterId(2),
                                VirtualRegisterId(3),
                                VirtualRegisterId(4),
                            ],
                        ))
                        .into(),
                        implicit_uses: (select_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (select_row.implicit_defs.as_slice()).into(),
                        clobbers: (select_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                ];
                build_single_block_fn(target, 2, 3, instructions, VirtualRegisterId(4))
            };

            // Positive 1: `SelectI64(U64LessOrEqual, 1, 0)` -> `MaterializeBooleanU64LessOrEqual`.
            let (mut direct_fn, env, keys, class) =
                build_case(SelectI64Condition::U64LessOrEqual, 1, 0);
            assert!(optimize_function_aegraph(
                &mut direct_fn,
                &env,
                &keys,
                class,
                None
            ));
            assert_eq!(
                direct_fn.blocks[0].instructions.last().unwrap().kind,
                SelectedInstructionKind::MaterializeBooleanU64LessOrEqual,
                "{target:?}: SelectI64(U64LessOrEqual, 1, 0) must lower to MaterializeBooleanU64LessOrEqual"
            );
            verify_selected_function_invariants(&direct_fn).unwrap();

            // Positive 2: `SelectI64(U64GreaterThan, 0, 1)` -> inverted `MaterializeBooleanU64LessOrEqual`.
            let (mut inv_fn, env, keys, class) =
                build_case(SelectI64Condition::U64GreaterThan, 0, 1);
            assert!(optimize_function_aegraph(
                &mut inv_fn,
                &env,
                &keys,
                class,
                None
            ));
            assert_eq!(
                inv_fn.blocks[0].instructions.last().unwrap().kind,
                SelectedInstructionKind::MaterializeBooleanU64LessOrEqual,
                "{target:?}: SelectI64(U64GreaterThan, 0, 1) must invert to MaterializeBooleanU64LessOrEqual"
            );
            verify_selected_function_invariants(&inv_fn).unwrap();

            // Negative 1: non-boolean arms `(2, 0)` must stay `SelectI64`.
            let (mut non_bool_fn, env, keys, class) =
                build_case(SelectI64Condition::U64LessOrEqual, 2, 0);
            let _ = optimize_function_aegraph(&mut non_bool_fn, &env, &keys, class, None);
            assert_eq!(
                non_bool_fn.blocks[0].instructions.last().unwrap().kind,
                SelectedInstructionKind::SelectI64 {
                    condition: SelectI64Condition::U64LessOrEqual
                },
                "{target:?}: SelectI64(cond, 2, 0) must remain SelectI64"
            );

            // Negative 2: unsupported `U64GreaterThan` with `(1, 0)` fails closed in aegraph.
            let (mut unsupported_fn, env, keys, class) =
                build_case(SelectI64Condition::U64GreaterThan, 1, 0);
            let _ = optimize_function_aegraph(&mut unsupported_fn, &env, &keys, class, None);
            assert_eq!(
                unsupported_fn.blocks[0].instructions.last().unwrap().kind,
                SelectedInstructionKind::SelectI64 {
                    condition: SelectI64Condition::U64GreaterThan
                },
                "{target:?}: SelectI64(U64GreaterThan, 1, 0) must fail closed in aegraph"
            );
            let _ = rows;
        }
    }

    #[test]
    fn double_mask_and_associative_bitwise_rewrites_fold_cleanly() {
        for target in [NativeTarget::windows_x64(), NativeTarget::linux_arm64()] {
            let environment = baseline_target_register_environment(target).unwrap();
            let rows = EmitRows::resolve(
                &environment,
                &environment.selected_keys(),
                target.architecture,
            )
            .unwrap();
            let caps = rows.rewrite_caps(&[], None);
            let mut graph = AeGraph::with_capacity(32);
            let input = graph.add(ENode::External(VirtualRegisterId(0)));
            let mask_ff00 = graph.add(ENode::Const(0xff00));
            let mask_0ff0 = graph.add(ENode::Const(0x0ff0));
            let mask_00ff = graph.add(ENode::Const(0x00ff));
            let mask_0f00 = graph.add(ENode::Const(0x0f00));
            let mask_0f = graph.add(ENode::Const(0x0f));
            let mask_f0 = graph.add(ENode::Const(0xf0));
            let mask_ff = graph.add(ENode::Const(0xff));
            let mask_55 = graph.add(ENode::Const(0x55));

            let inner_and = graph.add(ENode::And(input, mask_ff00));
            let double_and = graph.add(ENode::And(inner_and, mask_0ff0));
            let expected_and = graph.add(ENode::And(input, mask_0f00));
            let disjoint_and = graph.add(ENode::And(inner_and, mask_00ff));

            let inner_or = graph.add(ENode::Or(input, mask_0f));
            let double_or = graph.add(ENode::Or(inner_or, mask_f0));
            let expected_or = graph.add(ENode::Or(input, mask_ff));

            let inner_xor = graph.add(ENode::Xor(input, mask_55));
            let double_xor = graph.add(ENode::Xor(inner_xor, mask_55));

            saturate(&mut graph, caps, 4);

            assert_eq!(
                graph.find_const(double_and),
                graph.find_const(expected_and),
                "{target:?}: (x & 0xff00) & 0x0ff0 must fold to x & 0x0f00"
            );
            assert_eq!(
                graph.const_val(graph.find_const(disjoint_and)),
                Some(0),
                "{target:?}: (x & 0xff00) & 0x00ff must fold to 0"
            );
            assert_eq!(
                graph.find_const(double_or),
                graph.find_const(expected_or),
                "{target:?}: (x | 0x0f) | 0xf0 must fold to x | 0xff"
            );
            assert_eq!(
                graph.find_const(double_xor),
                graph.find_const(input),
                "{target:?}: (x ^ 0x55) ^ 0x55 must fold to x"
            );
        }
    }

    #[test]
    fn add_sub_cancellation_folds_identity_and_preserves_distinct_operands() {
        let target = NativeTarget::linux_x64();
        let environment = baseline_target_register_environment(target).unwrap();
        let rows = EmitRows::resolve(
            &environment,
            &environment.selected_keys(),
            target.architecture,
        )
        .unwrap();
        let caps = rows.rewrite_caps(&[], None);
        let mut graph = AeGraph::with_capacity(16);
        let first = graph.add(ENode::External(VirtualRegisterId(0)));
        let second = graph.add(ENode::External(VirtualRegisterId(1)));
        let third = graph.add(ENode::External(VirtualRegisterId(2)));

        let sum = graph.add(ENode::Add(first, second));
        let cancel_left = graph.add(ENode::Sub(sum, first));
        let cancel_right = graph.add(ENode::Sub(sum, second));
        let non_cancel = graph.add(ENode::Sub(sum, third));

        let diff = graph.add(ENode::Sub(first, second));
        let cancel_add = graph.add(ENode::Add(diff, second));
        let self_sub = graph.add(ENode::Sub(first, first));

        saturate(&mut graph, caps, 4);

        assert_eq!(graph.find_const(cancel_left), graph.find_const(second));
        assert_eq!(graph.find_const(cancel_right), graph.find_const(first));
        assert_eq!(graph.find_const(cancel_add), graph.find_const(first));
        assert_eq!(graph.const_val(graph.find_const(self_sub)), Some(0));
        assert_ne!(graph.find_const(non_cancel), graph.find_const(first));
        assert_ne!(graph.find_const(non_cancel), graph.find_const(second));
    }
}
