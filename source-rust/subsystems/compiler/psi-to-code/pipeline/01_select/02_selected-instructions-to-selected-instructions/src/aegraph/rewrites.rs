// Target-gated algebraic, strength-reduction, range-based, and SIMD rewrite
// saturation rules over `AeGraph` for downstream DP extraction.

use operation_evidence::value_ranges::ValueRange;
use selected_instructions::{SelectI64Condition, ShiftDirection, ShiftedAluOp};

use super::egraph::{AeGraph, EClassId, ENode, ENodeId, VectorLaneWidth};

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
    /// Whether 128-bit `PackedMulAddI32x4Reg` (`mla.4s`) is available as a single fused op (AArch64).
    pub(crate) has_vec_mul_add_i32x4: bool,
    /// Whether `PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg` (`sqshrun.8b`) is available (AArch64).
    pub(crate) has_vec_sra_narrow_u8x8: bool,
    /// Whether `PackedMaterializeZero` (`movi v, #0` / `pxor xmm, xmm`) is available.
    pub(crate) has_vec_zero: bool,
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
    class_nodes: Vec<ENodeId>, // Snapshot of current class's nodes so rewrites can mutate `eg`.
    operand_nodes: Vec<ENodeId>, // Snapshot of first operand class's nodes during nested-pattern checks.
    other_nodes: Vec<ENodeId>, // Snapshot of second operand class's nodes during nested-pattern checks.
    known_bits: super::known_bits::KnownBitsScratch, // Reusable known-zero/one bit analysis scratch.
}

/// Reusable saturation buffers hoisted across pure regions.
#[derive(Default)]
pub(crate) struct SaturateScratch {
    pending_equivs: Vec<(EClassId, ENode)>,
    pending_unions: Vec<(EClassId, EClassId)>,
    rewrite: RewriteScratch,
}

/// Saturates `eg` up to `max_iters` rounds, stopping early at fixed point.
#[cfg(any(test, feature = "dag-profile", feature = "dag-bytes"))]
pub(crate) fn saturate(eg: &mut AeGraph, caps: TargetRewriteCaps, max_iters: usize) {
    let mut sat = SaturateScratch::default();
    let _ = saturate_with_scratch(eg, caps, max_iters, &mut sat);
}

/// Saturates `eg` up to `max_iters` rounds reusing `sat`, returning `true` iff
/// any union or equivalent e-node was added.
pub(crate) fn saturate_with_scratch(
    eg: &mut AeGraph,
    caps: TargetRewriteCaps,
    max_iters: usize,
    sat: &mut SaturateScratch,
) -> bool {
    let mut any_changed = false;
    for _ in 0..max_iters {
        sat.pending_equivs.clear();
        sat.pending_unions.clear();
        super::known_bits::collect_with_scratch(
            eg,
            &mut sat.rewrite.known_bits,
            &mut sat.pending_equivs,
            &mut sat.pending_unions,
        );

        let class_count = eg.class_count();
        for c_raw in 0..class_count {
            let class = EClassId(c_raw as u32);
            if !eg.is_canonical(class) {
                continue;
            }
            sat.rewrite.class_nodes.clear();
            sat.rewrite
                .class_nodes
                .extend_from_slice(eg.class_nodes(class));
            for &nid in &sat.rewrite.class_nodes {
                let node = eg.node(nid);
                collect_node_rewrites(
                    eg,
                    class,
                    node,
                    caps,
                    &mut sat.rewrite.operand_nodes,
                    &mut sat.rewrite.other_nodes,
                    &mut sat.pending_equivs,
                    &mut sat.pending_unions,
                );
            }
        }

        let mut changed = false;
        for (a, b) in sat.pending_unions.drain(..) {
            if eg.union_acyclic(a, b) {
                changed = true;
            }
        }
        for (class, node) in sat.pending_equivs.drain(..) {
            if eg.add_equivalent(class, node) {
                changed = true;
            }
        }
        if !changed {
            break;
        }
        any_changed = true;
        eg.rebuild();
    }
    any_changed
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

fn collect_node_rewrites(
    eg: &mut AeGraph,
    class: EClassId,
    node: ENode,
    caps: TargetRewriteCaps,
    operand_scratch: &mut Vec<ENodeId>,
    other_scratch: &mut Vec<ENodeId>,
    equivs: &mut Vec<(EClassId, ENode)>,
    unions: &mut Vec<(EClassId, EClassId)>,
) {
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

        ENode::Add(a, b) => {
            let ca = eg.const_val(a);
            let cb = eg.const_val(b);
            if let (Some(va), Some(vb)) = (ca, cb) {
                equivs.push((class, ENode::Const(va.wrapping_add(vb))));
                return;
            }
            if ca == Some(0) {
                unions.push((class, b));
            }
            if cb == Some(0) {
                unions.push((class, a));
            }
            // x + x == x << 1
            if a == b && caps.can_introduce_shift_or_mask {
                equivs.push((class, ENode::ShlImm(a, 1)));
            }
            // Immediate forms for `x + Const(c)`
            for (var, c_opt) in [(a, cb), (b, ca)] {
                if let Some(c) = c_opt {
                    add_offset_alternatives(class, var, c, caps, equivs);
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
            let pairs = [(a, b), (b, a)];
            let active_pairs = if a == b { &pairs[..1] } else { &pairs[..] };
            for &(other, operand) in active_pairs {
                if !caps.has_add_imm || caps.architecture != target::Architecture::X86_64 {
                    // Read-only fast path (e.g. AArch64): no `eg.add` mutation, zero copy.
                    for &child_nid in eg.class_nodes(operand) {
                        #[allow(clippy::wildcard_enum_match_arm)]
                        // Targeted fusion patterns for Add operands; other nodes do not fuse here.
                        match eg.node(child_nid) {
                            ENode::ShlImm(idx, k) if k >= 1 && k <= caps.max_add_shifted_left => {
                                equivs.push((
                                    class,
                                    ENode::AddShiftedLeft {
                                        base: other,
                                        index: idx,
                                        shift: k,
                                    },
                                ));
                            }
                            ENode::ShrUImm(rhs, k)
                                if caps.has_shifted_alu && (1..=63).contains(&k) =>
                            {
                                equivs.push((
                                    class,
                                    ENode::ShiftedAlu {
                                        op: ShiftedAluOp::Add,
                                        dir: ShiftDirection::RightUnsigned,
                                        lhs: other,
                                        rhs,
                                        shift: k,
                                    },
                                ));
                            }
                            ENode::ShrSImm(rhs, k)
                                if caps.has_shifted_alu && (1..=63).contains(&k) =>
                            {
                                equivs.push((
                                    class,
                                    ENode::ShiftedAlu {
                                        op: ShiftedAluOp::Add,
                                        dir: ShiftDirection::RightSigned,
                                        lhs: other,
                                        rhs,
                                        shift: k,
                                    },
                                ));
                            }
                            ENode::Mul(ml, mr) if caps.has_madd => {
                                equivs.push((
                                    class,
                                    ENode::Madd {
                                        lhs: ml,
                                        rhs: mr,
                                        addend: other,
                                    },
                                ));
                            }
                            _ => {}
                        }
                    }
                    continue;
                }
                operand_scratch.clear();
                operand_scratch.extend_from_slice(eg.class_nodes(operand));
                for &child_nid in &*operand_scratch {
                    #[allow(clippy::wildcard_enum_match_arm)]
                    // Targeted fusion patterns for Add operands; other nodes do not fuse here.
                    match eg.node(child_nid) {
                        ENode::ShlImm(idx_c, k) if k >= 1 && k <= caps.max_add_shifted_left => {
                            equivs.push((
                                class,
                                ENode::AddShiftedLeft {
                                    base: other,
                                    index: idx_c,
                                    shift: k,
                                },
                            ));
                            other_scratch.clear();
                            other_scratch.extend_from_slice(eg.class_nodes(other));
                            for &other_nid in &*other_scratch {
                                if let ENode::AddImm(base_inner, disp) = eg.node(other_nid) {
                                    let scaled = eg.add(ENode::AddShiftedLeft {
                                        base: base_inner,
                                        index: idx_c,
                                        shift: k,
                                    });
                                    equivs.push((class, ENode::AddImm(scaled, disp)));
                                }
                            }
                        }
                        ENode::AddImm(inner, c1) => {
                            if let Some(c2) = eg.const_val(other)
                                && let Ok(c2_i32) = i32::try_from(c2 as i64)
                                && let Some(sum) = c1.checked_add(c2_i32)
                            {
                                equivs.push((class, ENode::AddImm(inner, sum)));
                            }
                            if other > operand {
                                other_scratch.clear();
                                other_scratch.extend_from_slice(eg.class_nodes(other));
                                for &other_nid in &*other_scratch {
                                    if let ENode::AddImm(other_inner, c2) = eg.node(other_nid)
                                        && let Some(sum) = c1.checked_add(c2)
                                    {
                                        let inner_sum = eg.add(ENode::Add(inner, other_inner));
                                        equivs.push((class, ENode::AddImm(inner_sum, sum)));
                                    }
                                }
                            }
                        }
                        ENode::ShrUImm(rhs, k) if caps.has_shifted_alu && (1..=63).contains(&k) => {
                            equivs.push((
                                class,
                                ENode::ShiftedAlu {
                                    op: ShiftedAluOp::Add,
                                    dir: ShiftDirection::RightUnsigned,
                                    lhs: other,
                                    rhs,
                                    shift: k,
                                },
                            ));
                        }
                        ENode::ShrSImm(rhs, k) if caps.has_shifted_alu && (1..=63).contains(&k) => {
                            equivs.push((
                                class,
                                ENode::ShiftedAlu {
                                    op: ShiftedAluOp::Add,
                                    dir: ShiftDirection::RightSigned,
                                    lhs: other,
                                    rhs,
                                    shift: k,
                                },
                            ));
                        }
                        ENode::Mul(ml, mr) if caps.has_madd => {
                            equivs.push((
                                class,
                                ENode::Madd {
                                    lhs: ml,
                                    rhs: mr,
                                    addend: other,
                                },
                            ));
                        }
                        _ => {}
                    }
                }
            }
        }

        ENode::Sub(a, b) => {
            if let (Some(ca), Some(cb)) = (eg.const_val(a), eg.const_val(b)) {
                equivs.push((class, ENode::Const(ca.wrapping_sub(cb))));
                return;
            }
            if a == b {
                equivs.push((class, ENode::Const(0)));
                return;
            }
            if eg.const_val(b) == Some(0) {
                unions.push((class, a));
            }
            if let Some(c) = eg.const_val(b) {
                if caps.admits_subtract(c) {
                    equivs.push((class, ENode::SubImm(a, c as u32)));
                }
                if let Ok(neg_off) = i32::try_from(c.wrapping_neg() as i64)
                    && caps.admits_add(neg_off)
                {
                    equivs.push((class, ENode::AddImm(a, neg_off)));
                    // `(x + c1) - c2 -> AddImm(x, c1 - c2)`
                    for &lhs_nid in eg.class_nodes(a) {
                        if let ENode::AddImm(inner, c1) = eg.node(lhs_nid)
                            && let Some(diff) = c1.checked_add(neg_off)
                            && caps.admits_add(diff)
                        {
                            equivs.push((class, ENode::AddImm(inner, diff)));
                        }
                    }
                }
            }
            // Constant-factor `a - (x * C)` -> `Madd(x, Const(-C), a)` on AArch64.
            if caps.has_madd {
                operand_scratch.clear();
                operand_scratch.extend_from_slice(eg.class_nodes(b));
                for &child_nid in &*operand_scratch {
                    if let ENode::Mul(ml, mr) = eg.node(child_nid) {
                        let pairs = [(ml, mr), (mr, ml)];
                        let active = if ml == mr { &pairs[..1] } else { &pairs[..] };
                        for &(var, c_class) in active {
                            if let Some(c) = eg.const_val(c_class)
                                && c != 0
                                && !c.is_power_of_two()
                            {
                                let neg_c = eg.add(ENode::Const(c.wrapping_neg()));
                                equivs.push((
                                    class,
                                    ENode::Madd {
                                        lhs: var,
                                        rhs: neg_c,
                                        addend: a,
                                    },
                                ));
                            }
                        }
                    }
                }
            }
            if caps.has_shifted_alu {
                for &child_nid in eg.class_nodes(b) {
                    #[allow(clippy::wildcard_enum_match_arm)]
                    // Only immediate shifts fuse into AArch64 ShiftedAluI64.
                    let shifted = match eg.node(child_nid) {
                        ENode::ShlImm(rhs, k) => Some((ShiftDirection::Left, rhs, k)),
                        ENode::ShrUImm(rhs, k) => Some((ShiftDirection::RightUnsigned, rhs, k)),
                        ENode::ShrSImm(rhs, k) => Some((ShiftDirection::RightSigned, rhs, k)),
                        _ => None,
                    };
                    if let Some((dir, rhs, k)) = shifted
                        && (1..=63).contains(&k)
                    {
                        equivs.push((
                            class,
                            ENode::ShiftedAlu {
                                op: ShiftedAluOp::Subtract,
                                dir,
                                lhs: a,
                                rhs,
                                shift: k,
                            },
                        ));
                    }
                }
            }
        }

        ENode::Mul(a, b) => {
            let ca = eg.const_val(a);
            let cb = eg.const_val(b);
            if let (Some(va), Some(vb)) = (ca, cb) {
                equivs.push((class, ENode::Const(va.wrapping_mul(vb))));
                return;
            }
            let pairs = [(a, cb), (b, ca)];
            let active = if a == b { &pairs[..1] } else { &pairs[..] };
            for &(var, c_opt) in active {
                let Some(c) = c_opt else {
                    continue;
                };
                if c == 0 {
                    equivs.push((class, ENode::Const(0)));
                } else if c == 1 {
                    unions.push((class, var));
                } else if c.is_power_of_two() {
                    let k = c.trailing_zeros() as u8;
                    if (1..=63).contains(&k) && caps.can_introduce_shift_or_mask {
                        equivs.push((class, ENode::ShlImm(var, k)));
                    }
                } else {
                    // IMUL sign-extends both immediate widths. Test the entire
                    // 64-bit bit pattern before admitting this alternative.
                    // Never emit 3-cycle IMUL for 0, 1, or power-of-2 factors.
                    if caps.has_mul_imm
                        && let Ok(factor) = i32::try_from(c as i64)
                    {
                        equivs.push((class, ENode::MulImm(var, factor)));
                    }
                    // x - (x << shift) = x * (1 - 2^shift) modulo 2^64.
                    // Both ADD and SUB work at shift 63. Keep both choices.
                    let scale = 1u64.wrapping_sub(c);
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
                    // Check `c == (2^k + 1)` -> `AddShiftedLeft(var, var, k)` (3, 5, 9, ...)
                    // and `c == (2^k + 1) * 2^s` -> `ShlImm(AddShiftedLeft(var, var, k), s)`.
                    let s = c.trailing_zeros() as u8;
                    let odd = c >> s;
                    if let Some(delta) = odd.checked_sub(1)
                        && delta.is_power_of_two()
                    {
                        let k = delta.trailing_zeros() as u8;
                        if k >= 1 && k <= caps.max_add_shifted_left {
                            if s == 0 {
                                equivs.push((
                                    class,
                                    ENode::AddShiftedLeft {
                                        base: var,
                                        index: var,
                                        shift: k,
                                    },
                                ));
                            } else if s <= 63 && caps.can_introduce_shift_or_mask {
                                let scaled = eg.add(ENode::AddShiftedLeft {
                                    base: var,
                                    index: var,
                                    shift: k,
                                });
                                equivs.push((class, ENode::ShlImm(scaled, s)));
                            }
                        }
                    }
                }
            }
        }

        // Strength-reduce wrapping immediate multiplies by 0, 1, or positive
        // powers of two so pre-existing MulImm nodes also lower to 1-cycle shifts.
        ENode::MulImm(source, immediate) => {
            if immediate == 0 {
                equivs.push((class, ENode::Const(0)));
            } else if immediate == 1 {
                unions.push((class, source));
            } else if immediate > 1 && (immediate as u32).is_power_of_two() {
                let shift = immediate.trailing_zeros() as u8;
                if caps.can_introduce_shift_or_mask {
                    equivs.push((class, ENode::ShlImm(source, shift)));
                }
            }
        }
        ENode::AddImm(a, off) => {
            if off == 0 {
                unions.push((class, a));
            } else if let Some(ca) = eg.const_val(a) {
                equivs.push((class, ENode::Const(ca.wrapping_add(off as i64 as u64))));
            } else if caps.has_add_imm {
                for &child_nid in eg.class_nodes(a) {
                    #[allow(clippy::wildcard_enum_match_arm)]
                    // Fold nested immediate add/sub chains; other operands stay unchanged.
                    match eg.node(child_nid) {
                        ENode::AddImm(inner, c1) => {
                            if let Some(sum) = c1.checked_add(off)
                                && caps.admits_add(sum)
                            {
                                equivs.push((class, ENode::AddImm(inner, sum)));
                            }
                        }
                        ENode::SubImm(inner, c1) => {
                            if let Ok(diff) = i32::try_from(i64::from(off) - i64::from(c1))
                                && caps.admits_add(diff)
                            {
                                equivs.push((class, ENode::AddImm(inner, diff)));
                            }
                        }
                        _ => {}
                    }
                }
            }
        }

        ENode::SubImm(a, imm) => {
            if imm == 0 {
                unions.push((class, a));
            } else if let Some(ca) = eg.const_val(a) {
                equivs.push((class, ENode::Const(ca.wrapping_sub(u64::from(imm)))));
            } else {
                for &child_nid in eg.class_nodes(a) {
                    #[allow(clippy::wildcard_enum_match_arm)]
                    // Fold nested immediate sub/add chains; other operands stay unchanged.
                    match eg.node(child_nid) {
                        ENode::SubImm(inner, c1) => {
                            let total = u64::from(c1) + u64::from(imm);
                            if caps.admits_subtract(total) {
                                equivs.push((class, ENode::SubImm(inner, total as u32)));
                            } else if let Ok(neg) = i32::try_from(-(total as i64))
                                && caps.admits_add(neg)
                            {
                                equivs.push((class, ENode::AddImm(inner, neg)));
                            }
                        }
                        ENode::AddImm(inner, c1) if caps.has_add_imm => {
                            if let Ok(diff) = i32::try_from(i64::from(c1) - i64::from(imm))
                                && caps.admits_add(diff)
                            {
                                equivs.push((class, ENode::AddImm(inner, diff)));
                            }
                        }
                        _ => {}
                    }
                }
            }
        }

        ENode::AddShiftedLeft { base, index, shift } => {
            if let (Some(cb), Some(ci)) = (eg.const_val(base), eg.const_val(index)) {
                equivs.push((
                    class,
                    ENode::Const(cb.wrapping_add(ci.wrapping_shl(u32::from(shift)))),
                ));
            } else if let Some(value) = eg.const_val(index) {
                let displacement = value.wrapping_shl(u32::from(shift));
                if displacement == 0 {
                    unions.push((class, base));
                } else {
                    add_offset_alternatives(class, base, displacement, caps, equivs);
                }
            } else if eg.const_val(base) == Some(0) && caps.can_introduce_shift_or_mask {
                equivs.push((class, ENode::ShlImm(index, shift)));
            } else {
                for &child in eg.class_nodes(index) {
                    if let ENode::ShlImm(original, inner) = eg.node(child)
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
            op,
            dir,
            lhs,
            rhs,
            shift,
        } => {
            if let (Some(cl), Some(cr)) = (eg.const_val(lhs), eg.const_val(rhs)) {
                let shifted = match dir {
                    ShiftDirection::Left => cr.wrapping_shl(u32::from(shift)),
                    ShiftDirection::RightUnsigned => cr.wrapping_shr(u32::from(shift)),
                    ShiftDirection::RightSigned => {
                        ((cr as i64).wrapping_shr(u32::from(shift))) as u64
                    }
                };
                let folded = match op {
                    ShiftedAluOp::Add => cl.wrapping_add(shifted),
                    ShiftedAluOp::Subtract => cl.wrapping_sub(shifted),
                    ShiftedAluOp::BitwiseAnd => cl & shifted,
                    ShiftedAluOp::BitwiseOr => cl | shifted,
                    ShiftedAluOp::BitwiseXor => cl ^ shifted,
                };
                equivs.push((class, ENode::Const(folded)));
            } else if eg.const_val(rhs) == Some(0) {
                match op {
                    ShiftedAluOp::Add
                    | ShiftedAluOp::Subtract
                    | ShiftedAluOp::BitwiseOr
                    | ShiftedAluOp::BitwiseXor => unions.push((class, lhs)),
                    ShiftedAluOp::BitwiseAnd => equivs.push((class, ENode::Const(0))),
                }
            } else if eg.const_val(lhs) == Some(0) && caps.can_introduce_shift_or_mask {
                match op {
                    ShiftedAluOp::Add | ShiftedAluOp::BitwiseOr | ShiftedAluOp::BitwiseXor => {
                        let shifted_node = match dir {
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
            if let (Some(cl), Some(cr), Some(ca)) =
                (eg.const_val(lhs), eg.const_val(rhs), eg.const_val(addend))
            {
                equivs.push((class, ENode::Const(ca.wrapping_add(cl.wrapping_mul(cr)))));
                return;
            }
            // Strength-reduce `addend + var * 2^k` -> `AddShiftedLeft(addend, var, k)`!
            let pairs = [(lhs, rhs), (rhs, lhs)];
            let active = if lhs == rhs { &pairs[..1] } else { &pairs[..] };
            for &(var, c_class) in active {
                if let Some(c) = eg.const_val(c_class) {
                    if c == 0 {
                        unions.push((class, addend));
                    } else if c == 1 {
                        equivs.push((class, ENode::Add(addend, var)));
                    } else if c.is_power_of_two() {
                        let k = c.trailing_zeros() as u8;
                        if k >= 1 && k <= caps.max_add_shifted_left {
                            equivs.push((
                                class,
                                ENode::AddShiftedLeft {
                                    base: addend,
                                    index: var,
                                    shift: k,
                                },
                            ));
                        }
                    }
                }
            }
        }

        ENode::ShlImm(a, c2) => {
            if let Some(ca) = eg.const_val(a) {
                equivs.push((class, ENode::Const(ca.wrapping_shl(u32::from(c2)))));
                return;
            }
            // x86 shifts are destructive; a doubled address (`lea [a + a]`) can
            // avoid the input copy for shift 1 without paying 3-cycle IMUL latency.
            if caps.architecture == target::Architecture::X86_64
                && c2 == 1
                && caps.max_add_shifted_left != 0
            {
                equivs.push((class, ENode::Add(a, a)));
            }
            for &child_nid in eg.class_nodes(a) {
                if let ENode::ShlImm(inner, inner_count @ 0..=63) = eg.node(child_nid) {
                    let sum = u16::from(inner_count) + u16::from(c2);
                    if sum >= 64 {
                        equivs.push((class, ENode::Const(0)));
                    } else if caps.can_introduce_shift_or_mask {
                        equivs.push((class, ENode::ShlImm(inner, sum as u8)));
                    }
                }
            }
        }

        ENode::ShrUImm(a, c2) => {
            if let Some(ca) = eg.const_val(a) {
                equivs.push((class, ENode::Const(ca.wrapping_shr(u32::from(c2)))));
                return;
            }
            for &child_nid in eg.class_nodes(a) {
                if let ENode::ShlImm(source, left @ (32 | 48 | 56)) = eg.node(child_nid)
                    && left == c2
                {
                    equivs.push((class, ENode::Zext(source, 64 - left)));
                }
                if let ENode::ShrUImm(inner, inner_count @ 0..=63) = eg.node(child_nid) {
                    let sum = u16::from(inner_count) + u16::from(c2);
                    if sum >= 64 {
                        equivs.push((class, ENode::Const(0)));
                    } else if caps.can_introduce_shift_or_mask {
                        equivs.push((class, ENode::ShrUImm(inner, sum as u8)));
                    }
                }
            }
        }

        ENode::ShrSImm(a, c2) => {
            if let Some(ca) = eg.const_val(a) {
                equivs.push((
                    class,
                    ENode::Const(((ca as i64).wrapping_shr(u32::from(c2))) as u64),
                ));
                return;
            }
            // ProvedValueRanges rule: if `0 <= a <= i64::MAX`, sign bit is 0 so
            // arithmetic right shift equals logical right shift!
            if let Some(range) = eg.value_range(a)
                && range.min >= 0
                && range.max <= i128::from(i64::MAX)
                && caps.can_introduce_shift_or_mask
            {
                equivs.push((class, ENode::ShrUImm(a, c2)));
            }
            for &child_nid in eg.class_nodes(a) {
                if let ENode::ShlImm(source, left @ (32 | 48 | 56)) = eg.node(child_nid)
                    && left == c2
                {
                    equivs.push((class, ENode::Sext(source, 64 - left)));
                }
                if let ENode::ShrSImm(inner, inner_count @ 0..=63) = eg.node(child_nid)
                    && caps.can_introduce_shift_or_mask
                {
                    let sum = (u16::from(inner_count) + u16::from(c2)).min(63) as u8;
                    equivs.push((class, ENode::ShrSImm(inner, sum)));
                }
            }
        }

        ENode::And(a, b) => {
            if let (Some(ca), Some(cb)) = (eg.const_val(a), eg.const_val(b)) {
                equivs.push((class, ENode::Const(ca & cb)));
                return;
            }
            if a == b {
                unions.push((class, a));
                return;
            }
            for (var, c_class) in [(a, b), (b, a)] {
                if let Some(c) = eg.const_val(c_class) {
                    if c == 0 {
                        equivs.push((class, ENode::Const(0)));
                    } else if c == u64::MAX {
                        unions.push((class, var));
                    } else {
                        if let Some(next) = c.checked_add(1)
                            && next.is_power_of_two()
                        {
                            let w = next.trailing_zeros() as u8;
                            // Zero-extension preserves flags even where an AND
                            // would clobber them. The x86-64 mask immediate also
                            // sign-extends, so it cannot express a low 32-bit mask.
                            if super::egraph::valid_extension_width(w) {
                                equivs.push((class, ENode::Zext(var, w)));
                            }
                            if (1..=63).contains(&w) && caps.can_introduce_shift_or_mask {
                                equivs.push((class, ENode::AndMask(var, w)));
                            }
                        }
                        // Redundant double mask: `(x & C1) & C2 -> x & (C1 & C2)`.
                        operand_scratch.clear();
                        operand_scratch.extend_from_slice(eg.class_nodes(var));
                        for &child_nid in &*operand_scratch {
                            let child = eg.node(child_nid);
                            let inner_masked = if let ENode::And(x, y) = child {
                                if let Some(c1) = eg.const_val(y) {
                                    Some((x, c1))
                                } else {
                                    eg.const_val(x).map(|c1| (y, c1))
                                }
                            } else if let ENode::AndMask(x, w) | ENode::Zext(x, w) = child
                                && child.valid_projection_width()
                            {
                                Some((x, u64::MAX >> (64 - w)))
                            } else {
                                None
                            };
                            if let Some((inner_x, c1)) = inner_masked {
                                let combined = c1 & c;
                                if combined == 0 {
                                    equivs.push((class, ENode::Const(0)));
                                } else if combined == c1 {
                                    unions.push((class, var));
                                } else {
                                    let combined_const = eg.add(ENode::Const(combined));
                                    equivs.push((class, ENode::And(inner_x, combined_const)));
                                }
                            }
                        }
                    }
                }
            }
            if caps.has_shifted_alu {
                add_shifted_bitwise_rewrites(eg, class, ShiftedAluOp::BitwiseAnd, a, b, equivs);
            }
        }

        ENode::Or(a, b) => {
            if let (Some(ca), Some(cb)) = (eg.const_val(a), eg.const_val(b)) {
                equivs.push((class, ENode::Const(ca | cb)));
                return;
            }
            if a == b {
                unions.push((class, a));
                return;
            }
            if eg.const_val(a) == Some(0) {
                unions.push((class, b));
            }
            if eg.const_val(b) == Some(0) {
                unions.push((class, a));
            }
            if eg.const_val(a) == Some(u64::MAX) || eg.const_val(b) == Some(u64::MAX) {
                equivs.push((class, ENode::Const(u64::MAX)));
            }
            // Associative constant fold: `(x | C1) | C2 -> x | (C1 | C2)`.
            for (var, c_class) in [(a, b), (b, a)] {
                if let Some(c2) = eg.const_val(c_class)
                    && c2 != 0
                    && c2 != u64::MAX
                {
                    operand_scratch.clear();
                    operand_scratch.extend_from_slice(eg.class_nodes(var));
                    for &child_nid in &*operand_scratch {
                        if let ENode::Or(x, y) = eg.node(child_nid) {
                            let inner_or = if let Some(c1) = eg.const_val(y) {
                                Some((x, c1))
                            } else {
                                eg.const_val(x).map(|c1| (y, c1))
                            };
                            if let Some((inner_x, c1)) = inner_or {
                                let combined = c1 | c2;
                                if combined == u64::MAX {
                                    equivs.push((class, ENode::Const(u64::MAX)));
                                } else if combined == c1 {
                                    unions.push((class, var));
                                } else {
                                    let combined_const = eg.add(ENode::Const(combined));
                                    equivs.push((class, ENode::Or(inner_x, combined_const)));
                                }
                            }
                        }
                    }
                }
            }
            if caps.has_shifted_alu {
                add_shifted_bitwise_rewrites(eg, class, ShiftedAluOp::BitwiseOr, a, b, equivs);
            }
        }

        ENode::Xor(a, b) => {
            if let (Some(ca), Some(cb)) = (eg.const_val(a), eg.const_val(b)) {
                equivs.push((class, ENode::Const(ca ^ cb)));
                return;
            }
            if a == b {
                equivs.push((class, ENode::Const(0)));
                return;
            }
            for (source, mask) in [(a, b), (b, a)] {
                match eg.const_val(mask) {
                    Some(0) => unions.push((class, source)),
                    Some(u64::MAX) => equivs.push((class, ENode::Not(source))),
                    Some(c2) => {
                        // Associative constant fold: `(x ^ C1) ^ C2 -> x ^ (C1 ^ C2)`.
                        operand_scratch.clear();
                        operand_scratch.extend_from_slice(eg.class_nodes(source));
                        for &child_nid in &*operand_scratch {
                            if let ENode::Xor(x, y) = eg.node(child_nid) {
                                let inner_xor = if let Some(c1) = eg.const_val(y) {
                                    Some((x, c1))
                                } else {
                                    eg.const_val(x).map(|c1| (y, c1))
                                };
                                if let Some((inner_x, c1)) = inner_xor {
                                    let combined = c1 ^ c2;
                                    if combined == 0 {
                                        unions.push((class, inner_x));
                                    } else {
                                        let combined_const = eg.add(ENode::Const(combined));
                                        equivs.push((class, ENode::Xor(inner_x, combined_const)));
                                    }
                                }
                            }
                        }
                    }
                    None => {}
                }
            }
            if caps.has_shifted_alu {
                add_shifted_bitwise_rewrites(eg, class, ShiftedAluOp::BitwiseXor, a, b, equivs);
            }
        }

        ENode::Not(a) => {
            if let Some(ca) = eg.const_val(a) {
                equivs.push((class, ENode::Const(!ca)));
                return;
            }
            // Double negation: `~(~x) == x`
            for &child_nid in eg.class_nodes(a) {
                if let ENode::Not(inner) = eg.node(child_nid) {
                    unions.push((class, inner));
                }
            }
        }

        ENode::ExtractBits(input, shift, width) => {
            if super::egraph::valid_extract(shift, width)
                && let Some(value) = eg.const_val(input)
            {
                equivs.push((
                    class,
                    ENode::Const((value >> shift) & (u64::MAX >> (64 - width))),
                ));
            }
        }
        ENode::AndMask(a, bits) | ENode::Zext(a, bits) => {
            if let Some(ca) = eg.const_val(a) {
                let mask = u64::MAX >> (64 - bits);
                equivs.push((class, ENode::Const(ca & mask)));
                return;
            }
            // Only bits within the original word survive the projection.
            // For a signed shift the mask must discard all sign fill.
            // Keep the shift available to any other live users.
            if caps.architecture == target::Architecture::Aarch64
                && caps.can_introduce_shift_or_mask
            {
                for &child in eg.class_nodes(a) {
                    if let ENode::ShrUImm(input, shift) | ENode::ShrSImm(input, shift) =
                        eg.node(child)
                        && super::egraph::valid_extract(shift, bits)
                    {
                        equivs.push((class, ENode::ExtractBits(input, shift, bits)));
                    }
                }
            }
            // An incoming immediate mask can also be a zero-extension.
            if matches!(node, ENode::AndMask(..)) && super::egraph::valid_extension_width(bits) {
                equivs.push((class, ENode::Zext(a, bits)));
            }
            bypass_inner_extension(
                eg,
                class,
                a,
                bits,
                if matches!(node, ENode::Zext(..)) {
                    ENode::Zext
                } else {
                    ENode::AndMask
                },
                equivs,
            );
            // If the value already fits, either operation is redundant.
            if let Some(range) = eg.value_range(a)
                && let Some(ubits) = range.unsigned_bit_width()
                && ubits <= bits
            {
                unions.push((class, a));
            }
        }

        ENode::Sext(a, bits) => {
            if let Some(ca) = eg.const_val(a) {
                let shift = 64 - u32::from(bits);
                let val = (((ca << shift) as i64) >> shift) as u64;
                equivs.push((class, ENode::Const(val)));
                return;
            }
            bypass_inner_extension(eg, class, a, bits, ENode::Sext, equivs);
            // ProvedValueRanges rule: if `signed_bit_width(a) <= bits`, sign-extension is a no-op!
            if let Some(range) = eg.value_range(a)
                && let Some(sbits) = range.signed_bit_width()
                && sbits <= bits
            {
                unions.push((class, a));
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
                match (eg.const_val(true_val), eg.const_val(false_val)) {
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
                    _ => {}
                }
            }
            if caps.has_select_transform {
                use selected_instructions::SelectArmTransform;
                for (cond, plain, arm) in [
                    (cond, true_val, false_val),
                    (cond.invert(), false_val, true_val),
                ] {
                    for &id in eg.class_nodes(arm) {
                        // Only these scalar producers fit the transformed arm.
                        #[allow(clippy::wildcard_enum_match_arm)]
                        let (transform, input) = match eg.node(id) {
                            ENode::AddImm(x, 1) => (SelectArmTransform::Increment, x),
                            ENode::Add(x, one) if eg.const_val(one) == Some(1) => {
                                (SelectArmTransform::Increment, x)
                            }
                            ENode::Add(one, x) if eg.const_val(one) == Some(1) => {
                                (SelectArmTransform::Increment, x)
                            }
                            ENode::Not(x) => (SelectArmTransform::Invert, x),
                            ENode::Sub(zero, x) if eg.const_val(zero) == Some(0) => {
                                (SelectArmTransform::Negate, x)
                            }
                            _ => continue,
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

        ENode::ExternalVec(_) | ENode::VecZero => {}

        ENode::VecAddI16x8(a, b) => {
            if eg.is_vec_zero(a) {
                unions.push((class, b));
            }
            if eg.is_vec_zero(b) {
                unions.push((class, a));
            }
            if caps.has_vec_mul_add_i16x8 {
                let pairs = [(a, b), (b, a)];
                let active = if a == b { &pairs[..1] } else { &pairs[..] };
                for &(other, operand) in active {
                    for &child_nid in eg.class_nodes(operand) {
                        if let ENode::VecMulI16x8(ml, mr) = eg.node(child_nid) {
                            equivs.push((
                                class,
                                ENode::VecMulAddI16x8 {
                                    lhs: ml,
                                    rhs: mr,
                                    addend: other,
                                },
                            ));
                        }
                    }
                }
            }
        }

        ENode::VecSubI16x8(a, b) => {
            if a == b && caps.has_vec_zero {
                equivs.push((class, ENode::VecZero));
                return;
            }
            if eg.is_vec_zero(b) {
                unions.push((class, a));
            }
            if caps.has_vec_mul_add_i16x8 {
                for &child_nid in eg.class_nodes(b) {
                    if let ENode::VecMulI16x8(ml, mr) = eg.node(child_nid) {
                        equivs.push((
                            class,
                            ENode::VecMulSubI16x8 {
                                lhs: ml,
                                rhs: mr,
                                minuend: a,
                            },
                        ));
                    }
                }
            }
        }

        ENode::VecMulI16x8(a, b) => {
            if (eg.is_vec_zero(a) || eg.is_vec_zero(b)) && caps.has_vec_zero {
                equivs.push((class, ENode::VecZero));
            }
        }

        ENode::VecMulAddI16x8 { lhs, rhs, addend } => {
            if eg.is_vec_zero(lhs) || eg.is_vec_zero(rhs) {
                unions.push((class, addend));
            } else if caps.architecture == target::Architecture::Aarch64 {
                // Promotion may already have fused these wrapping lanes.
                // Let a late accumulator overlap with the product instead.
                // Hash-consing admits one product per operand pair, and
                // extraction checks both split rows against the target.
                let product = eg.add(ENode::VecMulI16x8(lhs, rhs));
                equivs.push((class, ENode::VecAddI16x8(product, addend)));
            }
        }

        ENode::VecMulSubI16x8 { lhs, rhs, minuend } => {
            if eg.is_vec_zero(lhs) || eg.is_vec_zero(rhs) {
                unions.push((class, minuend));
            } else if caps.architecture == target::Architecture::Aarch64 {
                let product = eg.add(ENode::VecMulI16x8(lhs, rhs));
                equivs.push((class, ENode::VecSubI16x8(minuend, product)));
            }
        }

        ENode::VecSraI16x8(a, _) => {
            if eg.is_vec_zero(a) && caps.has_vec_zero {
                equivs.push((class, ENode::VecZero));
            }
        }

        ENode::VecNarrowI16x8ToU8x8Sat(a) => {
            if eg.is_vec_zero(a) && caps.has_vec_zero {
                equivs.push((class, ENode::VecZero));
                return;
            }
            if caps.has_vec_sra_narrow_u8x8 {
                for &child_nid in eg.class_nodes(a) {
                    if let ENode::VecSraI16x8(src, count) = eg.node(child_nid)
                        && (1..=8).contains(&count)
                    {
                        equivs.push((class, ENode::VecSraNarrowI16x8ToU8x8Sat(src, count)));
                    }
                }
            }
        }

        ENode::VecSraNarrowI16x8ToU8x8Sat(a, _) => {
            if eg.is_vec_zero(a) && caps.has_vec_zero {
                equivs.push((class, ENode::VecZero));
            }
        }

        ENode::VecAddU32x4(a, b) => {
            if eg.is_vec_zero(a) {
                unions.push((class, b));
            }
            if eg.is_vec_zero(b) {
                unions.push((class, a));
            }
            if caps.has_vec_mul_add_i32x4 {
                let pairs = [(a, b), (b, a)];
                let active = if a == b { &pairs[..1] } else { &pairs[..] };
                for &(other, operand) in active {
                    for &child_nid in eg.class_nodes(operand) {
                        if let ENode::VecMulI32x4(ml, mr) = eg.node(child_nid) {
                            equivs.push((
                                class,
                                ENode::VecMulAddI32x4 {
                                    lhs: ml,
                                    rhs: mr,
                                    addend: other,
                                },
                            ));
                        }
                    }
                }
            }
        }

        ENode::VecSubI32x4(a, b) => {
            if a == b && caps.has_vec_zero {
                equivs.push((class, ENode::VecZero));
                return;
            }
            if eg.is_vec_zero(b) {
                unions.push((class, a));
            }
        }

        ENode::VecMulI32x4(a, b) => {
            if (eg.is_vec_zero(a) || eg.is_vec_zero(b)) && caps.has_vec_zero {
                equivs.push((class, ENode::VecZero));
            }
        }

        ENode::VecMulAddI32x4 { lhs, rhs, addend } => {
            if eg.is_vec_zero(lhs) || eg.is_vec_zero(rhs) {
                unions.push((class, addend));
            } else if caps.architecture == target::Architecture::Aarch64 {
                let product = eg.add(ENode::VecMulI32x4(lhs, rhs));
                equivs.push((class, ENode::VecAddU32x4(product, addend)));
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

        ENode::VecXorU64x2(a, b) | ENode::VecXorU32x4(a, b) => {
            if a == b && caps.has_vec_zero {
                equivs.push((class, ENode::VecZero));
                return;
            }
            if eg.is_vec_zero(a) {
                unions.push((class, b));
            }
            if eg.is_vec_zero(b) {
                unions.push((class, a));
            }
        }

        ENode::VecAndU32x4(a, b) | ENode::VecAndI16x8(a, b) => {
            if a == b {
                unions.push((class, a));
                return;
            }
            if (eg.is_vec_zero(a) || eg.is_vec_zero(b)) && caps.has_vec_zero {
                equivs.push((class, ENode::VecZero));
            }
        }

        ENode::VecOrU32x4(a, b) => {
            if a == b {
                unions.push((class, a));
                return;
            }
            if eg.is_vec_zero(a) {
                unions.push((class, b));
            }
            if eg.is_vec_zero(b) {
                unions.push((class, a));
            }
        }

        ENode::VecWidenU8x8ToI16x8(a)
        | ENode::VecWidenLowI16x8ToI32x4(a)
        | ENode::VecWidenHighI16x8ToI32x4(a)
        | ENode::VecSraI32x4(a, _) => {
            if eg.is_vec_zero(a) && caps.has_vec_zero {
                equivs.push((class, ENode::VecZero));
            }
        }

        ENode::VecSatAddI16x8(a, b) => {
            if eg.is_vec_zero(a) {
                unions.push((class, b));
            }
            if eg.is_vec_zero(b) {
                unions.push((class, a));
            }
            // Range-proven non-overflowing saturating add -> exact `VecAddI16x8`.
            // Both operands must already lie in signed `i16`; otherwise an unsigned
            // value such as `40_000` (`-25_536i16`) plus `-10_000` sums to `30_000`
            // mathematically while hardware saturating add clamps to `-32_768`.
            if caps.has_vec_add_i16x8
                && let (Some(ra), Some(rb)) = (
                    eg.value_range_for_lane(a, VectorLaneWidth::Lane16),
                    eg.value_range_for_lane(b, VectorLaneWidth::Lane16),
                )
                && fits_in_i16(ra)
                && fits_in_i16(rb)
                && let (Some(lo), Some(hi)) =
                    (ra.min.checked_add(rb.min), ra.max.checked_add(rb.max))
                && lo >= i128::from(i16::MIN)
                && hi <= i128::from(i16::MAX)
            {
                equivs.push((class, ENode::VecAddI16x8(a, b)));
            }
        }

        ENode::VecSatSubI16x8(a, b) => {
            if a == b && caps.has_vec_zero {
                equivs.push((class, ENode::VecZero));
                return;
            }
            if eg.is_vec_zero(b) {
                unions.push((class, a));
            }
            // Range-proven non-overflowing saturating sub -> exact `VecSubI16x8`.
            // Both operands must already lie in signed `i16`.
            if caps.has_vec_sub_i16x8
                && let (Some(ra), Some(rb)) = (
                    eg.value_range_for_lane(a, VectorLaneWidth::Lane16),
                    eg.value_range_for_lane(b, VectorLaneWidth::Lane16),
                )
                && fits_in_i16(ra)
                && fits_in_i16(rb)
                && let (Some(lo), Some(hi)) =
                    (ra.min.checked_sub(rb.max), ra.max.checked_sub(rb.min))
                && lo >= i128::from(i16::MIN)
                && hi <= i128::from(i16::MAX)
            {
                equivs.push((class, ENode::VecSubI16x8(a, b)));
            }
        }

        ENode::VecPackI32x4PairToI16x8Sat(lo, hi) => {
            if eg.is_vec_zero(lo) && eg.is_vec_zero(hi) && caps.has_vec_zero {
                equivs.push((class, ENode::VecZero));
                return;
            }
            // Identity round-trip: `Pack(WidenLow(x), WidenHigh(x)) == x`.
            if let Some(x) = match_widen_pair(eg, lo, hi) {
                unions.push((class, x));
                return;
            }
            // Range-proven SIMD width narrowing (`i32x4` pair -> `i16x8` 2x lane throughput):
            // Only fires when `ProvedValueRanges` / interval transfer proves BOTH halves
            // stay strictly inside `[-32768, 32767]` so 16-bit arithmetic cannot overflow
            // and produces bit-for-bit identical lanes to saturating 32-bit pack.
            if !class_fits_in_i16(eg, lo) || !class_fits_in_i16(eg, hi) {
                return;
            }
            operand_scratch.clear();
            operand_scratch.extend_from_slice(eg.class_nodes(lo));
            other_scratch.clear();
            other_scratch.extend_from_slice(eg.class_nodes(hi));
            for &l_nid in &*operand_scratch {
                let l_node = eg.node(l_nid);
                for &h_nid in &*other_scratch {
                    let h_node = eg.node(h_nid);
                    // Only matching i32x4 arithmetic pairs narrow to 2x-throughput i16x8.
                    match (l_node, h_node) {
                        (ENode::VecAddU32x4(la, lb), ENode::VecAddU32x4(ha, hb))
                            if caps.has_vec_add_i16x8 =>
                        {
                            if let Some((a16, b16)) =
                                resolve_commutative_narrow_pair(eg, la, lb, ha, hb, caps)
                            {
                                equivs.push((class, ENode::VecAddI16x8(a16, b16)));
                            }
                        }
                        (ENode::VecSubI32x4(la, lb), ENode::VecSubI32x4(ha, hb))
                            if caps.has_vec_sub_i16x8 =>
                        {
                            if let (Some(a16), Some(b16)) = (
                                resolve_narrow_i16x8_operand(eg, la, ha, caps),
                                resolve_narrow_i16x8_operand(eg, lb, hb, caps),
                            ) {
                                equivs.push((class, ENode::VecSubI16x8(a16, b16)));
                            }
                        }
                        (ENode::VecMulI32x4(la, lb), ENode::VecMulI32x4(ha, hb))
                            if caps.has_vec_mul_i16x8 =>
                        {
                            if let Some((a16, b16)) =
                                resolve_commutative_narrow_pair(eg, la, lb, ha, hb, caps)
                            {
                                equivs.push((class, ENode::VecMulI16x8(a16, b16)));
                            }
                        }
                        (
                            ENode::VecMulAddI32x4 {
                                lhs: la,
                                rhs: lb,
                                addend: lc,
                            },
                            ENode::VecMulAddI32x4 {
                                lhs: ha,
                                rhs: hb,
                                addend: hc,
                            },
                        ) if caps.has_vec_mul_add_i16x8 => {
                            if let (Some((a16, b16)), Some(c16)) = (
                                resolve_commutative_narrow_pair(eg, la, lb, ha, hb, caps),
                                resolve_narrow_i16x8_operand(eg, lc, hc, caps),
                            ) {
                                equivs.push((
                                    class,
                                    ENode::VecMulAddI16x8 {
                                        lhs: a16,
                                        rhs: b16,
                                        addend: c16,
                                    },
                                ));
                            }
                        }
                        (ENode::VecSraI32x4(la, k1), ENode::VecSraI32x4(ha, k2))
                            if k1 == k2 && (1..=15).contains(&k1) && caps.has_vec_sra_i16x8 =>
                        {
                            if let Some(a16) = resolve_narrow_i16x8_operand(eg, la, ha, caps) {
                                equivs.push((class, ENode::VecSraI16x8(a16, k1)));
                            }
                        }
                        _ => {}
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
fn class_fits_in_i16(eg: &AeGraph, class: EClassId) -> bool {
    eg.value_range_for_lane(class, VectorLaneWidth::Lane32)
        .is_some_and(fits_in_i16)
}

/// Returns `Some(x)` iff `lo` contains `VecWidenLowI16x8ToI32x4(x)` and `hi`
/// contains `VecWidenHighI16x8ToI32x4(x)` for the same canonical `i16x8` class `x`.
fn match_widen_pair(eg: &AeGraph, lo: EClassId, hi: EClassId) -> Option<EClassId> {
    for &l_nid in eg.class_nodes(lo) {
        if let ENode::VecWidenLowI16x8ToI32x4(lx) = eg.node(l_nid) {
            let lx_canon = eg.find_const(lx);
            for &h_nid in eg.class_nodes(hi) {
                if let ENode::VecWidenHighI16x8ToI32x4(hx) = eg.node(h_nid)
                    && eg.find_const(hx) == lx_canon
                {
                    return Some(lx_canon);
                }
            }
        }
    }
    None
}

/// Resolves an `(lo_i32x4, hi_i32x4)` operand pair into an equivalent `i16x8`
/// e-class when both halves are proved to fit in signed `i16`.
fn resolve_narrow_i16x8_operand(
    eg: &mut AeGraph,
    lo: EClassId,
    hi: EClassId,
    caps: TargetRewriteCaps,
) -> Option<EClassId> {
    if eg.is_vec_zero(lo) && eg.is_vec_zero(hi) && caps.has_vec_zero {
        return Some(eg.add(ENode::VecZero));
    }
    if let Some(x) = match_widen_pair(eg, lo, hi) {
        return Some(x);
    }
    if caps.has_vec_pack_i32x4_to_i16x8 && class_fits_in_i16(eg, lo) && class_fits_in_i16(eg, hi) {
        return Some(eg.add(ENode::VecPackI32x4PairToI16x8Sat(lo, hi)));
    }
    None
}

/// Resolves commutative `(la, lb)` + `(ha, hb)` pairs, trying both direct and
/// swapped operand alignments so canonical e-class ordering never blocks narrowing.
fn resolve_commutative_narrow_pair(
    eg: &mut AeGraph,
    la: EClassId,
    lb: EClassId,
    ha: EClassId,
    hb: EClassId,
    caps: TargetRewriteCaps,
) -> Option<(EClassId, EClassId)> {
    // Prefer direct widen-pair match first to avoid synthesizing intermediate packs.
    if let (Some(a16), Some(b16)) = (match_widen_pair(eg, la, ha), match_widen_pair(eg, lb, hb)) {
        return Some((a16, b16));
    }
    if let (Some(a16), Some(b16)) = (match_widen_pair(eg, la, hb), match_widen_pair(eg, lb, ha)) {
        return Some((a16, b16));
    }
    if let (Some(a16), Some(b16)) = (
        resolve_narrow_i16x8_operand(eg, la, ha, caps),
        resolve_narrow_i16x8_operand(eg, lb, hb, caps),
    ) {
        return Some((a16, b16));
    }
    if let (Some(a16), Some(b16)) = (
        resolve_narrow_i16x8_operand(eg, la, hb, caps),
        resolve_narrow_i16x8_operand(eg, lb, ha, caps),
    ) {
        return Some((a16, b16));
    }
    None
}

fn add_shifted_bitwise_rewrites(
    eg: &AeGraph,
    class: EClassId,
    op: ShiftedAluOp,
    a: EClassId,
    b: EClassId,
    equivs: &mut Vec<(EClassId, ENode)>,
) {
    let pairs = [(a, b), (b, a)];
    let active = if a == b { &pairs[..1] } else { &pairs[..] };
    for &(lhs, operand) in active {
        for &child_nid in eg.class_nodes(operand) {
            #[allow(clippy::wildcard_enum_match_arm)]
            // Only immediate shifts fuse into AArch64 bitwise ShiftedAluI64.
            let shifted = match eg.node(child_nid) {
                ENode::ShlImm(rhs, k) => Some((ShiftDirection::Left, rhs, k)),
                ENode::ShrUImm(rhs, k) => Some((ShiftDirection::RightUnsigned, rhs, k)),
                ENode::ShrSImm(rhs, k) => Some((ShiftDirection::RightSigned, rhs, k)),
                _ => None,
            };
            if let Some((dir, rhs, k)) = shifted
                && (1..=63).contains(&k)
            {
                equivs.push((
                    class,
                    ENode::ShiftedAlu {
                        op,
                        dir,
                        lhs,
                        rhs,
                        shift: k,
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
                    let mut alternatives = Vec::new();
                    let mut unions = Vec::new();
                    collect_node_rewrites(
                        &mut graph,
                        class,
                        node,
                        caps,
                        &mut Vec::new(),
                        &mut Vec::new(),
                        &mut alternatives,
                        &mut unions,
                    );
                    if expected.is_none() {
                        assert!(unions.is_empty(), "{node:?} at width {width}");
                    }
                    assert_eq!(
                        alternatives,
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
                let mut equivalents = Vec::new();
                let mut unions = Vec::new();
                for outer_count in 0..=u8::MAX {
                    let node = shift(inner, outer_count);
                    let class = graph.add(node);
                    equivalents.clear();
                    collect_node_rewrites(
                        &mut graph,
                        class,
                        node,
                        caps,
                        &mut Vec::new(),
                        &mut Vec::new(),
                        &mut equivalents,
                        &mut unions,
                    );
                    assert!(unions.is_empty(), "{node:?}, inner {inner_count}");
                    if inner_count >= 64 || outer_count >= 64 {
                        assert!(
                            equivalents.is_empty(),
                            "{node:?}, inner {inner_count}: {equivalents:?}"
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
                        equivalents,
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
                let mut equivalents = Vec::new();
                let mut unions = Vec::new();
                collect_node_rewrites(
                    &mut graph,
                    class,
                    node,
                    caps,
                    &mut Vec::new(),
                    &mut Vec::new(),
                    &mut equivalents,
                    &mut unions,
                );
                assert!(unions.is_empty(), "{node:?}");
                if let Some(value) = expected {
                    assert_eq!(equivalents, [(class, ENode::Const(value))], "{node:?}");
                } else {
                    assert!(equivalents.is_empty(), "{node:?} produced {equivalents:?}");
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
                    .map(|(op, &vreg)| selected_instructions::SelectedOperand {
                        operand: op.operand,
                        virtual_register: vreg,
                        class: op.class,
                        access: op.access,
                        early_clobber: op.early_clobber,
                        fixed_view: op.fixed_view,
                        tied_to: op.tied_to,
                    })
                    .collect::<Vec<_>>()
            };

            let build_case = |cond: SelectI64Condition, true_const: u64, false_const: u64| {
                let instructions = vec![
                    SelectedInstruction {
                        id: SelectedInstructionId(0),
                        kind: SelectedInstructionKind::MaterializeI64 {
                            value: semantic_vocabulary::IntegerValue::Unsigned(u128::from(
                                true_const,
                            )),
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
                            value: semantic_vocabulary::IntegerValue::Unsigned(u128::from(
                                false_const,
                            )),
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
            let x = graph.add(ENode::External(VirtualRegisterId(0)));
            let c_ff00 = graph.add(ENode::Const(0xff00));
            let c_0ff0 = graph.add(ENode::Const(0x0ff0));
            let c_00ff = graph.add(ENode::Const(0x00ff));
            let c_0f00 = graph.add(ENode::Const(0x0f00));
            let c_0f = graph.add(ENode::Const(0x0f));
            let c_f0 = graph.add(ENode::Const(0xf0));
            let c_ff = graph.add(ENode::Const(0xff));
            let c_55 = graph.add(ENode::Const(0x55));

            let inner_and = graph.add(ENode::And(x, c_ff00));
            let double_and = graph.add(ENode::And(inner_and, c_0ff0));
            let expected_and = graph.add(ENode::And(x, c_0f00));
            let disjoint_and = graph.add(ENode::And(inner_and, c_00ff));

            let inner_or = graph.add(ENode::Or(x, c_0f));
            let double_or = graph.add(ENode::Or(inner_or, c_f0));
            let expected_or = graph.add(ENode::Or(x, c_ff));

            let inner_xor = graph.add(ENode::Xor(x, c_55));
            let double_xor = graph.add(ENode::Xor(inner_xor, c_55));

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
                graph.find_const(x),
                "{target:?}: (x ^ 0x55) ^ 0x55 must fold to x"
            );
        }
    }
}
