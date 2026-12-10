/*
  Declarative equivalence rewrite rules for `AeGraph`.

  Each rule registers an equivalent `ENode` inside the same `EClassId` (or
  merges two equivalent e-classes via `union_acyclic`) so that the downstream
  Sethi-Ullman DP extractor can choose the globally cheapest form for the
  target ISA and register budget.

  Rule families:
  1. Constant folding (`Const op Const -> Const`).
  2. Algebraic & bitwise identities (`x + 0`, `x * 1`, `x * 0`, `x ^ x`,
     `x - x`, `x & 0`, `x & !0`, `x | 0`, `x | x`, `~(~x)`, shift-shift
     fusion `(x << c1) << c2`, `(x >>u c1) >>u c2`, `(x >>s c1) >>s c2`).
  3. Strength reduction & ISA fusion:
     - `x * 2^k` <-> `ShlImm(x, k)`
     - `x * 3` <-> `AddShiftedLeft(x, x, 1)` (AArch64 `add lsl #1` / x86-64 `lea`)
     - `x * 5` <-> `AddShiftedLeft(x, x, 2)`
     - `x * 9` <-> `AddShiftedLeft(x, x, 3)`
     - `x * (2^k + 1)` for `k <= max_add_shifted_left` <-> `AddShiftedLeft(x, x, k)`
     - `x * ((2^a + 1) * 2^b)` <-> `ShlImm(AddShiftedLeft(x, x, a), b)`
     - `a + (b << k)` / `a + (b * 2^k)` <-> `AddShiftedLeft(a, b, k)`
     - `a + (b * c)` <-> `Madd(b, c, a)` (AArch64 `madd`)
     - `a op (b shift k)` <-> `ShiftedAlu(op, dir, a, b, k)` (AArch64)
     - `x + Const(c)` <-> `AddImm(x, c)` (x86-64 `lea`) / `SubImm(x, -c)` (u12)
     - `x - Const(c)` <-> `SubImm(x, c)` (u12) / `AddImm(x, -c)` (x86-64 `lea`)
     - `x & Const((1 << w) - 1)` <-> `AndMask(x, w)`
  4. `ProvedValueRanges`-aware rewrites:
     - `Zext(x, w)` <-> `x` when `ValueRange(x)` proves `0 <= x < 2^w`
     - `AndMask(x, w)` <-> `x` when `ValueRange(x)` proves `0 <= x < 2^w`
     - `Sext(x, w)` <-> `x` when `ValueRange(x)` proves `signed_bit_width(x) <= w`
     - `ShrSImm(x, k)` <-> `ShrUImm(x, k)` when `ValueRange(x)` proves `0 <= x <= i64::MAX`
*/

use selected_instructions::{ShiftDirection, ShiftedAluOp};

use super::egraph::{AeGraph, EClassId, ENode};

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
    /// Whether `WrappingAddI64Immediate { offset: i32 }` is available (x86-64).
    pub(crate) has_add_imm: bool,
    /// Whether `WrappingSubtractI64Immediate { immediate: u12 }` is available (both ISAs).
    pub(crate) has_sub_imm_u12: bool,
    /// Whether `Shift*I64Immediate` / `BitwiseAndI64Mask` are safe to introduce
    /// (always true on AArch64; on x86-64 requires condition flags not live).
    pub(crate) can_introduce_shift_or_mask: bool,
}

/// Saturates `eg` up to `max_iters` rounds, stopping early at fixed point.
pub(crate) fn saturate(eg: &mut AeGraph, caps: TargetRewriteCaps, max_iters: usize) {
    let mut pending_equivs: Vec<(EClassId, ENode)> = Vec::new();
    let mut pending_unions: Vec<(EClassId, EClassId)> = Vec::new();

    for _ in 0..max_iters {
        pending_equivs.clear();
        pending_unions.clear();

        let class_count = eg.class_count();
        for c_raw in 0..class_count {
            let class = EClassId(c_raw as u32);
            if !eg.is_canonical(class) {
                continue;
            }
            let node_ids: Vec<_> = eg.class_nodes(class).to_vec();
            for nid in node_ids {
                let node = eg.node(nid);
                collect_node_rewrites(
                    eg,
                    class,
                    node,
                    caps,
                    &mut pending_equivs,
                    &mut pending_unions,
                );
            }
        }

        let mut changed = false;
        for (a, b) in pending_unions.drain(..) {
            if eg.union_acyclic(a, b) {
                changed = true;
            }
        }
        for (class, node) in pending_equivs.drain(..) {
            if eg.add_equivalent(class, node) {
                changed = true;
            }
        }
        if !changed {
            break;
        }
        eg.rebuild();
    }
}

fn collect_node_rewrites(
    eg: &mut AeGraph,
    class: EClassId,
    node: ENode,
    caps: TargetRewriteCaps,
    equivs: &mut Vec<(EClassId, ENode)>,
    unions: &mut Vec<(EClassId, EClassId)>,
) {
    match node {
        ENode::External(_) | ENode::Const(_) => {}

        ENode::Add(a, b) => {
            if let (Some(ca), Some(cb)) = (eg.const_val(a), eg.const_val(b)) {
                equivs.push((class, ENode::Const(ca.wrapping_add(cb))));
                return;
            }
            if eg.const_val(a) == Some(0) {
                unions.push((class, b));
            }
            if eg.const_val(b) == Some(0) {
                unions.push((class, a));
            }
            // x + x == x << 1
            if a == b && caps.can_introduce_shift_or_mask {
                equivs.push((class, ENode::ShlImm(a, 1)));
            }
            // Immediate forms for `x + Const(c)`
            for (var, c_class) in [(a, b), (b, a)] {
                if let Some(c) = eg.const_val(c_class) {
                    if caps.has_add_imm
                        && let Ok(off) = i32::try_from(c as i64)
                    {
                        equivs.push((class, ENode::AddImm(var, off)));
                    }
                    let neg = c.wrapping_neg();
                    if caps.has_sub_imm_u12 && (1..=4095).contains(&neg) {
                        equivs.push((class, ENode::SubImm(var, neg as u16)));
                    }
                }
            }
            // Fuse `base + (idx << k)` -> `AddShiftedLeft(base, idx, k)`
            // and `addend + (lhs * rhs)` -> `Madd(lhs, rhs, addend)`
            // and `lhs + shift(rhs, k)` -> `ShiftedAlu(Add, dir, lhs, rhs, k)`.
            for (other, operand) in [(a, b), (b, a)] {
                for &child_nid in eg.class_nodes(operand) {
                    match eg.node(child_nid) {
                        ENode::ShlImm(idx, k)
                            if k >= 1 && k <= caps.max_add_shifted_left =>
                        {
                            equivs.push((
                                class,
                                ENode::AddShiftedLeft {
                                    base: other,
                                    index: idx,
                                    shift: k,
                                },
                            ));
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
                        ENode::External(_)
                        | ENode::Const(_)
                        | ENode::Add(..)
                        | ENode::Sub(..)
                        | ENode::Mul(..)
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
                        | ENode::Zext(..)
                        | ENode::Sext(..) => {}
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
                if caps.has_sub_imm_u12 && (1..=4095).contains(&c) {
                    equivs.push((class, ENode::SubImm(a, c as u16)));
                }
                if caps.has_add_imm
                    && let Ok(neg_off) = i32::try_from(c.wrapping_neg() as i64)
                {
                    equivs.push((class, ENode::AddImm(a, neg_off)));
                }
            }
            if caps.has_shifted_alu {
                for &child_nid in eg.class_nodes(b) {
                    let shifted = match eg.node(child_nid) {
                        ENode::ShlImm(rhs, k) => Some((ShiftDirection::Left, rhs, k)),
                        ENode::ShrUImm(rhs, k) => Some((ShiftDirection::RightUnsigned, rhs, k)),
                        ENode::ShrSImm(rhs, k) => Some((ShiftDirection::RightSigned, rhs, k)),
                        ENode::External(_)
                        | ENode::Const(_)
                        | ENode::Add(..)
                        | ENode::Sub(..)
                        | ENode::Mul(..)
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
                        | ENode::Zext(..)
                        | ENode::Sext(..) => None,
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
            if let (Some(ca), Some(cb)) = (eg.const_val(a), eg.const_val(b)) {
                equivs.push((class, ENode::Const(ca.wrapping_mul(cb))));
                return;
            }
            for (var, c_class) in [(a, b), (b, a)] {
                let Some(c) = eg.const_val(c_class) else {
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

        ENode::AddImm(a, off) => {
            if off == 0 {
                unions.push((class, a));
            } else if let Some(ca) = eg.const_val(a) {
                equivs.push((class, ENode::Const(ca.wrapping_add(off as i64 as u64))));
            }
        }

        ENode::SubImm(a, imm) => {
            if imm == 0 {
                unions.push((class, a));
            } else if let Some(ca) = eg.const_val(a) {
                equivs.push((class, ENode::Const(ca.wrapping_sub(u64::from(imm)))));
            }
        }

        ENode::AddShiftedLeft { base, index, shift } => {
            if let (Some(cb), Some(ci)) = (eg.const_val(base), eg.const_val(index)) {
                equivs.push((
                    class,
                    ENode::Const(cb.wrapping_add(ci.wrapping_shl(u32::from(shift)))),
                ));
            } else if eg.const_val(index) == Some(0) {
                unions.push((class, base));
            } else if eg.const_val(base) == Some(0) && caps.can_introduce_shift_or_mask {
                equivs.push((class, ENode::ShlImm(index, shift)));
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
                    ShiftDirection::RightSigned => ((cr as i64).wrapping_shr(u32::from(shift))) as u64,
                };
                let folded = match op {
                    ShiftedAluOp::Add => cl.wrapping_add(shifted),
                    ShiftedAluOp::Subtract => cl.wrapping_sub(shifted),
                    ShiftedAluOp::BitwiseAnd => cl & shifted,
                    ShiftedAluOp::BitwiseOr => cl | shifted,
                    ShiftedAluOp::BitwiseXor => cl ^ shifted,
                };
                equivs.push((class, ENode::Const(folded)));
            }
        }

        ENode::Madd { lhs, rhs, addend } => {
            if let (Some(cl), Some(cr), Some(ca)) = (
                eg.const_val(lhs),
                eg.const_val(rhs),
                eg.const_val(addend),
            ) {
                equivs.push((class, ENode::Const(ca.wrapping_add(cl.wrapping_mul(cr)))));
                return;
            }
            // Strength-reduce `addend + var * 2^k` -> `AddShiftedLeft(addend, var, k)`!
            for (var, c_class) in [(lhs, rhs), (rhs, lhs)] {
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
            for &child_nid in eg.class_nodes(a) {
                if let ENode::ShlImm(inner, c1) = eg.node(child_nid) {
                    let sum = u16::from(c1) + u16::from(c2);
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
                if let ENode::ShrUImm(inner, c1) = eg.node(child_nid) {
                    let sum = u16::from(c1) + u16::from(c2);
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
                if let ENode::ShrSImm(inner, c1) = eg.node(child_nid)
                    && caps.can_introduce_shift_or_mask
                {
                    let sum = (u16::from(c1) + u16::from(c2)).min(63) as u8;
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
                    } else if let Some(next) = c.checked_add(1)
                        && next.is_power_of_two()
                    {
                        let w = next.trailing_zeros() as u8;
                        if (1..=63).contains(&w) && caps.can_introduce_shift_or_mask {
                            equivs.push((class, ENode::AndMask(var, w)));
                        }
                    }
                }
            }
            if caps.has_shifted_alu {
                add_shifted_bitwise_rewrites(
                    eg,
                    class,
                    ShiftedAluOp::BitwiseAnd,
                    a,
                    b,
                    equivs,
                );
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
            if caps.has_shifted_alu {
                add_shifted_bitwise_rewrites(
                    eg,
                    class,
                    ShiftedAluOp::BitwiseOr,
                    a,
                    b,
                    equivs,
                );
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
            if eg.const_val(a) == Some(0) {
                unions.push((class, b));
            }
            if eg.const_val(b) == Some(0) {
                unions.push((class, a));
            }
            if caps.has_shifted_alu {
                add_shifted_bitwise_rewrites(
                    eg,
                    class,
                    ShiftedAluOp::BitwiseXor,
                    a,
                    b,
                    equivs,
                );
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

        ENode::AndMask(a, w) => {
            if let Some(ca) = eg.const_val(a) {
                let mask = (1u64 << w) - 1;
                equivs.push((class, ENode::Const(ca & mask)));
                return;
            }
            // ProvedValueRanges rule: if `0 <= a < 2^w`, masking low `w` bits is a no-op!
            if let Some(range) = eg.value_range(a)
                && let Some(ubits) = range.unsigned_bit_width()
                && ubits <= w
            {
                unions.push((class, a));
            }
        }

        ENode::Zext(a, bits) => {
            if let Some(ca) = eg.const_val(a) {
                let mask = if bits >= 64 {
                    u64::MAX
                } else {
                    (1u64 << bits) - 1
                };
                equivs.push((class, ENode::Const(ca & mask)));
                return;
            }
            // ProvedValueRanges rule: if `0 <= a < 2^bits`, zero-extension is a no-op!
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
            // ProvedValueRanges rule: if `signed_bit_width(a) <= bits`, sign-extension is a no-op!
            if let Some(range) = eg.value_range(a)
                && let Some(sbits) = range.signed_bit_width()
                && sbits <= bits
            {
                unions.push((class, a));
            }
        }
    }
}

fn add_shifted_bitwise_rewrites(
    eg: &AeGraph,
    class: EClassId,
    op: ShiftedAluOp,
    a: EClassId,
    b: EClassId,
    equivs: &mut Vec<(EClassId, ENode)>,
) {
    for (lhs, operand) in [(a, b), (b, a)] {
        for &child_nid in eg.class_nodes(operand) {
            let shifted = match eg.node(child_nid) {
                ENode::ShlImm(rhs, k) => Some((ShiftDirection::Left, rhs, k)),
                ENode::ShrUImm(rhs, k) => Some((ShiftDirection::RightUnsigned, rhs, k)),
                ENode::ShrSImm(rhs, k) => Some((ShiftDirection::RightSigned, rhs, k)),
                ENode::External(_)
                | ENode::Const(_)
                | ENode::Add(..)
                | ENode::Sub(..)
                | ENode::Mul(..)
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
                | ENode::Zext(..)
                | ENode::Sext(..) => None,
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
