// Propagate bitwise known-zero/known-one facts over scalar e-classes in topological order to discover constant folds, algebraic identities, and disjoint-bit add/xor-to-or equivalences.

use super::egraph::{AeGraph, EClassId, ENode, RegFileClass};
use selected_instructions::{ShiftDirection, ShiftedAluOp};

#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
struct KnownBits {
    known_zeros: u64, // Bit `k` is 1 iff bit `k` is proved 0 on every execution; must be disjoint from `known_ones`.
    known_ones: u64, // Bit `k` is 1 iff bit `k` is proved 1 on every execution; overlap sanitizes to unknown.
}

impl KnownBits {
    fn constant(value: u64) -> Self {
        Self {
            known_zeros: !value,
            known_ones: value,
        }
    }

    fn from_bounds(min: u64, max: u64) -> Self {
        if min > max {
            return Self::default();
        }
        // The endpoints share a prefix; lower bits can vary inside the interval.
        let fixed = u64::MAX
            .checked_shl(64 - (min ^ max).leading_zeros())
            .unwrap_or(0);
        Self {
            known_zeros: !min & fixed,
            known_ones: min & fixed,
        }
    }

    fn is_consistent(self) -> bool {
        self.known_zeros & self.known_ones == 0
    }

    fn sanitize(self) -> Self {
        if self.is_consistent() {
            self
        } else {
            Self::default()
        }
    }

    fn add(self, rhs: Self) -> Self {
        if !self.is_consistent() || !rhs.is_consistent() {
            return Self::default();
        }
        // Carry-in at every position is monotone in all lower operand bits.
        // Setting unknown bits to zero/one bounds the incoming carry bitwise.
        let (lo_a, lo_b) = (self.known_ones, rhs.known_ones);
        let (hi_a, hi_b) = (!self.known_zeros, !rhs.known_zeros);
        let carry_lo = lo_a.wrapping_add(lo_b) ^ lo_a ^ lo_b;
        let carry_hi = hi_a.wrapping_add(hi_b) ^ hi_a ^ hi_b;
        let fixed = (self.known_zeros | lo_a) & (rhs.known_zeros | lo_b) & !(carry_hi ^ carry_lo);
        let sum = lo_a.wrapping_add(lo_b);
        Self {
            known_zeros: !sum & fixed,
            known_ones: sum & fixed,
        }
    }

    fn binary(self, op: ShiftedAluOp, rhs: Self) -> Self {
        match op {
            ShiftedAluOp::Add => self.add(rhs),
            ShiftedAluOp::Subtract => Self::default(),
            ShiftedAluOp::BitwiseAnd => Self {
                known_zeros: self.known_zeros | rhs.known_zeros,
                known_ones: self.known_ones & rhs.known_ones,
            },
            ShiftedAluOp::BitwiseOr => Self {
                known_zeros: self.known_zeros & rhs.known_zeros,
                known_ones: self.known_ones | rhs.known_ones,
            },
            ShiftedAluOp::BitwiseXor => Self {
                known_zeros: (self.known_zeros & rhs.known_zeros)
                    | (self.known_ones & rhs.known_ones),
                known_ones: (self.known_ones & rhs.known_zeros)
                    | (self.known_zeros & rhs.known_ones),
            },
        }
    }

    fn shifted(self, dir: ShiftDirection, s: u8) -> Self {
        match dir {
            ShiftDirection::Left => Self {
                known_zeros: !(!self.known_zeros << s),
                known_ones: self.known_ones << s,
            },
            ShiftDirection::RightUnsigned => Self {
                known_zeros: !(!self.known_zeros >> s),
                known_ones: self.known_ones >> s,
            },
            ShiftDirection::RightSigned => Self {
                known_zeros: ((self.known_zeros as i64) >> s) as u64,
                known_ones: ((self.known_ones as i64) >> s) as u64,
            },
        }
    }

    fn transfer(node: ENode, get: impl Fn(EClassId) -> Self) -> Self {
        let get = |id| get(id).sanitize();
        match node {
            ENode::Const(value) => Self::constant(value),
            ENode::Add(a, b) => get(a).add(get(b)),
            ENode::AddImm(a, imm) => get(a).add(Self::constant(i64::from(imm) as u64)),
            ENode::And(a, b) => get(a).binary(ShiftedAluOp::BitwiseAnd, get(b)),
            ENode::Or(a, b) => get(a).binary(ShiftedAluOp::BitwiseOr, get(b)),
            ENode::Xor(a, b) => get(a).binary(ShiftedAluOp::BitwiseXor, get(b)),
            ENode::Not(a) => Self {
                known_zeros: get(a).known_ones,
                known_ones: get(a).known_zeros,
            },
            ENode::ShlImm(a, s) if s < 64 => get(a).shifted(ShiftDirection::Left, s),
            ENode::ShrUImm(a, s) if s < 64 => get(a).shifted(ShiftDirection::RightUnsigned, s),
            ENode::ShrSImm(a, s) if s < 64 => get(a).shifted(ShiftDirection::RightSigned, s),
            ENode::AddShiftedLeft { base, index, shift } if (1..=63).contains(&shift) => {
                get(base).add(get(index).shifted(ShiftDirection::Left, shift))
            }
            ENode::ShiftedAlu {
                op,
                dir,
                lhs,
                rhs,
                shift,
            } if (1..=63).contains(&shift) => get(lhs).binary(op, get(rhs).shifted(dir, shift)),
            ENode::ExtractBits(input, shift, width)
                if super::egraph::valid_extract(shift, width) =>
            {
                let source = get(input);
                let mask = u64::MAX >> (64 - width);
                Self {
                    known_zeros: (source.known_zeros >> shift) | !mask,
                    known_ones: (source.known_ones >> shift) & mask,
                }
            }
            ENode::AndMask(a, w) | ENode::Zext(a, w) if node.valid_projection_width() => {
                let mask = u64::MAX >> (64 - w);
                Self {
                    known_zeros: get(a).known_zeros | !mask,
                    known_ones: get(a).known_ones & mask,
                }
            }
            ENode::MaterializeBool(_) => Self {
                known_zeros: !1u64,
                known_ones: 0,
            },
            ENode::External(..)
            | ENode::Sub(..)
            | ENode::MulImm(..)
            | ENode::Mul(..)
            | ENode::SubImm(..)
            | ENode::AddShiftedLeft { .. }
            | ENode::ShiftedAlu { .. }
            | ENode::Madd { .. }
            | ENode::ShlImm(..)
            | ENode::ShrUImm(..)
            | ENode::ShrSImm(..)
            | ENode::AndMask(..)
            | ENode::ExtractBits(..)
            | ENode::Zext(..)
            | ENode::Sext(..)
            | ENode::Select { .. }
            | ENode::ExternalVec(..)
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
            | ENode::VecSatSubI16x8(..) => Self::default(),
        }
    }
}

#[derive(Default)]
pub(super) struct KnownBitsScratch {
    facts: Vec<KnownBits>,
    topo_state: Vec<u8>,
    topo_stack: Vec<(EClassId, usize)>,
    topo_order: Vec<EClassId>,
}

#[cfg(test)]
pub(super) fn collect(
    eg: &AeGraph,
    equivs: &mut Vec<(EClassId, ENode)>,
    unions: &mut Vec<(EClassId, EClassId)>,
) {
    let mut scratch = KnownBitsScratch::default();
    collect_with_scratch(eg, &mut scratch, equivs, unions);
}

pub(super) fn collect_with_scratch(
    eg: &AeGraph,
    scratch: &mut KnownBitsScratch,
    equivs: &mut Vec<(EClassId, ENode)>,
    unions: &mut Vec<(EClassId, EClassId)>,
) {
    let class_count = eg.class_count();
    if class_count == 0 {
        return;
    }
    scratch.facts.clear();
    scratch.facts.resize(class_count, KnownBits::default());
    eg.topological_order_into(
        &mut scratch.topo_state,
        &mut scratch.topo_stack,
        &mut scratch.topo_order,
    );
    let facts = &mut scratch.facts;
    for &class in &scratch.topo_order {
        let nodes = eg.class_nodes(class);
        if !nodes
            .first()
            .is_some_and(|&id| eg.node(id).reg_class() == RegFileClass::Gpr)
        {
            continue;
        }
        let get = |id| facts[eg.find_const(id).0 as usize];
        let mut result = eg
            .value_range(class)
            .and_then(|r| {
                Some(KnownBits::from_bounds(
                    u64::try_from(r.min).ok()?,
                    u64::try_from(r.max).ok()?,
                ))
            })
            .unwrap_or_default();
        for &id in nodes {
            let node = eg.node(id);
            let bits = KnownBits::transfer(node, get);
            result.known_zeros |= bits.known_zeros;
            result.known_ones |= bits.known_ones;
            collect_identities(node, class, get, equivs, unions);
        }
        result = result.sanitize();
        if result.known_zeros | result.known_ones == u64::MAX && eg.const_val(class).is_none() {
            equivs.push((class, ENode::Const(result.known_ones)));
        }
        facts[class.0 as usize] = result;
    }
}

fn collect_identities(
    node: ENode,
    class: EClassId,
    get: impl Fn(EClassId) -> KnownBits,
    equivs: &mut Vec<(EClassId, ENode)>,
    unions: &mut Vec<(EClassId, EClassId)>,
) {
    if let ENode::And(a, b) | ENode::Or(a, b) | ENode::Xor(a, b) | ENode::Add(a, b) = node {
        let (left, right) = (get(a).sanitize(), get(b).sanitize());
        for (operand, x, y) in [(a, left, right), (b, right, left)] {
            let identity = if matches!(node, ENode::And(..)) {
                !x.known_zeros & !y.known_ones == 0
            } else if matches!(node, ENode::Or(..)) {
                !y.known_zeros & !x.known_ones == 0
            } else {
                y.known_zeros == u64::MAX
            };
            if identity {
                unions.push((class, operand));
                return;
            }
        }
        if matches!(node, ENode::Add(..) | ENode::Xor(..))
            && left.known_zeros | right.known_zeros == u64::MAX
        {
            equivs.push((class, ENode::Or(a, b)));
        }
    } else if let ENode::AndMask(a, w) | ENode::Zext(a, w) = node
        && node.valid_projection_width()
        && w < 64
        && !get(a).sanitize().known_zeros >> w == 0
    {
        unions.push((class, a))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use operation_evidence::value_ranges::ValueRange;
    use selected_instructions::VirtualRegisterId;

    #[test]
    fn unsigned_bounds_do_not_discard_wrapped_negative_words() {
        let mut graph = AeGraph::with_capacity(8);
        let input = graph.add(ENode::External(VirtualRegisterId(0)));
        let high_bit = graph.add(ENode::ShrUImm(input, 63));
        let one = graph.add(ENode::Const(1));
        let mask = graph.add(ENode::Sub(high_bit, one));
        // Subtraction produces -1 or 0 as signed values. Both are possible
        // words when the source type supplies the full unsigned range.
        graph.refine_value_range(mask, ValueRange::new(0, i128::from(u64::MAX)).unwrap());
        let mut equivalents = Vec::new();
        collect(&graph, &mut equivalents, &mut Vec::new());
        assert!(!equivalents.contains(&(mask, ENode::Const(0))));
    }

    #[test]
    fn word_refinement_checks_both_orders_and_the_modulus_boundary() {
        use super::super::egraph::refine_word_range;

        let last = i128::from(u64::MAX);
        let signed = ValueRange::new(-1, 1).unwrap();
        let unsigned = ValueRange::new(0, last).unwrap();
        let below_wrap = ValueRange::new(0, last - 1).unwrap();
        assert_eq!(refine_word_range(signed, unsigned), signed);
        assert_eq!(refine_word_range(unsigned, signed), unsigned);
        for (current, bound) in [(signed, below_wrap), (below_wrap, signed)] {
            assert_eq!(
                refine_word_range(current, bound),
                ValueRange::new(0, 1).unwrap()
            );
        }
    }

    #[test]
    fn crossing_a_byte_boundary_preserves_both_possible_high_bits() {
        let mut eg = AeGraph::with_capacity(8);
        let x = eg.add(ENode::External(VirtualRegisterId(0)));
        eg.refine_value_range(x, ValueRange::new(128, 300).unwrap());
        for node in [ENode::AndMask(x, 8), ENode::Zext(x, 8)] {
            let byte = eg.add(node);
            assert_eq!(eg.value_range(byte), ValueRange::new(0, 255));
            let high_bit = eg.add(ENode::ShrUImm(byte, 7));
            let mut equivs = Vec::new();
            collect(&eg, &mut equivs, &mut Vec::new());
            assert!(!equivs.iter().any(|&(class, _)| class == high_bit));
        }
    }

    #[test]
    fn shift_mask_chain_preserves_live_bits_and_folds_zero() {
        let mut eg = AeGraph::with_capacity(12);
        let x = eg.add(ENode::External(VirtualRegisterId(0)));
        let shifted = eg.add(ENode::ShlImm(x, 8));
        let high = eg.add(ENode::Const(!0xff));
        let redundant = eg.add(ENode::And(shifted, high));
        let live = eg.add(ENode::AndMask(redundant, 9));
        let zero = eg.add(ENode::AndMask(live, 8));
        let mut equivs = Vec::new();
        let mut unions = Vec::new();
        collect(&eg, &mut equivs, &mut unions);
        assert!(unions.contains(&(redundant, shifted)));
        assert!(!unions.iter().any(|&(class, _)| class == live));
        assert!(!equivs.iter().any(|&(class, _)| class == live));
        assert!(equivs.contains(&(zero, ENode::Const(0))));
        let env = register_environment::baseline_target_register_environment(
            target::NativeTarget::linux_x64(),
        )
        .unwrap();
        let rows = super::super::EmitRows::resolve(
            &env,
            &env.selected_keys(),
            target::Architecture::X86_64,
        )
        .unwrap();
        super::super::rewrites::saturate(&mut eg, rows.rewrite_caps(&[], None), 4);
        assert_eq!(eg.find_const(redundant), eg.find_const(shifted));
        assert_ne!(eg.find_const(live), eg.find_const(shifted));
        assert_eq!(eg.const_val(zero), Some(0));
    }

    #[test]
    fn disjoint_fields_admit_or_but_overlapping_fields_can_carry() {
        let mut eg = AeGraph::with_capacity(12);
        let x = eg.add(ENode::External(VirtualRegisterId(0)));
        let y = eg.add(ENode::External(VirtualRegisterId(1)));
        eg.refine_value_range(y, ValueRange::new(0, 255).unwrap());
        let hi = eg.add(ENode::ShlImm(x, 8));
        let sum = eg.add(ENode::Add(hi, y));
        let xor = eg.add(ENode::Xor(hi, y));
        let overlap = eg.add(ENode::Add(x, y));
        let mut equivs = Vec::new();
        collect(&eg, &mut equivs, &mut Vec::new());
        for class in [sum, xor] {
            assert!(equivs.iter().any(|&(c, node)| c == class
                && matches!(node,ENode::Or(a,b) if (a,b)==(hi,y) || (a,b)==(y,hi))));
        }
        assert!(!equivs.iter().any(|&(class, _)| class == overlap));
    }

    #[test]
    fn known_one_and_zero_operands_eliminate_only_identities() {
        let mut eg = AeGraph::with_capacity(12);
        let x = eg.add(ENode::External(VirtualRegisterId(0)));
        let one = eg.add(ENode::Const(1));
        let odd = eg.add(ENode::Or(x, one));
        let redundant = eg.add(ENode::Or(odd, one));
        let flip = eg.add(ENode::Xor(odd, one));
        let zero = eg.add(ENode::AndMask(flip, 1));
        let identity = eg.add(ENode::Xor(x, zero));
        let mut unions = Vec::new();
        collect(&eg, &mut Vec::new(), &mut unions);
        assert!(unions.contains(&(redundant, odd)));
        assert!(unions.contains(&(identity, x)));
        assert!(!unions.iter().any(|&(c, _)| c == flip));
    }

    #[test]
    fn extraction_retains_exactly_the_known_bits_of_the_original_shift_and_mask() {
        let input = EClassId(0);
        let partial = KnownBits {
            known_zeros: 0x0420_8421_8421_8421,
            known_ones: 0x8108_1084_1084_1084,
        };
        for shift in 1..=63 {
            for width in 1..=64 - shift {
                let field =
                    KnownBits::transfer(ENode::ExtractBits(input, shift, width), |_| partial);
                for right in [ENode::ShrUImm(input, shift), ENode::ShrSImm(input, shift)] {
                    let shifted = KnownBits::transfer(right, |_| partial);
                    let masked = KnownBits::transfer(ENode::AndMask(input, width), |_| shifted);
                    assert_eq!(field, masked, "shift {shift}, width {width}");
                }
            }
        }
    }

    #[test]
    fn shifts_preserve_unknown_sign_and_extension_clears_high_bits() {
        let x = EClassId(0);
        let unknown = |_| KnownBits::default();
        assert_eq!(
            KnownBits::transfer(ENode::ShrSImm(x, 63), unknown),
            KnownBits::default()
        );
        let negative = |_| KnownBits {
            known_ones: 1 << 63,
            known_zeros: 0,
        };
        assert_eq!(
            KnownBits::transfer(ENode::ShrSImm(x, 63), negative),
            KnownBits::constant(u64::MAX)
        );
        assert_eq!(
            KnownBits::transfer(ENode::ShrUImm(x, 63), negative),
            KnownBits::constant(1)
        );
        assert_eq!(
            KnownBits::transfer(ENode::Zext(x, 8), negative),
            KnownBits {
                known_zeros: !255,
                known_ones: 0
            }
        );
    }

    #[test]
    fn fused_shifted_operands_keep_the_same_known_bits() {
        use selected_instructions::{ShiftDirection as Dir, ShiftedAluOp as Op};

        let a = EClassId(0);
        let b = EClassId(1);
        let fused = |op, dir, shift| ENode::ShiftedAlu {
            op,
            dir,
            lhs: a,
            rhs: b,
            shift,
        };
        // AArch64 selects this form before the graph sees the two operators.
        let intersect = |max| {
            KnownBits::transfer(fused(Op::BitwiseAnd, Dir::Left, 8), |id| {
                KnownBits::from_bounds(0, if id == a { max } else { 255 })
            })
        };
        assert_eq!(intersect(255), KnownBits::constant(0));
        assert_eq!(intersect(256).known_zeros, !(1 << 8));

        let left = KnownBits::from_bounds(32, 63);
        let right = KnownBits::from_bounds(u64::MAX - 255, u64::MAX);
        let input = |id| if id == a { left } else { right };
        for shift in [1, 8, 31, 63] {
            for (dir, separate) in [
                (Dir::Left, ENode::ShlImm(b, shift)),
                (Dir::RightUnsigned, ENode::ShrUImm(b, shift)),
                (Dir::RightSigned, ENode::ShrSImm(b, shift)),
            ] {
                let shifted = KnownBits::transfer(separate, input);
                for (op, node) in [
                    (Op::Add, ENode::Add(a, b)),
                    (Op::Subtract, ENode::Sub(a, b)),
                    (Op::BitwiseAnd, ENode::And(a, b)),
                    (Op::BitwiseOr, ENode::Or(a, b)),
                    (Op::BitwiseXor, ENode::Xor(a, b)),
                ] {
                    let expected =
                        KnownBits::transfer(node, |id| if id == a { left } else { shifted });
                    assert_eq!(KnownBits::transfer(fused(op, dir, shift), input), expected);
                    if dir == Dir::Left && op == Op::Add {
                        let add = ENode::AddShiftedLeft {
                            base: a,
                            index: b,
                            shift,
                        };
                        assert_eq!(KnownBits::transfer(add, input), expected);
                    }
                }
            }
        }
        assert_eq!(
            KnownBits::transfer(fused(Op::BitwiseAnd, Dir::Left, 64), input),
            KnownBits::default()
        );
    }

    #[test]
    fn carry_facts_match_all_concrete_three_bit_additions() {
        for za in 0..8u64 {
            for oa in (0..8).filter(|v| v & za == 0) {
                for zb in 0..8u64 {
                    for ob in (0..8).filter(|v| v & zb == 0) {
                        let a = KnownBits {
                            known_zeros: !7 | za,
                            known_ones: oa,
                        };
                        let b = KnownBits {
                            known_zeros: !7 | zb,
                            known_ones: ob,
                        };
                        let mut exact = KnownBits {
                            known_zeros: u64::MAX,
                            known_ones: u64::MAX,
                        };
                        for x in (0..8).filter(|x| x & za == 0 && x & oa == oa) {
                            for y in (0..8).filter(|y| y & zb == 0 && y & ob == ob) {
                                exact.known_zeros &= !(x + y);
                                exact.known_ones &= x + y;
                            }
                        }
                        assert_eq!(a.add(b), exact);
                    }
                }
            }
        }
        assert_eq!(
            KnownBits::constant(u64::MAX).add(KnownBits::constant(1)),
            KnownBits::constant(0)
        );
    }

    #[test]
    fn complementary_proofs_from_equivalent_nodes_reach_parents() {
        let mut eg = AeGraph::with_capacity(8);
        let x = eg.add(ENode::External(VirtualRegisterId(0)));
        let one = eg.add(ENode::Const(1));
        let even = eg.add(ENode::ShlImm(x, 1));
        let odd = eg.add(ENode::Sub(even, one));
        let low = eg.add(ENode::AndMask(odd, 8));
        // (2*x - 1) & 255 == (((2*x - 1) & 254) | 1).
        let mask = eg.add(ENode::Const(254));
        let y = eg.add(ENode::And(odd, mask));
        assert!(eg.add_equivalent(low, ENode::Or(y, one)));
        let shifted = eg.add(ENode::ShrUImm(low, 8));
        let parity = eg.add(ENode::AndMask(low, 1));
        let vec_zero = eg.add(ENode::VecZero);
        let mut equivs = Vec::new();
        collect(&eg, &mut equivs, &mut Vec::new());
        assert!(equivs.contains(&(shifted, ENode::Const(0))));
        assert!(equivs.contains(&(parity, ENode::Const(1))));
        assert!(!equivs.iter().any(|&(c, _)| c == vec_zero));
    }

    #[test]
    fn contradictory_class_facts_sanitize_to_unknown_and_do_not_trigger_identities() {
        let broken = KnownBits {
            known_zeros: u64::MAX,
            known_ones: 1,
        };
        assert!(!broken.is_consistent());
        assert_eq!(broken.sanitize(), KnownBits::default());
        assert_eq!(broken.add(KnownBits::constant(1)), KnownBits::default());
        assert_eq!(KnownBits::constant(1).add(broken), KnownBits::default());

        let mut eg = AeGraph::with_capacity(16);
        let x = eg.add(ENode::External(VirtualRegisterId(0)));
        let y = eg.add(ENode::External(VirtualRegisterId(1)));
        let z = eg.add(ENode::External(VirtualRegisterId(2)));
        let one = eg.add(ENode::Const(1));

        // Positive twin: (z << 1) & 1 has all bits known zero, so Add(y, clean_zero) == y.
        let clean_even = eg.add(ENode::ShlImm(z, 1));
        let clean_zero = eg.add(ENode::AndMask(clean_even, 1));
        let clean_add = eg.add(ENode::Add(y, clean_zero));

        // Negative twin: (x << 1) & 1 says all bits are 0 while equivalent Or(x, 1) says bit 0 is 1.
        let even = eg.add(ENode::ShlImm(x, 1));
        let contradiction = eg.add(ENode::AndMask(even, 1));
        assert!(eg.add_equivalent(contradiction, ENode::Or(x, one)));
        let bad_add = eg.add(ENode::Add(y, contradiction));
        let bad_xor = eg.add(ENode::Xor(y, contradiction));
        let bad_and = eg.add(ENode::And(contradiction, y));
        let bad_or = eg.add(ENode::Or(y, contradiction));
        let bad_mask = eg.add(ENode::AndMask(contradiction, 8));

        let mut equivs = Vec::new();
        let mut unions = Vec::new();
        collect(&eg, &mut equivs, &mut unions);

        assert!(equivs.contains(&(clean_zero, ENode::Const(0))));
        assert!(unions.contains(&(clean_add, y)));

        for class in [contradiction, bad_add, bad_xor, bad_and, bad_or, bad_mask] {
            assert!(
                !equivs.iter().any(|&(c, _)| c == class),
                "unexpected equiv for contradictory class {class:?}: {equivs:?}"
            );
            assert!(
                !unions.iter().any(|&(c, _)| c == class),
                "unexpected union for contradictory class {class:?}: {unions:?}"
            );
        }
    }
}
