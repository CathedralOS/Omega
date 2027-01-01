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

    fn add(self, right_operand: Self) -> Self {
        if !self.is_consistent() || !right_operand.is_consistent() {
            return Self::default();
        }
        // Carry-in at every position is monotone in all lower operand bits.
        // Setting unknown bits to zero/one bounds the incoming carry bitwise.
        let (low_left, low_right) = (self.known_ones, right_operand.known_ones);
        let (high_left, high_right) = (!self.known_zeros, !right_operand.known_zeros);
        let carry_low = low_left.wrapping_add(low_right) ^ low_left ^ low_right;
        let carry_high = high_left.wrapping_add(high_right) ^ high_left ^ high_right;
        let fixed = (self.known_zeros | low_left)
            & (right_operand.known_zeros | low_right)
            & !(carry_high ^ carry_low);
        let sum = low_left.wrapping_add(low_right);
        Self {
            known_zeros: !sum & fixed,
            known_ones: sum & fixed,
        }
    }

    fn binary(self, operation: ShiftedAluOp, right_operand: Self) -> Self {
        match operation {
            ShiftedAluOp::Add => self.add(right_operand),
            ShiftedAluOp::Subtract => Self::default(),
            ShiftedAluOp::BitwiseAnd => Self {
                known_zeros: self.known_zeros | right_operand.known_zeros,
                known_ones: self.known_ones & right_operand.known_ones,
            },
            ShiftedAluOp::BitwiseOr => Self {
                known_zeros: self.known_zeros & right_operand.known_zeros,
                known_ones: self.known_ones | right_operand.known_ones,
            },
            ShiftedAluOp::BitwiseXor => Self {
                known_zeros: (self.known_zeros & right_operand.known_zeros)
                    | (self.known_ones & right_operand.known_ones),
                known_ones: (self.known_ones & right_operand.known_zeros)
                    | (self.known_zeros & right_operand.known_ones),
            },
        }
    }

    fn shifted(self, dir: ShiftDirection, shift: u8) -> Self {
        match dir {
            ShiftDirection::Left => Self {
                known_zeros: !(!self.known_zeros << shift),
                known_ones: self.known_ones << shift,
            },
            ShiftDirection::RightUnsigned => Self {
                known_zeros: !(!self.known_zeros >> shift),
                known_ones: self.known_ones >> shift,
            },
            ShiftDirection::RightSigned => Self {
                known_zeros: ((self.known_zeros as i64) >> shift) as u64,
                known_ones: ((self.known_ones as i64) >> shift) as u64,
            },
        }
    }

    fn transfer(
        node: ENode,
        forms: &[selected_instructions::SelectedInstructionKind],
        get: impl Fn(EClassId) -> Self,
    ) -> Self {
        let get = |id| get(id).sanitize();
        match node {
            ENode::Const(value) => Self::constant(value),
            ENode::Add(left, right) => get(left).add(get(right)),
            ENode::AddImm(operand, immediate) => {
                get(operand).add(Self::constant(i64::from(immediate) as u64))
            }
            ENode::And(left, right) => get(left).binary(ShiftedAluOp::BitwiseAnd, get(right)),
            ENode::Or(left, right) => get(left).binary(ShiftedAluOp::BitwiseOr, get(right)),
            ENode::Xor(left, right) => get(left).binary(ShiftedAluOp::BitwiseXor, get(right)),
            ENode::Not(operand) => Self {
                known_zeros: get(operand).known_ones,
                known_ones: get(operand).known_zeros,
            },
            ENode::ShlImm(operand, shift) if shift < 64 => {
                get(operand).shifted(ShiftDirection::Left, shift)
            }
            ENode::ShrUImm(operand, shift) if shift < 64 => {
                get(operand).shifted(ShiftDirection::RightUnsigned, shift)
            }
            ENode::ShrSImm(operand, shift) if shift < 64 => {
                get(operand).shifted(ShiftDirection::RightSigned, shift)
            }
            ENode::AddShiftedLeft { base, index, shift } if (1..=63).contains(&shift) => {
                get(base).add(get(index).shifted(ShiftDirection::Left, shift))
            }
            ENode::ShiftedAlu {
                op: operation,
                dir,
                lhs,
                rhs,
                shift,
            } if (1..=63).contains(&shift) => {
                get(lhs).binary(operation, get(rhs).shifted(dir, shift))
            }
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
            ENode::AndMask(operand, width) | ENode::Zext(operand, width)
                if node.valid_projection_width() =>
            {
                let mask = u64::MAX >> (64 - width);
                Self {
                    known_zeros: get(operand).known_zeros | !mask,
                    known_ones: get(operand).known_ones & mask,
                }
            }
            ENode::MaterializeBool(_) => Self {
                known_zeros: !1u64,
                known_ones: 0,
            },
            ENode::PureOp(operation, _) => {
                use selected_instructions::SelectedInstructionKind as Kind;
                #[allow(clippy::wildcard_enum_match_arm)]
                let unsigned_width: Option<u8> = match operation.kind(forms) {
                    Kind::PackedMovemaskU64x2Reg => Some(2),
                    Kind::PackedMovemaskU32x4Reg => Some(4),
                    Kind::CountOnesU32
                    | Kind::Sse42CountOnesU32
                    | Kind::LzcntU32
                    | Kind::LeadingZerosU32
                    | Kind::LeadingZerosNonZeroU32
                    | Kind::TrailingZerosU32
                    | Kind::TrailingZerosNonZeroU32
                    | Kind::Bmi1TrailingZerosU32 => Some(6),
                    Kind::CountOnesU64
                    | Kind::Sse42CountOnesU64
                    | Kind::LzcntU64
                    | Kind::LeadingZerosU64
                    | Kind::LeadingZerosNonZeroU64
                    | Kind::TrailingZerosU64
                    | Kind::TrailingZerosNonZeroU64
                    | Kind::Bmi1TrailingZerosU64 => Some(7),
                    Kind::PackedMovemaskU8x16Reg => Some(16),
                    Kind::PackedMovemaskU8x32Reg | Kind::SwapBytesU32 => Some(32),
                    _ => None,
                };
                if let Some(width) = unsigned_width {
                    let mask = u64::MAX >> (64 - width);
                    Self {
                        known_zeros: !mask,
                        known_ones: 0,
                    }
                } else {
                    Self::default()
                }
            }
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
            | ENode::ExternalBank(..)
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
    KnownBitsScratch::default().collect(eg, equivs, unions);
}

impl KnownBitsScratch {
    pub(super) fn collect(
        &mut self,
        eg: &AeGraph,
        equivs: &mut Vec<(EClassId, ENode)>,
        unions: &mut Vec<(EClassId, EClassId)>,
    ) {
        let scratch = self;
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
                .and_then(|range| {
                    Some(KnownBits::from_bounds(
                        u64::try_from(range.min).ok()?,
                        u64::try_from(range.max).ok()?,
                    ))
                })
                .unwrap_or_default();
            for &id in nodes {
                let node = eg.node(id);
                let bits = KnownBits::transfer(node, &eg.forms, get);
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
}

fn collect_identities(
    node: ENode,
    class: EClassId,
    get: impl Fn(EClassId) -> KnownBits,
    equivs: &mut Vec<(EClassId, ENode)>,
    unions: &mut Vec<(EClassId, EClassId)>,
) {
    if let ENode::And(left_id, right_id)
    | ENode::Or(left_id, right_id)
    | ENode::Xor(left_id, right_id)
    | ENode::Add(left_id, right_id) = node
    {
        let (left, right) = (get(left_id).sanitize(), get(right_id).sanitize());
        for (operand, first, second) in [(left_id, left, right), (right_id, right, left)] {
            let identity = if matches!(node, ENode::And(..)) {
                !first.known_zeros & !second.known_ones == 0
            } else if matches!(node, ENode::Or(..)) {
                !second.known_zeros & !first.known_ones == 0
            } else {
                second.known_zeros == u64::MAX
            };
            if identity {
                unions.push((class, operand));
                return;
            }
        }
        if matches!(node, ENode::Add(..) | ENode::Xor(..))
            && left.known_zeros | right.known_zeros == u64::MAX
        {
            equivs.push((class, ENode::Or(left_id, right_id)));
        }
    } else if let ENode::AndMask(operand, width) | ENode::Zext(operand, width) = node
        && node.valid_projection_width()
        && width < 64
        && !get(operand).sanitize().known_zeros >> width == 0
    {
        unions.push((class, operand))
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
        let mut graph = AeGraph::with_capacity(8);
        let input = graph.add(ENode::External(VirtualRegisterId(0)));
        graph.refine_value_range(input, ValueRange::new(128, 300).unwrap());
        for node in [ENode::AndMask(input, 8), ENode::Zext(input, 8)] {
            let byte = graph.add(node);
            assert_eq!(graph.value_range(byte), ValueRange::new(0, 255));
            let high_bit = graph.add(ENode::ShrUImm(byte, 7));
            let mut equivs = Vec::new();
            collect(&graph, &mut equivs, &mut Vec::new());
            assert!(!equivs.iter().any(|&(class, _)| class == high_bit));
        }
    }

    #[test]
    fn shift_mask_chain_preserves_live_bits_and_folds_zero() {
        let mut graph = AeGraph::with_capacity(12);
        let input = graph.add(ENode::External(VirtualRegisterId(0)));
        let shifted = graph.add(ENode::ShlImm(input, 8));
        let high = graph.add(ENode::Const(!0xff));
        let redundant = graph.add(ENode::And(shifted, high));
        let live = graph.add(ENode::AndMask(redundant, 9));
        let zero = graph.add(ENode::AndMask(live, 8));
        let mut equivs = Vec::new();
        let mut unions = Vec::new();
        collect(&graph, &mut equivs, &mut unions);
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
        super::super::rewrites::saturate(&mut graph, rows.rewrite_caps(&[], None), 4);
        assert_eq!(graph.find_const(redundant), graph.find_const(shifted));
        assert_ne!(graph.find_const(live), graph.find_const(shifted));
        assert_eq!(graph.const_val(zero), Some(0));
    }

    #[test]
    fn disjoint_fields_admit_or_but_overlapping_fields_can_carry() {
        let mut graph = AeGraph::with_capacity(12);
        let first = graph.add(ENode::External(VirtualRegisterId(0)));
        let second = graph.add(ENode::External(VirtualRegisterId(1)));
        graph.refine_value_range(second, ValueRange::new(0, 255).unwrap());
        let high_bits = graph.add(ENode::ShlImm(first, 8));
        let sum = graph.add(ENode::Add(high_bits, second));
        let xor = graph.add(ENode::Xor(high_bits, second));
        let overlap = graph.add(ENode::Add(first, second));
        let mut equivs = Vec::new();
        collect(&graph, &mut equivs, &mut Vec::new());
        for class in [sum, xor] {
            assert!(equivs.iter().any(|&(candidate, node)| candidate == class
                && matches!(node, ENode::Or(left, right) if (left, right) == (high_bits, second) || (left, right) == (second, high_bits))));
        }
        assert!(!equivs.iter().any(|&(class, _)| class == overlap));
    }

    #[test]
    fn known_one_and_zero_operands_eliminate_only_identities() {
        let mut graph = AeGraph::with_capacity(12);
        let input = graph.add(ENode::External(VirtualRegisterId(0)));
        let one = graph.add(ENode::Const(1));
        let odd = graph.add(ENode::Or(input, one));
        let redundant = graph.add(ENode::Or(odd, one));
        let flip = graph.add(ENode::Xor(odd, one));
        let zero = graph.add(ENode::AndMask(flip, 1));
        let identity = graph.add(ENode::Xor(input, zero));
        let mut unions = Vec::new();
        collect(&graph, &mut Vec::new(), &mut unions);
        assert!(unions.contains(&(redundant, odd)));
        assert!(unions.contains(&(identity, input)));
        assert!(!unions.iter().any(|&(candidate, _)| candidate == flip));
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
                    KnownBits::transfer(ENode::ExtractBits(input, shift, width), &[], |_| partial);
                for right in [ENode::ShrUImm(input, shift), ENode::ShrSImm(input, shift)] {
                    let shifted = KnownBits::transfer(right, &[], |_| partial);
                    let masked =
                        KnownBits::transfer(ENode::AndMask(input, width), &[], |_| shifted);
                    assert_eq!(field, masked, "shift {shift}, width {width}");
                }
            }
        }
    }

    #[test]
    fn shifts_preserve_unknown_sign_and_extension_clears_high_bits() {
        let input = EClassId(0);
        let unknown = |_| KnownBits::default();
        assert_eq!(
            KnownBits::transfer(ENode::ShrSImm(input, 63), &[], unknown),
            KnownBits::default()
        );
        let negative = |_| KnownBits {
            known_ones: 1 << 63,
            known_zeros: 0,
        };
        assert_eq!(
            KnownBits::transfer(ENode::ShrSImm(input, 63), &[], negative),
            KnownBits::constant(u64::MAX)
        );
        assert_eq!(
            KnownBits::transfer(ENode::ShrUImm(input, 63), &[], negative),
            KnownBits::constant(1)
        );
        assert_eq!(
            KnownBits::transfer(ENode::Zext(input, 8), &[], negative),
            KnownBits {
                known_zeros: !255,
                known_ones: 0
            }
        );
    }

    #[test]
    fn packed_movemask_pure_ops_propagate_zero_upper_bits_and_elide_redundant_zext() {
        let mut graph = AeGraph::with_capacity(8);
        let vector_reg = graph.add(ENode::External(VirtualRegisterId(0)));
        let movemask_node = graph
            .pure_node(
                selected_instructions::SelectedInstructionKind::PackedMovemaskU8x32Reg,
                super::super::egraph::RegFileClass::Gpr,
                &[vector_reg],
            )
            .expect("PackedMovemaskU8x32Reg is an always-total pure op");
        let movemask = graph.add(movemask_node);
        let redundant_zext32 = graph.add(ENode::Zext(movemask, 32));
        let narrow_zext16 = graph.add(ENode::Zext(movemask, 16));
        let mut unions = Vec::new();
        collect(&graph, &mut Vec::new(), &mut unions);
        assert!(
            unions.contains(&(redundant_zext32, movemask)),
            "32-bit zero extension of PackedMovemaskU8x32Reg must collapse to identity"
        );
        assert!(
            !unions
                .iter()
                .any(|&(candidate, _)| candidate == narrow_zext16),
            "16-bit zero extension of a 32-bit movemask must be preserved"
        );
    }

    #[test]
    fn fused_shifted_operands_keep_the_same_known_bits() {
        use selected_instructions::{ShiftDirection as Dir, ShiftedAluOp as Op};

        let first = EClassId(0);
        let second = EClassId(1);
        let fused = |operation, dir, shift| ENode::ShiftedAlu {
            op: operation,
            dir,
            lhs: first,
            rhs: second,
            shift,
        };
        // AArch64 selects this form before the graph sees the two operators.
        let intersect = |max| {
            KnownBits::transfer(fused(Op::BitwiseAnd, Dir::Left, 8), &[], |id| {
                KnownBits::from_bounds(0, if id == first { max } else { 255 })
            })
        };
        assert_eq!(intersect(255), KnownBits::constant(0));
        assert_eq!(intersect(256).known_zeros, !(1 << 8));

        let left = KnownBits::from_bounds(32, 63);
        let right = KnownBits::from_bounds(u64::MAX - 255, u64::MAX);
        let input = |id| if id == first { left } else { right };
        for shift in [1, 8, 31, 63] {
            for (dir, separate) in [
                (Dir::Left, ENode::ShlImm(second, shift)),
                (Dir::RightUnsigned, ENode::ShrUImm(second, shift)),
                (Dir::RightSigned, ENode::ShrSImm(second, shift)),
            ] {
                let shifted = KnownBits::transfer(separate, &[], input);
                for (operation, node) in [
                    (Op::Add, ENode::Add(first, second)),
                    (Op::Subtract, ENode::Sub(first, second)),
                    (Op::BitwiseAnd, ENode::And(first, second)),
                    (Op::BitwiseOr, ENode::Or(first, second)),
                    (Op::BitwiseXor, ENode::Xor(first, second)),
                ] {
                    let expected =
                        KnownBits::transfer(
                            node,
                            &[],
                            |id| {
                                if id == first { left } else { shifted }
                            },
                        );
                    assert_eq!(
                        KnownBits::transfer(fused(operation, dir, shift), &[], input),
                        expected
                    );
                    if dir == Dir::Left && operation == Op::Add {
                        let add = ENode::AddShiftedLeft {
                            base: first,
                            index: second,
                            shift,
                        };
                        assert_eq!(KnownBits::transfer(add, &[], input), expected);
                    }
                }
            }
        }
        assert_eq!(
            KnownBits::transfer(fused(Op::BitwiseAnd, Dir::Left, 64), &[], input),
            KnownBits::default()
        );
    }

    #[test]
    fn carry_facts_match_all_concrete_three_bit_additions() {
        for zeros_left in 0..8u64 {
            for ones_left in (0..8).filter(|value| value & zeros_left == 0) {
                for zeros_right in 0..8u64 {
                    for ones_right in (0..8).filter(|value| value & zeros_right == 0) {
                        let left_bits = KnownBits {
                            known_zeros: !7 | zeros_left,
                            known_ones: ones_left,
                        };
                        let right_bits = KnownBits {
                            known_zeros: !7 | zeros_right,
                            known_ones: ones_right,
                        };
                        let mut exact = KnownBits {
                            known_zeros: u64::MAX,
                            known_ones: u64::MAX,
                        };
                        for left_value in (0..8).filter(|value| {
                            value & zeros_left == 0 && value & ones_left == ones_left
                        }) {
                            for right_value in (0..8).filter(|value| {
                                value & zeros_right == 0 && value & ones_right == ones_right
                            }) {
                                exact.known_zeros &= !(left_value + right_value);
                                exact.known_ones &= left_value + right_value;
                            }
                        }
                        assert_eq!(left_bits.add(right_bits), exact);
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
        let mut graph = AeGraph::with_capacity(8);
        let input = graph.add(ENode::External(VirtualRegisterId(0)));
        let one = graph.add(ENode::Const(1));
        let even = graph.add(ENode::ShlImm(input, 1));
        let odd = graph.add(ENode::Sub(even, one));
        let low = graph.add(ENode::AndMask(odd, 8));
        // (2*x - 1) & 255 == (((2*x - 1) & 254) | 1).
        let mask = graph.add(ENode::Const(254));
        let masked_even = graph.add(ENode::And(odd, mask));
        assert!(graph.add_equivalent(low, ENode::Or(masked_even, one)));
        let shifted = graph.add(ENode::ShrUImm(low, 8));
        let parity = graph.add(ENode::AndMask(low, 1));
        let vec_zero = graph.add(ENode::VecZero);
        let mut equivs = Vec::new();
        collect(&graph, &mut equivs, &mut Vec::new());
        assert!(equivs.contains(&(shifted, ENode::Const(0))));
        assert!(equivs.contains(&(parity, ENode::Const(1))));
        assert!(!equivs.iter().any(|&(candidate, _)| candidate == vec_zero));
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

        let mut graph = AeGraph::with_capacity(16);
        let first = graph.add(ENode::External(VirtualRegisterId(0)));
        let second = graph.add(ENode::External(VirtualRegisterId(1)));
        let third = graph.add(ENode::External(VirtualRegisterId(2)));
        let one = graph.add(ENode::Const(1));

        // Positive twin: (z << 1) & 1 has all bits known zero, so Add(y, clean_zero) == y.
        let clean_even = graph.add(ENode::ShlImm(third, 1));
        let clean_zero = graph.add(ENode::AndMask(clean_even, 1));
        let clean_add = graph.add(ENode::Add(second, clean_zero));

        // Negative twin: (x << 1) & 1 says all bits are 0 while equivalent Or(x, 1) says bit 0 is 1.
        let even = graph.add(ENode::ShlImm(first, 1));
        let contradiction = graph.add(ENode::AndMask(even, 1));
        assert!(graph.add_equivalent(contradiction, ENode::Or(first, one)));
        let bad_add = graph.add(ENode::Add(second, contradiction));
        let bad_xor = graph.add(ENode::Xor(second, contradiction));
        let bad_and = graph.add(ENode::And(contradiction, second));
        let bad_or = graph.add(ENode::Or(second, contradiction));
        let bad_mask = graph.add(ENode::AndMask(contradiction, 8));

        let mut equivs = Vec::new();
        let mut unions = Vec::new();
        collect(&graph, &mut equivs, &mut unions);

        assert!(equivs.contains(&(clean_zero, ENode::Const(0))));
        assert!(unions.contains(&(clean_add, second)));

        for class in [contradiction, bad_add, bad_xor, bad_and, bad_or, bad_mask] {
            assert!(
                !equivs.iter().any(|&(candidate, _)| candidate == class),
                "unexpected equiv for contradictory class {class:?}: {equivs:?}"
            );
            assert!(
                !unions.iter().any(|&(candidate, _)| candidate == class),
                "unexpected union for contradictory class {class:?}: {unions:?}"
            );
        }
    }
}
