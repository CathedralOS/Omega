// Recognizes and selects widening extensions, long multiplies, and widening multiply-accumulates for mixed-width vector loops.

use super::*;
use SelectedInstructionKind as Kind;

#[cfg(test)]
mod tests;

/// The source type fixes all three NEON forms. Keeping just the extension
/// in the DAG also prevents signed and unsigned products from mixing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::auto_vectorize) enum Extension {
    UnsignedByte,
    UnsignedByteToWord,
    SignedHalfword,
}

#[derive(Clone, Copy, Debug)]
pub(in crate::auto_vectorize) enum Operation {
    Extend(Extension, usize),
    Product(Extension, [usize; 2]),
    Accumulate(Extension, [usize; 3]),
}

impl Operation {
    pub(in crate::auto_vectorize) fn operands(&mut self) -> &mut [usize] {
        match self {
            Self::Extend(_, input) => std::slice::from_mut(input),
            Self::Product(_, inputs) => inputs,
            Self::Accumulate(_, inputs) => inputs,
        }
    }

    /// Each slot represents one vector of final results. Byte-to-word maps
    /// share a widened halfword register between two consecutive slots.
    pub(in crate::auto_vectorize) fn output_span(self, destination_bytes: u8) -> usize {
        match self {
            Self::Extend(Extension::UnsignedByte, _) => usize::from(destination_bytes / 2),
            Self::Extend(..) | Self::Product(..) | Self::Accumulate(..) => 1,
        }
    }

    pub(in crate::auto_vectorize) fn half_instruction(
        self,
        constraints: &SelectedConstraintKeys,
        high: bool,
    ) -> Option<(Kind, RegisterConstraintKey)> {
        let (low, key) = self.instruction(constraints)?;
        if !high {
            return Some((low, key));
        }
        use Extension::*;
        Some(match self {
            Self::Extend(UnsignedByte, _) => (
                Kind::PackedWidenHighU8x16ToI16x8Reg,
                constraints.packed_widen_high_u8x16_to_i16x8_reg?,
            ),
            Self::Extend(SignedHalfword, _) => (
                Kind::PackedWidenHighI16x8ToI32x4Reg,
                constraints.packed_widen_high_i16x8_to_i32x4_reg?,
            ),
            Self::Product(UnsignedByte, _) => (
                Kind::PackedWidenMulHighU8x16ToU16x8Reg,
                constraints.packed_widen_mul_high_u8x16_to_u16x8_reg?,
            ),
            Self::Product(SignedHalfword, _) => (Kind::PackedWidenMulHighI16x8ToI32x4Reg, key),
            Self::Accumulate(UnsignedByte, _) => (
                Kind::PackedWidenMulAddHighU8x16ToU16x8Reg,
                constraints.packed_widen_mul_add_high_u8x16_to_u16x8_reg?,
            ),
            Self::Accumulate(SignedHalfword, _) => {
                (Kind::PackedWidenMulAddHighI16x8ToI32x4Reg, key)
            }
            Self::Extend(UnsignedByteToWord, _)
            | Self::Product(UnsignedByteToWord, _)
            | Self::Accumulate(UnsignedByteToWord, _) => return None,
        })
    }

    pub(in crate::auto_vectorize) fn instruction(
        self,
        constraints: &SelectedConstraintKeys,
    ) -> Option<(Kind, RegisterConstraintKey)> {
        use Extension::*;
        let keys = constraints;
        Some(match self {
            Self::Extend(UnsignedByte, _) => (
                Kind::PackedWidenU8x8ToI16x8Reg,
                keys.packed_widen_u8x8_to_i16x8_reg?,
            ),
            Self::Extend(UnsignedByteToWord, _) => return None,
            Self::Extend(SignedHalfword, _) => (
                Kind::PackedWidenI16x4ToI32x4Reg,
                keys.packed_widen_i16x4_to_i32x4_reg?,
            ),
            Self::Product(UnsignedByte, _) => (
                Kind::PackedWidenMulU8x8ToU16x8Reg,
                keys.packed_abs_diff_i16x8_reg?,
            ),
            Self::Accumulate(UnsignedByte, _) => (
                Kind::PackedWidenMulAddU8x8ToU16x8Reg,
                keys.packed_mul_add_i16x8_reg?,
            ),
            Self::Product(SignedHalfword, _) => (
                Kind::PackedWidenMulI16x4ToI32x4Reg,
                keys.packed_widen_mul_i16x4_to_i32x4_reg?,
            ),
            Self::Accumulate(SignedHalfword, _) => (
                Kind::PackedWidenMulAddI16x4ToI32x4Reg,
                keys.packed_widen_mul_add_i16x4_to_i32x4_reg?,
            ),
            Self::Product(UnsignedByteToWord, _) | Self::Accumulate(UnsignedByteToWord, _) => {
                return None;
            }
        })
    }
}

fn extend(dag: &mut Vec<VecDagNode>, input: usize, extension: Extension) -> usize {
    let result = dag.len();
    dag.push(VecDagNode::Widening(Operation::Extend(extension, input)));
    result
}

pub(in crate::auto_vectorize) fn load(
    dag: &mut Vec<VecDagNode>,
    kind: Kind,
    bytes: u8,
    destination: Option<u8>,
) -> Option<usize> {
    use Extension::*;
    let input = dag.len() - 1;
    let Some(width) = destination else {
        return Some(input);
    };
    let signed = matches!(kind, Kind::LoadIndexed { signed: true, .. });
    match (bytes, width, signed) {
        _ if bytes == width => Some(input),
        (1, 2 | 4, false) => {
            // UXTL leaves each halfword in [0, 255], so SXTL is exact too.
            let halves = extend(dag, input, UnsignedByte);
            Some(if width == 2 {
                halves
            } else {
                extend(dag, halves, SignedHalfword)
            })
        }
        (2, 4, true) => Some(extend(dag, input, SignedHalfword)),
        // Selection can issue LDRH followed by SXTH. Refuse a raw halfword
        // that reaches a word operation or the store without that conversion.
        (2, 4, false) => Some(input),
        _ => None,
    }
}

pub(in crate::auto_vectorize) fn normalize(
    dag: &mut Vec<VecDagNode>,
    input: usize,
    bits: u8,
    signed: bool,
) -> Option<usize> {
    use Extension::*;
    use Operation::Extend;
    use VecDagNode::Widening;
    match (&dag[input], bits, signed) {
        (VecDagNode::Load { lane_bytes: 2, .. }, 16, true) => {
            Some(extend(dag, input, SignedHalfword))
        }
        (Widening(Extend(SignedHalfword, _)), 16, true) => Some(input),
        (Widening(Extend(SignedHalfword, halves)), 8 | 16, false)
            if matches!(dag[*halves], Widening(Extend(UnsignedByte, _))) =>
        {
            Some(input)
        }
        (Widening(Extend(UnsignedByte, _)), 8, false) => Some(input),
        // Normalizing the result of arithmetic at a narrower width is a
        // real truncation, even when the inputs came from that width.
        _ => None,
    }
}

fn fused(
    dag: &[VecDagNode],
    binary_op: VectorBinaryOp,
    left_operand: usize,
    right_operand: usize,
) -> Option<Operation> {
    use VecDagNode::Widening;
    use VectorBinaryOp as Binary;
    match binary_op {
        Binary::MulI16x8 | Binary::MulI32x4 => {
            let Widening(Operation::Extend(first, left)) = dag[left_operand] else {
                return None;
            };
            let Widening(Operation::Extend(second, right)) = dag[right_operand] else {
                return None;
            };
            (first == second).then_some(Operation::Product(first, [left, right]))
        }
        Binary::AddI16x8 | Binary::AddU32x4 => {
            for (product, accumulator) in
                [(left_operand, right_operand), (right_operand, left_operand)]
            {
                if let Widening(Operation::Product(extension, [left, right])) = dag[product] {
                    return Some(Operation::Accumulate(extension, [left, right, accumulator]));
                }
            }
            None
        }
        Binary::SaturatingAddU8
        | Binary::SaturatingSubU8
        | Binary::SaturatingAddI16
        | Binary::SaturatingSubI16
        | Binary::Difference { .. }
        | Binary::AddU8x16
        | Binary::SubU8x16
        | Binary::BitAndU8x16
        | Binary::BitOrU8x16
        | Binary::BitXorU8x16
        | Binary::SubI16x8
        | Binary::SubI32x4
        | Binary::BitAndU32x4
        | Binary::BitOrU32x4
        | Binary::BitXorU32x4
        | Binary::AddF32x4
        | Binary::SubF32x4
        | Binary::MulF32x4
        | Binary::MinU8x16
        | Binary::MaxU8x16
        | Binary::MinI8x16
        | Binary::MaxI8x16
        | Binary::MinI16x8
        | Binary::MaxI16x8
        | Binary::MinU16x8
        | Binary::MaxU16x8
        | Binary::MinI32x4
        | Binary::MaxI32x4
        | Binary::MinU32x4
        | Binary::MaxU32x4 => None,
    }
}

fn visit_inputs(node: &mut VecDagNode, mut visit: impl FnMut(&mut usize)) {
    match node {
        VecDagNode::Binary { lhs, rhs, .. } => {
            visit(lhs);
            visit(rhs);
        }
        VecDagNode::Select {
            cmp_lhs,
            cmp_rhs,
            when_true,
            when_false,
            ..
        } => {
            visit(cmp_lhs);
            visit(cmp_rhs);
            visit(when_true);
            visit(when_false);
        }
        VecDagNode::Widening(operation) => operation.operands().iter_mut().for_each(visit),
        VecDagNode::SignExtend { input, .. } => visit(input),
        VecDagNode::Load { .. } | VecDagNode::Broadcast(_) => {}
    }
}

enum LiveMask {
    Inline(u64),     // Fast path for DAGs with <= 64 nodes without heap allocation.
    Spill(Vec<u64>), // Fallback bitset for DAGs exceeding 64 nodes.
}

impl LiveMask {
    fn new(len: usize) -> Self {
        if len <= 64 {
            Self::Inline(0)
        } else {
            Self::Spill(vec![0; len.div_ceil(64)])
        }
    }

    fn set(&mut self, index: usize) {
        match self {
            Self::Inline(bits) => *bits |= 1u64 << index,
            Self::Spill(words) => words[index >> 6] |= 1u64 << (index & 63),
        }
    }

    fn contains(&self, index: usize) -> bool {
        match self {
            Self::Inline(bits) => ((bits >> index) & 1) != 0,
            Self::Spill(words) => ((words[index >> 6] >> (index & 63)) & 1) != 0,
        }
    }
}

/// Replace only matching extension pairs. Walk backwards from the store to
/// retain conversions and products that still have an independent user.
pub(in crate::auto_vectorize) fn select(
    dag: &mut Vec<VecDagNode>,
    root: usize,
    width: u8,
    constraints: &SelectedConstraintKeys,
    allow_fused: bool,
) -> Option<usize> {
    let raw = |node: &VecDagNode| matches!(node, VecDagNode::Load { lane_bytes, .. } if *lane_bytes < width);
    if raw(&dag[root]) {
        return None;
    }
    for index in 0..dag.len() {
        if !allow_fused
            && let VecDagNode::Widening(Operation::Extend(Extension::SignedHalfword, halves)) =
                dag[index]
            && let VecDagNode::Widening(Operation::Extend(Extension::UnsignedByte, bytes)) =
                dag[halves]
        {
            dag[index] =
                VecDagNode::Widening(Operation::Extend(Extension::UnsignedByteToWord, bytes));
            continue;
        }
        if let VecDagNode::Binary {
            op: binary_op,
            lhs,
            rhs,
        } = dag[index]
        {
            if raw(&dag[lhs]) || raw(&dag[rhs]) {
                return None;
            }
            if allow_fused
                && let Some(operation) = fused(dag, binary_op, lhs, rhs)
                && operation.instruction(constraints).is_some()
            {
                dag[index] = VecDagNode::Widening(operation);
            }
        }
    }
    let mut live = LiveMask::new(dag.len());
    live.set(root);
    let mut live_count = 0usize;
    for index in (0..dag.len()).rev() {
        if live.contains(index) {
            live_count += 1;
            visit_inputs(&mut dag[index], |input| live.set(*input));
        } else if matches!(dag[index], VecDagNode::Load { .. }) {
            // Don't bypass the alias and access checks for unused inputs.
            return None;
        }
    }
    if live_count == dag.len() {
        return Some(root);
    }
    let mut positions = vec![0; dag.len()];
    let mut retained = 0;
    for index in 0..dag.len() {
        if live.contains(index) {
            visit_inputs(&mut dag[index], |input| *input = positions[*input]);
            positions[index] = retained;
            dag.swap(retained, index);
            retained += 1;
        }
    }
    dag.truncate(retained);
    Some(positions[root])
}

#[cfg(test)]
mod select_tests {
    use super::*;
    use crate::auto_vectorize::tests::{TestLoopKind, build_loop_fixture};
    use target::NativeTarget;

    fn load_node(
        base: BasePointerSource,
        lane_bytes: u8,
        place: u64,
        instruction: u32,
    ) -> VecDagNode {
        VecDagNode::Load {
            lane_bytes,
            base,
            place: PlaceId::new(place).unwrap(),
            instruction: SelectedInstructionId(instruction),
            tap_elements: 0,
            offset_exact: true,
        }
    }

    #[test]
    fn select_skips_compaction_when_all_nodes_are_live_and_rejects_dead_loads() {
        let (_, _, constraints, _) =
            build_loop_fixture(NativeTarget::macos_arm64(), TestLoopKind::I32Copy);
        let base_a = BasePointerSource::Direct {
            ptr_vreg: VirtualRegisterId(1),
        };
        let base_b = BasePointerSource::Direct {
            ptr_vreg: VirtualRegisterId(2),
        };

        // 1. All-live DAG returns `Some(root)` without reordering or dropping nodes.
        let mut live_dag = vec![
            load_node(base_a, 4, 1, 1),
            load_node(base_b, 4, 2, 2),
            VecDagNode::Binary {
                op: VectorBinaryOp::AddU32x4,
                lhs: 0,
                rhs: 1,
            },
        ];
        assert_eq!(select(&mut live_dag, 2, 4, &constraints, false), Some(2));
        assert_eq!(live_dag.len(), 3);

        // 2. Unused Load node fails closed even when `allow_fused == false`.
        let mut dead_load_dag = vec![
            load_node(base_a, 4, 1, 1),
            load_node(base_b, 4, 2, 2),
            VecDagNode::Broadcast(UniformScalar::Gpr(VirtualRegisterId(3))),
            VecDagNode::Binary {
                op: VectorBinaryOp::AddU32x4,
                lhs: 0,
                rhs: 2,
            },
        ];
        assert_eq!(select(&mut dead_load_dag, 3, 4, &constraints, false), None);

        // 3. Large DAG (> 64 nodes) exercises `LiveMask::Spill` and compacts dead broadcasts.
        let mut wide_dag = vec![load_node(base_a, 4, 1, 1)];
        for idx in 0..70u32 {
            wide_dag.push(VecDagNode::Broadcast(UniformScalar::Gpr(
                VirtualRegisterId(10 + idx),
            )));
        }
        wide_dag.push(VecDagNode::Binary {
            op: VectorBinaryOp::AddU32x4,
            lhs: 0,
            rhs: 70,
        });
        let new_root = select(&mut wide_dag, 71, 4, &constraints, false).unwrap();
        assert_eq!(new_root, 2);
        assert_eq!(wide_dag.len(), 3);
    }
}
