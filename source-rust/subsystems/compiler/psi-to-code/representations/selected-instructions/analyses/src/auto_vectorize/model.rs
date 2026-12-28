// Core data model for vectorizable loops: element domains, binary ops, base
// pointer sources, expression DAG nodes, loop candidates, and ISA/pass enums.

use super::*;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum ElementDomain {
    Int { elem_size: u8 },
    Float32,
}

impl ElementDomain {
    pub(super) fn elem_size(self) -> u8 {
        match self {
            Self::Int { elem_size } => elem_size,
            Self::Float32 => 4,
        }
    }

    pub(super) fn vector_lanes(self) -> u64 {
        16 / u64::from(self.elem_size())
    }

    pub(super) fn index_shift(self) -> u8 {
        match self.elem_size() {
            1 => 0,
            2 => 1,
            4 => 2,
            _ => unreachable!(),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum VectorBinaryOp {
    SaturatingAddU8,
    SaturatingSubU8,
    SaturatingAddI16,
    SaturatingSubI16,
    Difference {
        operation: absolute_difference::Operation,
        signed_term: bool,
    },
    AddU8x16,
    SubU8x16,
    BitAndU8x16,
    BitOrU8x16,
    BitXorU8x16,
    AddI16x8,
    SubI16x8,
    MulI16x8,
    AddU32x4,
    SubI32x4,
    MulI32x4,
    BitAndU32x4,
    BitOrU32x4,
    BitXorU32x4,
    AddF32x4,
    SubF32x4,
    MulF32x4,
    MinU8x16,
    MaxU8x16,
    MinI8x16,
    MaxI8x16,
    MinI16x8,
    MaxI16x8,
    MinU16x8,
    MaxU16x8,
    MinI32x4,
    MaxI32x4,
    MinU32x4,
    MaxU32x4,
}

impl VectorBinaryOp {
    pub(super) fn integer(kind: SelectedInstructionKind, lane_bytes: u8) -> Option<Self> {
        use SelectedInstructionKind as Kind;
        use selected_instructions::SaturatingCarrier;
        match (kind, lane_bytes) {
            (
                Kind::SaturatingAdd {
                    carrier: SaturatingCarrier::U8,
                },
                1,
            ) => Some(Self::SaturatingAddU8),
            (
                Kind::SaturatingSubtract {
                    carrier: SaturatingCarrier::U8,
                },
                1,
            ) => Some(Self::SaturatingSubU8),
            (
                Kind::SaturatingAdd {
                    carrier: SaturatingCarrier::I16,
                },
                2,
            ) => Some(Self::SaturatingAddI16),
            (
                Kind::SaturatingSubtract {
                    carrier: SaturatingCarrier::I16,
                },
                2,
            ) => Some(Self::SaturatingSubI16),
            (Kind::WrappingAddI64 | Kind::ExactAddI64 { .. }, 1) => Some(Self::AddU8x16),
            (Kind::WrappingAddI64 | Kind::ExactAddI64 { .. }, 2) => Some(Self::AddI16x8),
            (Kind::WrappingAddI64 | Kind::ExactAddI64 { .. }, 4) => Some(Self::AddU32x4),
            (Kind::WrappingSubtractI64 | Kind::ExactSubtractI64 { .. }, 1) => Some(Self::SubU8x16),
            (Kind::WrappingSubtractI64 | Kind::ExactSubtractI64 { .. }, 2) => Some(Self::SubI16x8),
            (Kind::WrappingSubtractI64 | Kind::ExactSubtractI64 { .. }, 4) => Some(Self::SubI32x4),
            (Kind::WrappingMultiplyI64 | Kind::ExactMultiplyI64 { .. }, 2) => Some(Self::MulI16x8),
            (Kind::WrappingMultiplyI64 | Kind::ExactMultiplyI64 { .. }, 4) => Some(Self::MulI32x4),
            (Kind::BitwiseAndI64, 1 | 2) => Some(Self::BitAndU8x16),
            (Kind::BitwiseAndI64, 4) => Some(Self::BitAndU32x4),
            (Kind::BitwiseOrI64, 1 | 2) => Some(Self::BitOrU8x16),
            (Kind::BitwiseOrI64, 4) => Some(Self::BitOrU32x4),
            (Kind::BitwiseXorI64, 1 | 2) => Some(Self::BitXorU8x16),
            (Kind::BitwiseXorI64, 4) => Some(Self::BitXorU32x4),
            _ => None,
        }
    }

    pub(super) fn kind_and_key(
        self,
        constraints: &SelectedConstraintKeys,
    ) -> Option<(SelectedInstructionKind, RegisterConstraintKey)> {
        let keys = constraints;
        match self {
            Self::SaturatingAddU8 => Some((
                SelectedInstructionKind::PackedSaturatingAddU8x16Reg,
                keys.packed_saturating_add_u8x16_reg?,
            )),
            Self::SaturatingSubU8 => Some((
                SelectedInstructionKind::PackedSaturatingSubU8x16Reg,
                keys.packed_saturating_sub_u8x16_reg?,
            )),
            Self::SaturatingAddI16 => Some((
                SelectedInstructionKind::PackedSaturatingAddI16x8Reg,
                keys.packed_saturating_add_i16x8_reg?,
            )),
            Self::SaturatingSubI16 => Some((
                SelectedInstructionKind::PackedSaturatingSubI16x8Reg,
                keys.packed_saturating_sub_i16x8_reg?,
            )),
            Self::Difference { operation, .. } => operation.binary(constraints),
            Self::AddU8x16 => Some((
                SelectedInstructionKind::PackedAddU8x16Reg,
                keys.packed_add_u8x16_reg?,
            )),
            Self::SubU8x16 => Some((
                SelectedInstructionKind::PackedSubU8x16Reg,
                keys.packed_sub_u8x16_reg?,
            )),
            Self::BitAndU8x16 => Some((
                SelectedInstructionKind::PackedBitAndU8x16Reg,
                keys.packed_bit_and_u8x16_reg?,
            )),
            Self::BitOrU8x16 => Some((
                SelectedInstructionKind::PackedBitOrU8x16Reg,
                keys.packed_bit_or_u8x16_reg?,
            )),
            Self::BitXorU8x16 => Some((
                SelectedInstructionKind::PackedBitXorU64x2Reg,
                keys.packed_bit_xor_u64x2_reg?,
            )),
            Self::AddI16x8 => Some((
                SelectedInstructionKind::PackedAddI16x8Reg,
                keys.packed_add_i16x8_reg?,
            )),
            Self::SubI16x8 => Some((
                SelectedInstructionKind::PackedSubI16x8Reg,
                keys.packed_sub_i16x8_reg?,
            )),
            Self::MulI16x8 => Some((
                SelectedInstructionKind::PackedMulI16x8Reg,
                keys.packed_mul_i16x8_reg?,
            )),
            Self::AddU32x4 => Some((
                SelectedInstructionKind::PackedAddU32x4Reg,
                keys.packed_add_u32x4_reg?,
            )),
            Self::SubI32x4 => Some((
                SelectedInstructionKind::PackedSubI32x4Reg,
                keys.packed_sub_i32x4_reg?,
            )),
            Self::MulI32x4 => Some((
                SelectedInstructionKind::PackedMulI32x4Reg,
                keys.packed_mul_i32x4_reg?,
            )),
            Self::BitAndU32x4 => Some((
                SelectedInstructionKind::PackedBitAndU32x4Reg,
                keys.packed_bit_and_u32x4_reg?,
            )),
            Self::BitOrU32x4 => Some((
                SelectedInstructionKind::PackedBitOrU32x4Reg,
                keys.packed_bit_or_u32x4_reg?,
            )),
            Self::BitXorU32x4 => Some((
                SelectedInstructionKind::PackedBitXorU32x4Reg,
                keys.packed_bit_xor_u32x4_reg?,
            )),
            Self::AddF32x4 => Some((
                SelectedInstructionKind::PackedAddF32x4Reg,
                keys.packed_add_f32x4_reg?,
            )),
            Self::SubF32x4 => Some((
                SelectedInstructionKind::PackedSubF32x4Reg,
                keys.packed_sub_f32x4_reg?,
            )),
            Self::MulF32x4 => Some((
                SelectedInstructionKind::PackedMulF32x4Reg,
                keys.packed_mul_f32x4_reg?,
            )),
            Self::MinU8x16 => Some((
                SelectedInstructionKind::PackedMinU8x16Reg,
                keys.packed_min_u8x16_reg?,
            )),
            Self::MaxU8x16 => Some((
                SelectedInstructionKind::PackedMaxU8x16Reg,
                keys.packed_max_u8x16_reg?,
            )),
            Self::MinI8x16 => Some((
                SelectedInstructionKind::PackedMinI8x16Reg,
                keys.packed_min_i8x16_reg?,
            )),
            Self::MaxI8x16 => Some((
                SelectedInstructionKind::PackedMaxI8x16Reg,
                keys.packed_max_i8x16_reg?,
            )),
            Self::MinI16x8 => Some((
                SelectedInstructionKind::PackedMinI16x8Reg,
                keys.packed_min_i16x8_reg?,
            )),
            Self::MaxI16x8 => Some((
                SelectedInstructionKind::PackedMaxI16x8Reg,
                keys.packed_max_i16x8_reg?,
            )),
            Self::MinU16x8 => Some((
                SelectedInstructionKind::PackedMinU16x8Reg,
                keys.packed_min_u16x8_reg?,
            )),
            Self::MaxU16x8 => Some((
                SelectedInstructionKind::PackedMaxU16x8Reg,
                keys.packed_max_u16x8_reg?,
            )),
            Self::MinI32x4 => Some((
                SelectedInstructionKind::PackedMinI32x4Reg,
                keys.packed_min_i32x4_reg?,
            )),
            Self::MaxI32x4 => Some((
                SelectedInstructionKind::PackedMaxI32x4Reg,
                keys.packed_max_i32x4_reg?,
            )),
            Self::MinU32x4 => Some((
                SelectedInstructionKind::PackedMinU32x4Reg,
                keys.packed_min_u32x4_reg?,
            )),
            Self::MaxU32x4 => Some((
                SelectedInstructionKind::PackedMaxU32x4Reg,
                keys.packed_max_u32x4_reg?,
            )),
        }
    }
}

/// Canonical vector lane comparison producing an all-ones/all-zeros lane mask
/// for branchless `SelectI64` lowering.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum VectorCompareOp {
    EqU8,
    GtI8,
    EqI16,
    GtI16,
    EqU32,
    GtI32,
}

impl VectorCompareOp {
    pub(super) fn kind_and_key(
        self,
        constraints: &SelectedConstraintKeys,
    ) -> Option<(SelectedInstructionKind, RegisterConstraintKey)> {
        let keys = constraints;
        match self {
            Self::EqU8 => Some((
                SelectedInstructionKind::PackedCmpEqU8x16Reg,
                keys.packed_cmpeq_u8x16_reg?,
            )),
            Self::GtI8 => Some((
                SelectedInstructionKind::PackedCmpGtI8x16Reg,
                keys.packed_cmpgt_i8x16_reg?,
            )),
            Self::EqI16 => Some((
                SelectedInstructionKind::PackedCmpEqI16x8Reg,
                keys.packed_cmpeq_i16x8_reg?,
            )),
            Self::GtI16 => Some((
                SelectedInstructionKind::PackedCmpGtI16x8Reg,
                keys.packed_cmpgt_i16x8_reg?,
            )),
            Self::EqU32 => Some((
                SelectedInstructionKind::PackedCmpEqU32x4Reg,
                keys.packed_cmpeq_u32x4_reg?,
            )),
            Self::GtI32 => Some((
                SelectedInstructionKind::PackedCmpGtI32x4Reg,
                keys.packed_cmpgt_i32x4_reg?,
            )),
        }
    }

    pub(super) fn avx2_kind(self) -> Option<SelectedInstructionKind> {
        match self {
            Self::GtI8 => Some(SelectedInstructionKind::PackedCmpGtI8x32Reg),
            Self::EqI16 => Some(SelectedInstructionKind::PackedCmpEqI16x16Reg),
            Self::GtI16 => Some(SelectedInstructionKind::PackedCmpGtI16x16Reg),
            Self::EqU8 | Self::EqU32 | Self::GtI32 => None,
        }
    }

    pub(super) fn zmm_operation(self) -> selected_instructions::instructions::IntegerBinary512 {
        use selected_instructions::instructions::IntegerBinary512 as Binary;
        match self {
            Self::EqU8 => Binary::CmpEqByte,
            Self::GtI8 => Binary::CmpGtSignedByte,
            Self::EqI16 => Binary::CmpEqWord,
            Self::GtI16 => Binary::CmpGtSignedWord,
            Self::EqU32 => Binary::CmpEqDword,
            Self::GtI32 => Binary::CmpGtSignedDword,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum BasePointerSource {
    /// Load base pointer from a loop-invariant slice view descriptor (`[desc + 0]`).
    Descriptor { desc_vreg: VirtualRegisterId },
    /// Base pointer is already in a loop-invariant GPR.
    Direct { ptr_vreg: VirtualRegisterId },
    /// Fold the scalar store displacement into its invariant base once.
    Field {
        root: VirtualRegisterId,
        byte_offset: u32,
    },
}

impl BasePointerSource {
    // Address folding may leave a field displacement on an indexed instruction
    // instead of forming the projected pointer first. Preserve it exactly. The
    // disjoint-field proof must still match the recorded offset and root.
    pub(super) fn indexed_field(self, displacement: i32) -> Option<Self> {
        if displacement == 0 {
            return Some(self);
        }
        let Self::Direct { ptr_vreg } = self else {
            return None;
        };
        Some(Self::Field {
            root: ptr_vreg,
            byte_offset: displacement.try_into().ok()?,
        })
    }

    // Leave space in disp32 for the last transfer of a four-YMM group.
    pub(super) fn sib_displacement(self) -> i32 {
        match self {
            Self::Field { byte_offset, .. } if byte_offset <= i32::MAX as u32 - 3 * 32 => {
                byte_offset as i32
            }
            Self::Descriptor { .. } | Self::Direct { .. } | Self::Field { .. } => 0,
        }
    }

    pub(super) fn root_vreg(self) -> VirtualRegisterId {
        match self {
            Self::Descriptor { desc_vreg } => desc_vreg,
            Self::Direct { ptr_vreg } => ptr_vreg,
            Self::Field { root, .. } => root,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum UniformScalar {
    Gpr(VirtualRegisterId),
    Float32(VirtualRegisterId),
    Literal(u64),
}

#[derive(Clone, Copy)]
pub(super) struct BroadcastClasses {
    pub(super) gpr: RegisterClassId,
    pub(super) float32: Option<RegisterClassId>,
}

#[derive(Debug, Clone)]
pub(super) enum VecDagNode {
    Broadcast(UniformScalar),
    Widening(widening::Operation),
    Load {
        lane_bytes: u8,
        base: BasePointerSource,
        place: PlaceId,
        instruction: SelectedInstructionId,
        tap_elements: u32,
        offset_exact: bool,
    },
    SignExtend {
        input: usize,
        shift: u8,
    },
    Binary {
        op: VectorBinaryOp,
        lhs: usize,
        rhs: usize,
    },
    Select {
        compare: VectorCompareOp,
        cmp_lhs: usize,
        cmp_rhs: usize,
        when_true: usize,
        when_false: usize,
    },
}

/// A register comparison may still be a literal loop bound when selection
/// had to materialize a constant too large for the compare instruction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum LoopLimit {
    Register(VirtualRegisterId),
    Constant(u64),
}

impl LoopLimit {
    pub(super) fn unsigned(value: IntegerValue) -> Option<Self> {
        let IntegerValue::Unsigned(value) = value else {
            return None;
        };
        Some(Self::Constant(u64::try_from(value).ok()?))
    }
}

/// The scalar shift count may have been masked before the loop or in its
/// body. Preserve the word mask even though the final lanes are halfwords.
#[derive(Debug, Clone, Copy)]
pub(super) enum WordShift {
    Masked(VirtualRegisterId),
    LowFiveBits(VirtualRegisterId),
}

#[derive(Debug, Clone, Copy)]
pub(super) struct NarrowStore {
    pub(super) source: BasePointerSource, // 32-bit word input stream being narrowed.
    pub(super) source_displacement: u32, // Proven byte displacement from the source parameter root.
    pub(super) source_offset: Option<VirtualRegisterId>, // Optional loop-invariant element offset added to `iv` on the source load.
    pub(super) conversion: NarrowConversion, // Wrapping (with optional masked shift) or saturating clamp/scale.
}

#[derive(Debug, Clone, Copy)]
pub(super) enum NarrowConversion {
    Wrapping(Option<WordShift>),
    Saturating(saturating::Range, Option<saturating::Scale>),
}

impl NarrowStore {
    pub(super) fn is_byte(self) -> bool {
        matches!(
            self.conversion,
            NarrowConversion::Saturating(saturating::Range::UnsignedByte, _)
        )
    }
}

#[derive(Clone, Copy)]
pub(super) enum LoopOutput {
    Store {
        base: BasePointerSource,
        place: PlaceId,
        instruction: SelectedInstructionId,
    },
    Reduce(reduction::Reduction),
}

pub(super) struct VectorizableLoop {
    pub(super) header_block: SelectedBlockId,
    pub(super) reloads: usize, // Leading header base-reload instructions preserved before both vector and scalar paths.
    pub(super) latch: SelectedBlockId, // Final block in the loop chain whose terminator jumps back to `header_block`.
    pub(super) header_src_block: semantic_vocabulary::BlockId,
    pub(super) owner_op: OperationId, // Source operation id attached to synthesized vector blocks.
    pub(super) iv: VirtualRegisterId, // Unit-stride induction variable tested by the header branch.
    pub(super) limit: LoopLimit,      // Exclusive upper bound on `iv`.
    pub(super) domain: ElementDomain, // Lane type and element width of the vector loop.
    pub(super) output: LoopOutput, // Either a single disjoint destination store or a modular reduction.
    pub(super) dag: Vec<VecDagNode>, // Topologically ordered pure element computation DAG.
    pub(super) root: usize,        // Index into `dag` producing the stored or reduced lane value.
    pub(super) narrow: Option<NarrowStore>, // Present for 32-bit-to-16/8-bit narrowing stores.
    pub(super) widening: bool,     // True when loads are narrower than the destination store width.
}

impl VectorizableLoop {
    // Analysis has proved a pure lane DAG and disjoint streams, except
    // that a widening MAC can read its own destination before storing.
    // Reject every read of the written place, even a separate field.
    pub(super) fn can_repeat_stores(&self) -> bool {
        let LoopOutput::Store { place, .. } = self.output else {
            return false;
        };
        !self
            .dag
            .iter()
            .any(|node| matches!(node, VecDagNode::Load { place: source, .. } if *source == place))
    }

    // A store or accumulator consumes its inputs after the full DAG.
    // The same lifetimes price unrolling and protect destructive SSE operands.
    pub(super) fn last_uses(&self) -> Vec<usize> {
        if self.dag.is_empty() {
            return Vec::new();
        }
        let mut last_use = vec![0; self.dag.len()];
        for (position, node) in self.dag.iter().enumerate() {
            match *node {
                VecDagNode::Binary { lhs, rhs, .. } => {
                    last_use[lhs] = position;
                    last_use[rhs] = position;
                }
                VecDagNode::Select {
                    cmp_lhs,
                    cmp_rhs,
                    when_true,
                    when_false,
                    ..
                } => {
                    last_use[cmp_lhs] = position;
                    last_use[cmp_rhs] = position;
                    last_use[when_true] = position;
                    last_use[when_false] = position;
                }
                VecDagNode::Widening(mut operation) => {
                    for &input in operation.operands().iter() {
                        last_use[input] = position;
                    }
                }
                VecDagNode::SignExtend { input, .. } => last_use[input] = position,
                VecDagNode::Broadcast(_) | VecDagNode::Load { .. } => {}
            }
        }
        if let Some(slot) = last_use.get_mut(self.root) {
            *slot = self.dag.len();
        }
        if let LoopOutput::Reduce(sum) = self.output
            && let Some(multiplier) = sum.multiplier
            && let Some(slot) = last_use.get_mut(multiplier)
        {
            *slot = self.dag.len();
        }
        last_use
    }
}

/// Features here come from the deployment, never from the compiler host.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LoopIsa {
    Unavailable,
    Neon,
    X86(target::X86FeatureSet),
}

impl LoopIsa {
    pub fn for_target(
        profile: Option<target::TargetProfile>,
        features: target::X86FeatureSet,
    ) -> Self {
        use target::{TargetBaselineFeatures, TargetProfile};
        match profile {
            Some(TargetProfile::LinuxX64 | TargetProfile::MacosX64 | TargetProfile::WindowsX64) => {
                Self::X86(
                    features
                        .union(target::X86FeatureSet::BASELINE_X86_64)
                        .with_implied(),
                )
            }
            Some(profile)
                if matches!(target::target_profile_baseline_features(profile),
                Some(TargetBaselineFeatures::Aarch64(features)) if features.contains(target::Aarch64TargetFeature::Neon)) =>
            {
                Self::Neon
            }
            _ => Self::Unavailable,
        }
    }
}

/// Selection handles ordinary maps. Inlining and packed promotion can expose
/// signed conversions that were still calls at selection time.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum LoopPass {
    Selection {
        allow_vector128_copy: bool,
        isa: LoopIsa,
    },
    PromotedConversions {
        isa: LoopIsa,
    },
}

#[derive(Debug, Clone, Copy)]
pub enum VectorizationError {
    MissingConstraint(RegisterConstraintKey),
    MalformedLoop,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn domain_binary_op_and_base_pointer_helpers_match_contract() {
        assert_eq!(ElementDomain::Int { elem_size: 1 }.vector_lanes(), 16);
        assert_eq!(ElementDomain::Int { elem_size: 2 }.index_shift(), 1);
        assert_eq!(ElementDomain::Float32.elem_size(), 4);
        assert_eq!(ElementDomain::Float32.vector_lanes(), 4);
        assert_eq!(ElementDomain::Float32.index_shift(), 2);

        assert_eq!(
            VectorBinaryOp::integer(SelectedInstructionKind::WrappingAddI64, 1),
            Some(VectorBinaryOp::AddU8x16)
        );
        assert_eq!(
            VectorBinaryOp::integer(SelectedInstructionKind::WrappingMultiplyI64, 1),
            None
        );
        assert_eq!(
            VectorBinaryOp::integer(SelectedInstructionKind::WrappingMultiplyI64, 2),
            Some(VectorBinaryOp::MulI16x8)
        );
        assert_eq!(
            VectorBinaryOp::integer(SelectedInstructionKind::BitwiseXorI64, 2),
            Some(VectorBinaryOp::BitXorU8x16)
        );
        assert_eq!(
            VectorBinaryOp::integer(SelectedInstructionKind::BitwiseXorI64, 4),
            Some(VectorBinaryOp::BitXorU32x4)
        );

        let direct = BasePointerSource::Direct {
            ptr_vreg: VirtualRegisterId(3),
        };
        assert_eq!(direct.indexed_field(0), Some(direct));
        assert_eq!(direct.indexed_field(-4), None);
        let field = direct.indexed_field(16).expect("non-negative displacement");
        assert_eq!(field.root_vreg(), VirtualRegisterId(3));
        assert_eq!(field.sib_displacement(), 16);
        assert_eq!(field.indexed_field(4), None);

        let max_sib = BasePointerSource::Field {
            root: VirtualRegisterId(3),
            byte_offset: i32::MAX as u32 - 3 * 32,
        };
        assert_eq!(max_sib.sib_displacement(), i32::MAX - 3 * 32);
        let too_large = BasePointerSource::Field {
            root: VirtualRegisterId(3),
            byte_offset: i32::MAX as u32 - 3 * 32 + 1,
        };
        assert_eq!(too_large.sib_displacement(), 0);

        assert_eq!(
            LoopIsa::for_target(
                Some(target::TargetProfile::MacosArm64),
                target::X86FeatureSet::EMPTY
            ),
            LoopIsa::Neon
        );
        assert!(matches!(
            LoopIsa::for_target(
                Some(target::TargetProfile::LinuxX64),
                target::X86FeatureSet::EMPTY
            ),
            LoopIsa::X86(_)
        ));
        assert_eq!(
            LoopIsa::for_target(None, target::X86FeatureSet::EMPTY),
            LoopIsa::Unavailable
        );
    }

    #[test]
    fn can_repeat_stores_and_last_uses_track_places_and_reduction_multipliers() {
        let source_place = PlaceId::new(1).unwrap();
        let destination_place = PlaceId::new(2).unwrap();
        let direct = BasePointerSource::Direct {
            ptr_vreg: VirtualRegisterId(1),
        };
        let store_loop = VectorizableLoop {
            header_block: SelectedBlockId(0),
            reloads: 0,
            latch: SelectedBlockId(1),
            header_src_block: semantic_vocabulary::BlockId::new(1).unwrap(),
            owner_op: OperationId::new(1).unwrap(),
            iv: VirtualRegisterId(0),
            limit: LoopLimit::Constant(16),
            domain: ElementDomain::Int { elem_size: 4 },
            output: LoopOutput::Store {
                base: direct,
                place: destination_place,
                instruction: SelectedInstructionId(3),
            },
            dag: vec![
                VecDagNode::Load {
                    lane_bytes: 4,
                    base: direct,
                    place: source_place,
                    instruction: SelectedInstructionId(0),
                    tap_elements: 0,
                    offset_exact: true,
                },
                VecDagNode::Broadcast(UniformScalar::Literal(5)),
                VecDagNode::Binary {
                    op: VectorBinaryOp::AddU32x4,
                    lhs: 0,
                    rhs: 1,
                },
            ],
            root: 2,
            narrow: None,
            widening: false,
        };
        assert!(store_loop.can_repeat_stores());
        assert_eq!(store_loop.last_uses(), vec![2, 2, 3]);

        let mut self_read_loop = store_loop;
        self_read_loop.dag[0] = VecDagNode::Load {
            lane_bytes: 4,
            base: direct,
            place: destination_place,
            instruction: SelectedInstructionId(0),
            tap_elements: 0,
            offset_exact: true,
        };
        assert!(!self_read_loop.can_repeat_stores());

        let mut reduce_loop = self_read_loop;
        reduce_loop.output = LoopOutput::Reduce(reduction::Reduction {
            reloads: 0,
            accumulator: VirtualRegisterId(9),
            normalize: SelectedInstructionKind::CopyI64,
            multiplier: Some(1),
        });
        assert!(!reduce_loop.can_repeat_stores());
        assert_eq!(reduce_loop.last_uses(), vec![2, 3, 3]);
    }
}
