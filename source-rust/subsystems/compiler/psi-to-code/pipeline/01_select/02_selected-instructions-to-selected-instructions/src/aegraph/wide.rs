//! Pure register operations on AVX2 vectors. Keep the immediate
//! in the node key, including for broadcasts of different lane widths.

use super::emit_rows::{KeyRow, is_untied};
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::RegisterClassId;
use selected_instructions::{SelectedConstraintKeys, SelectedInstructionKind as Kind};

/// Only exact integer operations support algebraic identities. Preserve operand
/// order for floating point, including min/max, NaNs and signed zero.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum WideAlgebra {
    Add,
    Sub,
    Mul,
    And,
    AndNot,
    Or,
    Xor,
    MinMax,
    Commutative,
    Ordered,
}

// The target shares a few constraint rows across many opcodes. Resolve each
// once and derive admission, hash payloads and re-emission from the same list.
// The number beside a row is its input count, excluding the result definition.
macro_rules! wide_forms {
    ($(
        $row:ident ($arity:literal) {
            $( $variant:ident => $kind:ident $({ $field:ident $(: $valid:pat)? })?, $algebra:ident; )+
        }
    )+) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
        pub(crate) enum WideOp {
            $($( $variant $({ $field: u8 })?, )+)+
        }

        impl WideOp {
            // This is a subset of the target's full instruction catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            pub(super) const fn from_kind(kind: Kind) -> Option<Self> {
                match kind {
                    $($( Kind::$kind $({ $field } $(if matches!($field, $valid))? )? =>
                        Some(Self::$variant $({ $field })?), )+)+
                    _ => None,
                }
            }

            pub(super) const fn kind(self) -> Kind {
                match self {
                    $($( Self::$variant $({ $field })? => Kind::$kind $({ $field })?, )+)+
                }
            }

            pub(super) const fn arity(self) -> usize {
                match self {
                    $($( Self::$variant $({ $field: _ })? )|+ => $arity, )+
                }
            }

            pub(super) const fn algebra(self) -> WideAlgebra {
                match self {
                    $($( Self::$variant $({ $field: _ })? => WideAlgebra::$algebra, )+)+
                }
            }

            pub(super) fn hash_key(self) -> u64 {
                // Hash-consing masks the low bits, so mix both the opcode
                // and its immediate there even for the smallest tables.
                enum Tag { $($( $variant, )+)+ }
                match self {
                    $($( Self::$variant $({ $field })? =>
                        Tag::$variant as u64 $( + 257 * u64::from($field) )?, )+)+
                }
            }
        }

        pub(super) struct WideRows<'env> {
            $( $row: Option<KeyRow<'env>>, )+
        }

        impl<'env> WideRows<'env> {
            pub(super) fn resolve(
                environment: &'env ValidatedTargetRegisterEnvironment,
                keys: &SelectedConstraintKeys,
            ) -> Self {
                let resolve = |key, uses: usize| {
                    let row = environment.constraint(key)?;
                    (is_untied(row, uses + 1)
                        && row.implicit_uses.is_empty()
                        && row.implicit_defs.is_empty())
                        .then_some((key, row))
                };
                Self {
                    $( $row: keys.$row.and_then(|key| resolve(key, $arity)), )+
                }
            }

            pub(super) fn row(&self, operation: WideOp) -> Option<KeyRow<'env>> {
                match operation {
                    $($( WideOp::$variant $({ $field: _ })? )|+ => self.$row, )+
                }
            }

            pub(super) fn class(&self) -> Option<RegisterClassId> {
                Some(self.packed_copy_256_reg?.1.operands[1].class)
            }
        }

        #[test]
        fn wide_forms_round_trip_with_canonical_pure_rows() {
            use register_environment::baseline_target_register_environment;
            use selected_instruction_analyses::machine_effects::machine_semantic_kind;
            let environment = baseline_target_register_environment(target::NativeTarget::linux_x64()).unwrap();
            let keys = environment.selected_keys();
            let rows = WideRows::resolve(&environment, &keys);
            for kind in [$($( Kind::$kind $({ $field: 1 })?, )+)+] {
                assert!(kind.effect().pure_packed_dce, "{kind:?}");
                let operation = WideOp::from_kind(kind).unwrap();
                assert_eq!(operation.kind(), kind);
                let (key, row) = rows.row(operation).unwrap();
                assert_eq!(Some(key), keys.for_semantic(machine_semantic_kind(kind)), "{kind:?}");
                assert_eq!(operation.arity() + 1, row.operands.len(), "{kind:?}");
                let expected = if operation.result_is_xmm() {
                    environment.constraint(keys.packed_copy_128_reg.unwrap()).unwrap().operands[1].class
                } else {
                    rows.class().unwrap()
                };
                assert_eq!(row.operands[operation.arity()].class, expected, "{kind:?}");
            }
        }
    };
}

// Keep multi-result dot products, tied VNNI operations and separately gated
// F16C conversions outside this AVX2/FMA3 set. Broadcast uses the GPR-to-YMM
// row shared with loads, but never admits a memory operation.
wide_forms! {
    packed_materialize_zero_256(0) {
        Zero => PackedMaterializeZero256, Ordered;
    }
    packed_load_256(1) {
        Broadcast => PackedBroadcastGpr256 { lane_bytes: 1 | 2 | 4 | 8 }, Ordered;
    }
    packed_copy_256_reg(1) {
        Copy => PackedCopy256Reg, Ordered;
        SraI16x16 => PackedSraI16x16Reg { count }, Ordered;
        SraI32x8 => PackedSraI32x8Reg { count }, Ordered;
        SllI16x16 => PackedSllI16x16Reg { count }, Ordered;
        SllI32x8 => PackedSllI32x8Reg { count }, Ordered;
        SrlI16x16 => PackedSrlI16x16Reg { count }, Ordered;
        SrlI32x8 => PackedSrlI32x8Reg { count }, Ordered;
        ConvertI32x8ToF32x8 => PackedConvertI32x8ToF32x8Reg, Ordered;
        WidenLowInLanesU8x32 => PackedWidenLowInLanesU8x32Reg, Ordered;
        WidenHighInLanesU8x32 => PackedWidenHighInLanesU8x32Reg, Ordered;
        AbsI8x32 => PackedAbsI8x32Reg, Ordered;
        AbsI16x16 => PackedAbsI16x16Reg, Ordered;
        AbsI32x8 => PackedAbsI32x8Reg, Ordered;
    }
    packed_splat_f32x8_reg(1) {
        SplatF32x8 => PackedSplatF32x8Reg, Ordered;
        WidenU8x16ToI16x16 => PackedWidenU8x16ToI16x16Reg, Ordered;
        WidenI16x8ToI32x8 => PackedWidenI16x8ToI32x8Reg, Ordered;
        WidenU8x8ToI32x8 => PackedWidenU8x8ToI32x8Reg, Ordered;
    }
    packed_extract_128_of_256_reg(1) {
        ExtractLow => PackedExtractLow128Of256Reg, Ordered;
        ExtractHigh => PackedExtractHigh128Of256Reg, Ordered;
    }
    packed_hsum_f32x8_to_f32_reg(1) {
        HorizontalSum => PackedHsumF32x8ToF32Reg, Ordered;
    }
    packed_insert_high_128_of_256_reg(2) {
        InsertHigh128Of256 => PackedInsertHigh128Of256Reg, Ordered;
    }
    packed_add_f32x8_reg(2) {
        AddF32x8 => PackedAddF32x8Reg, Ordered;
        CmpF32x8 => PackedCmpF32x8Reg { predicate: 0..=31 }, Ordered;
        AddI16x16 => PackedAddI16x16Reg, Add;
        AddI32x8 => PackedAddI32x8Reg, Add;
        AddI64x4 => PackedAddI64x4Reg, Add;
        AddU8x32 => PackedAddU8x32Reg, Add;
        SubI16x16 => PackedSubI16x16Reg, Sub;
        SubI32x8 => PackedSubI32x8Reg, Sub;
        SubI64x4 => PackedSubI64x4Reg, Sub;
        SubU8x32 => PackedSubU8x32Reg, Sub;
        SaturatingAddI8x32 => PackedSaturatingAddI8x32Reg, Add;
        SaturatingAddI16x16 => PackedSaturatingAddI16x16Reg, Add;
        SaturatingAddU8x32 => PackedSaturatingAddU8x32Reg, Add;
        SaturatingAddU16x16 => PackedSaturatingAddU16x16Reg, Add;
        SaturatingSubI8x32 => PackedSaturatingSubI8x32Reg, Sub;
        SaturatingSubI16x16 => PackedSaturatingSubI16x16Reg, Sub;
        SaturatingSubU8x32 => PackedSaturatingSubU8x32Reg, Sub;
        SaturatingSubU16x16 => PackedSaturatingSubU16x16Reg, Sub;
        MulI16x16 => PackedMulI16x16Reg, Mul;
        MulI32x8 => PackedMulI32x8Reg, Mul;
        MulHighI16x16 => PackedMulHighI16x16Reg, Mul;
        MulHighRoundScaleI16x16Raw => PackedMulHighRoundScaleI16x16RawReg, Mul;
        MaddI16x16ToI32x8 => PackedMaddI16x16ToI32x8Reg, Commutative;
        MulAddBytesU8I8SatToI16x16 => PackedMulAddBytesU8I8SatToI16x16Reg, Ordered;
        SadU8x32 => PackedSadU8x32Reg, Commutative;
        AndU8x32 => PackedAndU8x32Reg, And;
        AndNotU8x32 => PackedAndNotU8x32Reg, AndNot;
        OrU8x32 => PackedOrU8x32Reg, Or;
        XorU8x32 => PackedXorU8x32Reg, Xor;
        CmpGtI8x32 => PackedCmpGtI8x32Reg, Ordered;
        CmpGtI16x16 => PackedCmpGtI16x16Reg, Ordered;
        CmpGtI64x4 => PackedCmpGtI64x4Reg, Ordered;
        EqualU8x32 => PackedEqualU8x32Reg, Commutative;
        CmpEqI16x16 => PackedCmpEqI16x16Reg, Commutative;
        CmpEqI64x4 => PackedCmpEqI64x4Reg, Commutative;
        MinI8x32 => PackedMinI8x32Reg, MinMax;
        MaxI8x32 => PackedMaxI8x32Reg, MinMax;
        MinI16x16 => PackedMinI16x16Reg, MinMax;
        MaxI16x16 => PackedMaxI16x16Reg, MinMax;
        MinI32x8 => PackedMinI32x8Reg, MinMax;
        MaxI32x8 => PackedMaxI32x8Reg, MinMax;
        MinU8x32 => PackedMinU8x32Reg, MinMax;
        MaxU8x32 => PackedMaxU8x32Reg, MinMax;
        MinU16x16 => PackedMinU16x16Reg, MinMax;
        MaxU16x16 => PackedMaxU16x16Reg, MinMax;
        MinU32x8 => PackedMinU32x8Reg, MinMax;
        MaxU32x8 => PackedMaxU32x8Reg, MinMax;
        AlignRightBytesU8x32 => PackedAlignRightBytesU8x32Reg { count: 0..=15 }, Ordered;
        Permute2x128I16x16 => PackedPermute2x128I16x16Reg { imm }, Ordered;
        PermuteVarI32x8 => PackedPermuteVarI32x8Reg, Ordered;
        ShuffleBytesU8x32 => PackedShuffleBytesU8x32Reg, Ordered;
        BlendHalvesI256 => PackedBlendHalvesI256Reg, Ordered;
        PackI32x8ToI16x16 => PackedPackI32x8ToI16x16Reg, Ordered;
        PackInLanesI32x8ToI16x16 => PackedPackInLanesI32x8ToI16x16Reg, Ordered;
        NarrowI16x16ToU8x32 => PackedNarrowI16x16ToU8x32Reg, Ordered;
        NarrowPairInLanesI16x16ToU8x32 => PackedNarrowPairInLanesI16x16ToU8x32Reg, Ordered;
        UnpackLowBytesU8x32 => PackedUnpackLowBytesU8x32Reg, Ordered;
        UnpackHighBytesU8x32 => PackedUnpackHighBytesU8x32Reg, Ordered;
        UnpackLowWordsI16x16 => PackedUnpackLowWordsI16x16Reg, Ordered;
        UnpackHighWordsI16x16 => PackedUnpackHighWordsI16x16Reg, Ordered;
        UnpackLowDoublewordsI16x16 => PackedUnpackLowDoublewordsI16x16Reg, Ordered;
        UnpackHighDoublewordsI16x16 => PackedUnpackHighDoublewordsI16x16Reg, Ordered;
        UnpackLowQuadwordsI16x16 => PackedUnpackLowQuadwordsI16x16Reg, Ordered;
        UnpackHighQuadwordsI16x16 => PackedUnpackHighQuadwordsI16x16Reg, Ordered;
    }
    packed_sub_f32x8_reg(2) {
        SubF32x8 => PackedSubF32x8Reg, Ordered;
    }
    packed_mul_f32x8_reg(2) {
        MulF32x8 => PackedMulF32x8Reg, Ordered;
    }
    packed_fma_f32x8_reg(3) {
        FmaF32x8 => PackedFmaF32x8Reg, Ordered;
    }
    packed_mul_high_round_scale_i16x16_reg(2) {
        MulHighRoundScaleI16x16 => PackedMulHighRoundScaleI16x16Reg, Mul;
        AbsDiffI16x16 => PackedAbsDiffI16x16Reg, Commutative;
    }
    packed_binary_256_clobber_ymm0_3_reg(2) {
        MinF32x8 => PackedMinF32x8Reg, Ordered;
        MaxF32x8 => PackedMaxF32x8Reg, Ordered;
    }
    packed_unary_256_clobber_ymm0_3_reg(1) {
        ConvertF32x8ToI32x8Saturating => PackedConvertF32x8ToI32x8SaturatingReg, Ordered;
    }
}

impl WideOp {
    pub(super) const fn is_commutative(self) -> bool {
        use WideAlgebra::*;
        match self.algebra() {
            Add | Mul | And | Or | Xor | MinMax | Commutative => true,
            Sub | AndNot | Ordered => false,
        }
    }

    pub(super) const fn result_is_xmm(self) -> bool {
        matches!(
            self,
            Self::ExtractLow | Self::ExtractHigh | Self::HorizontalSum
        )
    }

    pub(super) const fn requires_fma(self) -> bool {
        matches!(self, Self::FmaF32x8)
    }
}

#[test]
fn wide_immediates_respect_encoding_limits_and_distinguish_nodes() {
    let broadcast = |lane_bytes| WideOp::from_kind(Kind::PackedBroadcastGpr256 { lane_bytes });
    assert_ne!(broadcast(2).unwrap(), broadcast(4).unwrap());
    assert!(broadcast(3).is_none());
    assert!(WideOp::from_kind(Kind::PackedAlignRightBytesU8x32Reg { count: 16 }).is_none());
    assert!(WideOp::from_kind(Kind::PackedCmpF32x8Reg { predicate: 32 }).is_none());
    assert!(WideOp::from_kind(Kind::PackedBroadcastLoad128To256 { byte_offset: 0 }).is_none());
}
