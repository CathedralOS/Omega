// Unit tests for packed vector SSA chunk selection.

use super::avx2_packed_input_chunk_bytes;
use legalized_operations::LegalizedScalarInstructionKind;
use semantic_vocabulary::{
    PackedFloatBinaryOperation as FloatBinary, PackedFloatUnaryOperation as FloatUnary,
    PackedIntegerBinaryOperation as IntBinary, PackedIntegerUnaryOperation as IntUnary, PlaceId,
    StructuralTypeId,
};
use terminal_psi::{
    StructuralAccess, StructuralArgument, StructuralMultiplicity, StructuralOperationResult,
};

fn dummy_arg() -> StructuralArgument {
    StructuralArgument {
        place: PlaceId::new(1).expect("nonzero place"),
        access: StructuralAccess::SharedBorrow,
        path: Vec::new(),
    }
}

fn dummy_result() -> StructuralOperationResult {
    StructuralOperationResult {
        place: PlaceId::new(2).expect("nonzero place"),
        structural_type: StructuralTypeId::new(1).expect("nonzero type"),
        multiplicity: StructuralMultiplicity::Unrestricted,
        claims: Vec::new(),
        qualifications: Vec::new(),
        projected_qualifications: Vec::new(),
        additional_input_qualifications: Vec::new(),
        qualification_establishments: Vec::new(),
    }
}

#[test]
fn avx2_packed_input_chunk_bytes_matches_consumer_width() {
    let bit_and_i64x4 = LegalizedScalarInstructionKind::PackedIntegerBinary {
        result: dummy_result(),
        operation: IntBinary::BitAndI64x4,
        left: dummy_arg(),
        right: dummy_arg(),
    };
    assert_eq!(
        avx2_packed_input_chunk_bytes(&bit_and_i64x4, true),
        Some(32)
    );
    assert_ne!(
        avx2_packed_input_chunk_bytes(&bit_and_i64x4, true),
        Some(16)
    );

    let widen_u8x16 = LegalizedScalarInstructionKind::PackedIntegerUnary {
        result: dummy_result(),
        operation: IntUnary::WidenU8x16ToI16x16,
        source: dummy_arg(),
    };
    assert_eq!(avx2_packed_input_chunk_bytes(&widen_u8x16, true), Some(16));

    let concat_u8 = LegalizedScalarInstructionKind::PackedIntegerBinary {
        result: dummy_result(),
        operation: IntBinary::ConcatPairU8x16ToU8x32,
        left: dummy_arg(),
        right: dummy_arg(),
    };
    assert_eq!(avx2_packed_input_chunk_bytes(&concat_u8, true), Some(16));

    let f16_to_f32 = LegalizedScalarInstructionKind::PackedFloatUnary {
        result: dummy_result(),
        operation: FloatUnary::ConvertF16x8ToF32x8,
        source: dummy_arg(),
    };
    assert_eq!(avx2_packed_input_chunk_bytes(&f16_to_f32, true), Some(16));

    let movemask = LegalizedScalarInstructionKind::PackedIntegerUnary {
        result: dummy_result(),
        operation: IntUnary::MovemaskU8x32,
        source: dummy_arg(),
    };
    assert_eq!(avx2_packed_input_chunk_bytes(&movemask, true), Some(32));
    assert_eq!(avx2_packed_input_chunk_bytes(&movemask, false), Some(16));

    for memory_only in [
        LegalizedScalarInstructionKind::PackedIntegerBinary {
            result: dummy_result(),
            operation: IntBinary::BroadcastPairI16x4ToI16x16,
            left: dummy_arg(),
            right: dummy_arg(),
        },
        LegalizedScalarInstructionKind::PackedIntegerUnary {
            result: dummy_result(),
            operation: IntUnary::WidenU8x8ToI32x8,
            source: dummy_arg(),
        },
        LegalizedScalarInstructionKind::PackedFloatUnary {
            result: dummy_result(),
            operation: FloatUnary::SplatF32x8,
            source: dummy_arg(),
        },
        LegalizedScalarInstructionKind::PackedFloatBinary {
            result: dummy_result(),
            operation: FloatBinary::ConcatPairF32x4ToF32x8,
            left: dummy_arg(),
            right: dummy_arg(),
        },
    ] {
        assert_eq!(avx2_packed_input_chunk_bytes(&memory_only, true), None);
    }
}
