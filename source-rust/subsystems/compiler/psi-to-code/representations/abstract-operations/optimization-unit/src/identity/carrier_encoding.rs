// Encodes scalar types, integer carriers, structural arguments, access modes, and window roots into canonical identity bytes.

use super::{
    CanonicalBytes, IntegerSign, IntegerType, IntegerValue, NumericId, ScalarType,
    StructuralAccess, StructuralArgument, StructuralMultiplicity, StructuralParameterDeclaration,
    StructuralPathSegment, ValueBinding, structural_encoding::encode_structural_operation_result,
};
pub(super) fn encode_binding(bytes: &mut CanonicalBytes, binding: &ValueBinding) {
    bytes.id(binding.parameter);
    bytes.id(binding.argument);
    encode_scalar_type(bytes, binding.scalar_type);
}

pub(super) fn encode_optional_id<T: NumericId>(bytes: &mut CanonicalBytes, value: Option<&T>) {
    bytes.boolean(value.is_some());
    if let Some(value) = value {
        bytes.id(*value);
    }
}

pub(super) fn encode_optional<T>(
    bytes: &mut CanonicalBytes,
    value: Option<&T>,
    encode: impl Fn(&mut CanonicalBytes, &T),
) {
    bytes.boolean(value.is_some());
    if let Some(value) = value {
        encode(bytes, value);
    }
}

pub(super) fn encode_ids<T: NumericId>(bytes: &mut CanonicalBytes, ids: &[T]) {
    match bytes {
        CanonicalBytes::Digest(encoder) => {
            encoder.absorb_word(ids.len() as u64, 0x1010_2020_3030_4048);
            for id in ids {
                encoder.absorb_word(id.get(), 0x1010_2020_3030_4048);
            }
        }
        CanonicalBytes::Collect(_) => {
            bytes.len(ids.len());
            for id in ids {
                bytes.id(*id);
            }
        }
    }
}

pub(super) fn encode_abstract_result(
    bytes: &mut CanonicalBytes,
    result: abstract_operations::AbstractResult,
) {
    bytes.id(result.value);
    encode_scalar_type(bytes, result.scalar_type);
}

pub(super) fn encode_scalar_type(bytes: &mut CanonicalBytes, scalar_type: ScalarType) {
    crate::encode_scalar_type(
        bytes,
        scalar_type,
        |bytes, tag| bytes.u8(tag),
        encode_integer_type,
    )
}

fn encode_scalar_type_digest(
    encoder: &mut super::unit_encoding::FastDigest256,
    scalar_type: ScalarType,
) {
    crate::encode_scalar_type(
        encoder,
        scalar_type,
        |encoder, tag| encoder.absorb_word(u64::from(tag), 0x1010_2020_3030_4041),
        |encoder, integer_type| {
            use semantic_vocabulary::IntegerCarrier;
            let tag = match (integer_type.carrier(), integer_type.sign()) {
                (IntegerCarrier::Fixed, IntegerSign::Unsigned) => 1u64,
                (IntegerCarrier::Fixed, IntegerSign::Signed) => 2,
                (IntegerCarrier::Address, IntegerSign::Unsigned) => 3,
                (IntegerCarrier::Address, IntegerSign::Signed) => 4,
                (IntegerCarrier::Unbounded, IntegerSign::Signed) => 5,
                (IntegerCarrier::Unbounded, IntegerSign::Unsigned) => 6,
            };
            encoder.absorb_word(tag, 0x1010_2020_3030_4041);
            integer_type.write_width_identity(|part| encoder.absorb_bytes(part));
        },
    )
}

// @Volatile: integer carrier/sign tag bytes (1..=6) are part of the canonical
// `PsiOptimizationUnit` digest; changing them invalidates cached unit identities.
pub(super) fn encode_integer_type(bytes: &mut CanonicalBytes, integer_type: IntegerType) {
    use semantic_vocabulary::IntegerCarrier;
    bytes.u8(match (integer_type.carrier(), integer_type.sign()) {
        (IntegerCarrier::Fixed, IntegerSign::Unsigned) => 1,
        (IntegerCarrier::Fixed, IntegerSign::Signed) => 2,
        (IntegerCarrier::Address, IntegerSign::Unsigned) => 3,
        (IntegerCarrier::Address, IntegerSign::Signed) => 4,
        (IntegerCarrier::Unbounded, IntegerSign::Signed) => 5,
        (IntegerCarrier::Unbounded, IntegerSign::Unsigned) => 6,
    });
    // This fingerprints raw refinement/receiving metadata; it does not
    // establish executable closure. Keep scoped widths distinct while the
    // published native owner remains responsible for concrete carriers.
    integer_type.write_width_identity(|part| bytes.bytes(part));
}

pub(super) fn encode_integer_value(bytes: &mut CanonicalBytes, value: IntegerValue) {
    match value {
        IntegerValue::Unsigned(value) => {
            bytes.u8(1);
            bytes.u128(value);
        }
        IntegerValue::Signed(value) => {
            bytes.u8(2);
            bytes.u128(value as u128);
        }
    }
}

pub(super) fn encode_structural_parameter(
    bytes: &mut CanonicalBytes,
    parameter: &StructuralParameterDeclaration,
) {
    bytes.id(parameter.place);
    bytes.u32(parameter.position);
    bytes.id(parameter.structural_type);
    encode_multiplicity(bytes, parameter.multiplicity);
    encode_access(bytes, parameter.access);
    encode_ids(bytes, &parameter.qualifications);
    use super::structural_encoding::encode_projected_qualification_roster as roster;
    roster(bytes, &parameter.projected_qualifications);
    roster(bytes, &parameter.additional_input_qualifications);
}

pub(super) fn encode_structural_binding(
    bytes: &mut CanonicalBytes,
    binding: &abstract_operations::AbstractStructuralBinding,
) {
    bytes.id(binding.parameter);
    encode_structural_argument(bytes, &binding.argument);
}

pub(super) fn encode_structural_argument(
    bytes: &mut CanonicalBytes,
    argument: &StructuralArgument,
) {
    bytes.id(argument.place);
    bytes.slice(&argument.path, encode_structural_path_segment);
    encode_access(bytes, argument.access);
}

#[inline(always)]
pub(super) fn encode_structural_path_segment_digest(
    encoder: &mut super::unit_encoding::FastDigest256,
    segment: &StructuralPathSegment,
) {
    use semantic_vocabulary::structural_path_encoding::SegmentTag as Tag;
    const SEG_SALT: u64 = 0x5f37_59df_243f_6a89;
    const SEG_PAYLOAD_SALT: u64 = 0x94d0_49bb_1331_11eb;
    match segment {
        StructuralPathSegment::Field(field) => {
            encoder.absorb_word(((Tag::Field as u64) << 32) | u64::from(field.0), SEG_SALT);
        }
        StructuralPathSegment::FixedIndex(index) => {
            encoder.absorb_word(Tag::FixedIndex as u64, SEG_SALT);
            encoder.absorb_word(*index, SEG_PAYLOAD_SALT);
        }
        StructuralPathSegment::Referent => {
            encoder.absorb_word(Tag::Referent as u64, SEG_SALT);
        }
        StructuralPathSegment::FixedRange { start, end } => {
            encoder.absorb_word(Tag::FixedRange as u64, SEG_SALT);
            encoder.absorb_word(*start, SEG_PAYLOAD_SALT);
            encoder.absorb_word(*end, SEG_PAYLOAD_SALT);
        }
        StructuralPathSegment::RuntimeIndex { index, obligation } => {
            encoder.absorb_word(Tag::RuntimeIndex as u64, SEG_SALT);
            encoder.absorb_word(index.get(), SEG_PAYLOAD_SALT);
            encoder.absorb_word(obligation.get(), SEG_PAYLOAD_SALT);
        }
        StructuralPathSegment::Case(case) => {
            encoder.absorb_word(Tag::Case as u64, SEG_SALT);
            encoder.absorb_word(case.get(), SEG_PAYLOAD_SALT);
        }
        StructuralPathSegment::RepresentationView {
            structural_type,
            stored_scalar,
        } => {
            let has_scalar = u64::from(stored_scalar.is_some());
            encoder.absorb_word(
                (Tag::RepresentationView as u64) | (has_scalar << 8),
                SEG_SALT,
            );
            encoder.absorb_word(structural_type.get(), SEG_PAYLOAD_SALT);
            if let Some(scalar) = stored_scalar {
                encode_scalar_type_digest(encoder, *scalar);
            }
        }
        StructuralPathSegment::AllElements => {
            encoder.absorb_word(Tag::AllElements as u64, SEG_SALT);
        }
    }
}

pub(super) fn encode_structural_path_segment(
    bytes: &mut CanonicalBytes,
    segment: &StructuralPathSegment,
) {
    match bytes {
        CanonicalBytes::Digest(encoder) => encode_structural_path_segment_digest(encoder, segment),
        CanonicalBytes::Collect(_) => {
            terminal_psi::structural_path_encoding::encode_structural_path_segment(
                bytes,
                segment,
                CanonicalBytes::bytes,
                encode_scalar_type,
            );
        }
    }
}

// @Volatile: `None` encodes as 0 while `Some(_)` uses `encode_access`'s 1..=4
// tags, keeping optional and non-optional access encodings disjoint.
pub(super) fn encode_optional_access(bytes: &mut CanonicalBytes, access: Option<StructuralAccess>) {
    match access {
        Some(access) => encode_access(bytes, access),
        None => bytes.u8(0),
    }
}

pub(super) fn encode_access(bytes: &mut CanonicalBytes, access: StructuralAccess) {
    bytes.u8(match access {
        StructuralAccess::Owned => 1,
        StructuralAccess::SharedBorrow => 2,
        StructuralAccess::MutableBorrow => 3,
        StructuralAccess::WriteOnlyBorrow => 4,
    });
}

pub(super) fn encode_multiplicity(
    bytes: &mut CanonicalBytes,
    multiplicity: StructuralMultiplicity,
) {
    bytes.u8(match multiplicity {
        StructuralMultiplicity::Unrestricted => 1,
        StructuralMultiplicity::Affine => 2,
        StructuralMultiplicity::Linear => 3,
    });
}

pub(super) fn encode_window_root(
    bytes: &mut CanonicalBytes,
    root: &abstract_operations::StructuralScalarStoreDestination,
) {
    match root {
        abstract_operations::StructuralScalarStoreDestination::Parameter(parameter) => {
            bytes.u8(0);
            encode_structural_parameter(bytes, parameter);
        }
        abstract_operations::StructuralScalarStoreDestination::OwnedResult { producer, result } => {
            bytes.u8(1);
            bytes.id(*producer);
            encode_structural_operation_result(bytes, result);
        }
        abstract_operations::StructuralScalarStoreDestination::OwnedBlockParameter {
            block,
            parameter,
        } => {
            bytes.u8(2);
            bytes.id(*block);
            encode_structural_parameter(bytes, parameter);
        }
    }
}
