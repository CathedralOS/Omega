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
    bytes.len(ids.len());
    for id in ids {
        bytes.id(*id);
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
            bytes.bytes(&value.to_le_bytes());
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

pub(super) fn encode_structural_path_segment(
    bytes: &mut CanonicalBytes,
    segment: &StructuralPathSegment,
) {
    terminal_psi::structural_path_encoding::encode_structural_path_segment(
        bytes,
        segment,
        CanonicalBytes::bytes,
        encode_scalar_type,
    );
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
    root: &abstract_operations::StructuralWindowRoot,
) {
    match root {
        abstract_operations::StructuralWindowRoot::Parameter(parameter) => {
            bytes.u8(0);
            encode_structural_parameter(bytes, parameter);
        }
        abstract_operations::StructuralWindowRoot::OwnedResult { producer, result } => {
            bytes.u8(1);
            bytes.id(*producer);
            encode_structural_operation_result(bytes, result);
        }
        abstract_operations::StructuralWindowRoot::OwnedBlockParameter { block, parameter } => {
            bytes.u8(2);
            bytes.id(*block);
            encode_structural_parameter(bytes, parameter);
        }
    }
}
