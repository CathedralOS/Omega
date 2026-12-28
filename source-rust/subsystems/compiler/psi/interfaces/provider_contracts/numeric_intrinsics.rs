// Boundary signature validation for compiler-known numeric intrinsic declarations.

// Numeric intrinsics must be plain, unattached, normally returning scalar callables
// with no structural parameters; only `FloatClass` returns a structural carrier.
pub fn validate_numeric_intrinsic_signature(
    boundary: &crate::BoundaryMachineDeclaration,
    structural_types: &[crate::StructuralTypeDeclaration],
) -> Result<(), &'static str> {
    use numerics::intrinsics::NumericResult;
    let Some(meaning) = boundary.numeric_intrinsic else {
        return Ok(());
    };
    let signature = meaning
        .signature()
        .ok_or("unsupported numeric intrinsic meaning")?;
    let expected_operand = semantic_vocabulary::ScalarType::from_numeric_type(signature.operand);
    if boundary.role != crate::BoundaryDeclarationRole::Callable
        || boundary.completion != crate::BoundaryCompletion::NormalReturn
        || boundary.attachment.is_some()
        || !boundary.structural_parameters.is_empty()
        || boundary.scalar_parameters.len() != signature.operand_count
        || boundary
            .scalar_parameters
            .iter()
            .any(|parameter| Some(*parameter) != expected_operand)
    {
        return Err("numeric intrinsic has a mismatched boundary parameter signature");
    }
    let result_matches = match (&boundary.result, signature.result) {
        (crate::BoundaryMachineResult::Scalar(result), NumericResult::Primitive(primitive)) => {
            Some(result.scalar_type)
                == semantic_vocabulary::ScalarType::from_numeric_type(primitive)
        }
        (crate::BoundaryMachineResult::Scalar(result), NumericResult::Boolean) => {
            result.scalar_type
                == semantic_vocabulary::ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                )
        }
        (crate::BoundaryMachineResult::Structural(result), NumericResult::FloatClass) => {
            crate::find_structural_type(structural_types, result.structural_type)
                .is_some_and(crate::StructuralTypeDeclaration::is_float_class_shape)
        }
        _ => false,
    };
    if !result_matches {
        return Err("numeric intrinsic has a mismatched boundary result signature");
    }
    Ok(())
}
