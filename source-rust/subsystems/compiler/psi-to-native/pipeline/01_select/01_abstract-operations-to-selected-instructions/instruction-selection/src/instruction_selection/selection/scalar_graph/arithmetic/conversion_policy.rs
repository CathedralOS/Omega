use legalized_operations::LegalizedScalarInstructionKind;

pub(crate) fn normalization(
    kind: &LegalizedScalarInstructionKind,
    scalar: semantic_vocabulary::ClosedScalarType,
) -> Option<selected_instructions::SelectedInstructionKind> {
    if let LegalizedScalarInstructionKind::ScalarRepresentationView { source_type, .. } = kind {
        let from = *source_type;
        terminal_semantics::ScalarRepresentationViewPair::classify(
            from.as_checking(),
            scalar.as_checking(),
        )?;
        return Some(register_form_normalization(scalar));
    }
    let target = scalar.as_integer()?;
    let source = match kind {
        LegalizedScalarInstructionKind::IntegerWiden { source_type, .. }
            if source_type.as_checking().can_widen_to(target.as_checking()) =>
        {
            *source_type
        }
        LegalizedScalarInstructionKind::IntegerExactCast { source_type, .. } => *source_type,
        _ => return None,
    };
    if !crate::instruction_selection::native_geometry::exact_cast_has_native_carriers(
        source.as_checking(),
        target.as_checking(),
    ) {
        return None;
    }
    // Every <=64-bit Omega integer value already lives in its normalized 64-bit
    // carrier (zero-extended for unsigned, sign-extended for signed). Both
    // `IntegerWiden` and proof-checked `IntegerExactCast` preserve the exact
    // mathematical value within both source and target ranges, so the 64-bit
    // carrier representation is already identical and needs no re-extension.
    let _ = target;
    Some(selected_instructions::SelectedInstructionKind::CopyI64)
}

fn register_form_normalization(
    scalar_type: semantic_vocabulary::ClosedScalarType,
) -> selected_instructions::SelectedInstructionKind {
    match scalar_type {
        semantic_vocabulary::ClosedScalarType::IeeeFloat(
            semantic_vocabulary::IeeeFloatFormat::Binary32,
        ) => selected_instructions::SelectedInstructionKind::ZeroExtendU32,
        semantic_vocabulary::ClosedScalarType::IeeeFloat(
            semantic_vocabulary::IeeeFloatFormat::Binary64,
        ) => selected_instructions::SelectedInstructionKind::CopyI64,
        other => {
            crate::instruction_selection::selection::scalar_call_abi::integer_carrier_normalization(
                other,
            )
        }
    }
}

#[cfg(test)]
mod tests {
    use super::normalization;
    use legalized_operations::LegalizedScalarInstructionKind;
    use optimization_core::AcceptedObligationFactIdentity;
    use selected_instructions::SelectedInstructionKind;
    use semantic_vocabulary::{
        ClosedIntegerType, ClosedScalarType, IntegerSign, ObligationId, ValueId,
    };

    fn int(sign: IntegerSign, bits: u16) -> ClosedIntegerType {
        ClosedIntegerType::new(sign, bits).expect("valid closed integer")
    }

    #[test]
    fn widen_and_exact_cast_reuse_normalized_carrier_while_representation_view_reextends() {
        let operand = ValueId::new(1).expect("value");
        let u8_ty = int(IntegerSign::Unsigned, 8);
        let i8_ty = int(IntegerSign::Signed, 8);
        let i16_ty = int(IntegerSign::Signed, 16);
        let u64_ty = int(IntegerSign::Unsigned, 64);
        let i64_ty = int(IntegerSign::Signed, 64);

        // Widening keeps the exact already-normalized 64-bit bit pattern.
        assert_eq!(
            normalization(
                &LegalizedScalarInstructionKind::IntegerWiden {
                    operand,
                    source_type: u8_ty,
                },
                ClosedScalarType::Integer(u64_ty),
            ),
            Some(SelectedInstructionKind::CopyI64)
        );
        assert_eq!(
            normalization(
                &LegalizedScalarInstructionKind::IntegerWiden {
                    operand,
                    source_type: i8_ty,
                },
                ClosedScalarType::Integer(i64_ty),
            ),
            Some(SelectedInstructionKind::CopyI64)
        );
        assert_eq!(
            normalization(
                &LegalizedScalarInstructionKind::IntegerWiden {
                    operand,
                    source_type: u8_ty,
                },
                ClosedScalarType::Integer(i16_ty),
            ),
            Some(SelectedInstructionKind::CopyI64)
        );

        // Proof-checked exact casts stay within both ranges, so upper bits already match.
        let obligation = ObligationId::new(1).expect("obligation");
        let accepted_fact = AcceptedObligationFactIdentity::from_bytes([1; 32]);
        assert_eq!(
            normalization(
                &LegalizedScalarInstructionKind::IntegerExactCast {
                    operand,
                    source_type: u64_ty,
                    obligation,
                    accepted_fact,
                },
                ClosedScalarType::Integer(u8_ty),
            ),
            Some(SelectedInstructionKind::CopyI64)
        );
        assert_eq!(
            normalization(
                &LegalizedScalarInstructionKind::IntegerExactCast {
                    operand,
                    source_type: i64_ty,
                    obligation,
                    accepted_fact,
                },
                ClosedScalarType::Integer(i8_ty),
            ),
            Some(SelectedInstructionKind::CopyI64)
        );

        // Representation views can change carrier extension at the same width and must re-extend.
        let i32_ty = int(IntegerSign::Signed, 32);
        assert_eq!(
            normalization(
                &LegalizedScalarInstructionKind::ScalarRepresentationView {
                    operand,
                    source_type: ClosedScalarType::Boolean,
                },
                ClosedScalarType::Integer(i8_ty),
            ),
            Some(SelectedInstructionKind::SignExtendI8)
        );
        assert_eq!(
            normalization(
                &LegalizedScalarInstructionKind::ScalarRepresentationView {
                    operand,
                    source_type: ClosedScalarType::Integer(i8_ty),
                },
                ClosedScalarType::Boolean,
            ),
            Some(SelectedInstructionKind::ZeroExtendU8)
        );
        assert_eq!(
            normalization(
                &LegalizedScalarInstructionKind::ScalarRepresentationView {
                    operand,
                    source_type: ClosedScalarType::IeeeFloat(
                        semantic_vocabulary::IeeeFloatFormat::Binary32,
                    ),
                },
                ClosedScalarType::Integer(i32_ty),
            ),
            Some(SelectedInstructionKind::SignExtendI32)
        );
    }
}
