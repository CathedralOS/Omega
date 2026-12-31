// Select the result instruction for integer widens, exact casts, and representation views.

use legalized_operations::LegalizedScalarInstructionKind;

pub(crate) fn normalization(
    kind: &LegalizedScalarInstructionKind,
    scalar: semantic_vocabulary::ClosedScalarType,
) -> Option<selected_instructions::SelectedInstructionKind> {
    if let LegalizedScalarInstructionKind::ScalarRepresentationView { source_type, .. } = kind {
        let pair = terminal_semantics::ScalarRepresentationViewPair::classify(
            source_type.as_checking(),
            scalar.as_checking(),
        )?;
        if matches!(
            pair,
            terminal_semantics::ScalarRepresentationViewPair::ByteBoolean { .. }
        ) {
            return Some(
                selected_instructions::SelectedInstructionKind::MaterializeBooleanNotEqual,
            );
        }
        return Some(register_form_normalization(scalar));
    }
    let target = scalar.as_integer()?;
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
    )]
    let source = match kind {
        LegalizedScalarInstructionKind::IntegerWiden { source_type, .. }
            if source_type.as_checking().can_widen_to(target.as_checking()) =>
        {
            *source_type
        }
        LegalizedScalarInstructionKind::IntegerExactCast { source_type, .. } => *source_type,
        _ => return None,
    };
    // Native carriers include multiword integers. Their conversions belong
    // to wide_integer::try_emit and cannot alias a single register.
    if source.bits() > 64 || target.bits() > 64 {
        return None;
    }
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
        other @ semantic_vocabulary::ClosedScalarType::UnsizedBoolean
        | other @ semantic_vocabulary::ClosedScalarType::BooleanBits(_)
        | other @ semantic_vocabulary::ClosedScalarType::Integer(_)
        | other @ semantic_vocabulary::ClosedScalarType::Callable(_) => {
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
    fn single_register_conversions_require_strict_widening_and_matching_view_pairs() {
        let operand = ValueId::new(1).unwrap();
        let unsigned_byte = int(IntegerSign::Unsigned, 8);
        let signed_byte = int(IntegerSign::Signed, 8);
        let signed_nine = int(IntegerSign::Signed, 9);
        let unsigned_word = int(IntegerSign::Unsigned, 64);
        let wide = int(IntegerSign::Unsigned, 65);
        let widen = |source_type, target| {
            normalization(
                &LegalizedScalarInstructionKind::IntegerWiden {
                    operand,
                    source_type,
                },
                ClosedScalarType::Integer(target),
            )
        };
        assert_eq!(widen(unsigned_byte, unsigned_byte), None);
        assert_eq!(widen(signed_byte, signed_byte), None);
        assert_eq!(widen(unsigned_byte, signed_byte), None);
        assert_eq!(
            widen(unsigned_byte, signed_nine),
            Some(SelectedInstructionKind::CopyI64)
        );
        assert_eq!(widen(unsigned_word, wide), None);

        let exact_cast = |source_type, target| {
            normalization(
                &LegalizedScalarInstructionKind::IntegerExactCast {
                    operand,
                    source_type,
                    obligation: ObligationId::new(1).unwrap(),
                    accepted_fact: AcceptedObligationFactIdentity::from_bytes([1; 32]),
                },
                ClosedScalarType::Integer(target),
            )
        };
        assert_eq!(
            exact_cast(signed_byte, unsigned_byte),
            Some(SelectedInstructionKind::CopyI64)
        );
        assert_eq!(exact_cast(wide, unsigned_word), None);
        assert_eq!(exact_cast(unsigned_word, wide), None);

        let view = |source_type, target| {
            normalization(
                &LegalizedScalarInstructionKind::ScalarRepresentationView {
                    operand,
                    source_type,
                },
                target,
            )
        };
        let binary64 = ClosedScalarType::IeeeFloat(semantic_vocabulary::IeeeFloatFormat::Binary64);
        let word = ClosedScalarType::Integer(unsigned_word);
        assert_eq!(
            view(
                ClosedScalarType::Integer(unsigned_byte),
                ClosedScalarType::Integer(signed_byte)
            ),
            None
        );
        assert_eq!(
            view(
                ClosedScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                ClosedScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE)
            ),
            None
        );
        assert_eq!(view(binary64, binary64), None);
        assert_eq!(
            view(
                binary64,
                ClosedScalarType::Integer(int(IntegerSign::Signed, 32))
            ),
            None
        );
        assert_eq!(view(binary64, word), Some(SelectedInstructionKind::CopyI64));
        assert_eq!(view(word, binary64), Some(SelectedInstructionKind::CopyI64));
    }

    #[test]
    fn nonstandard_widths_preserve_their_exact_extension() {
        for integer in [int(IntegerSign::Signed, 9), int(IntegerSign::Unsigned, 24)] {
            let SelectedInstructionKind::ExtendIntegerWord(extension) =
                super::register_form_normalization(ClosedScalarType::Integer(integer))
            else {
                panic!("expected width-specific extension");
            };
            assert_eq!(u16::from(extension.bits()), integer.bits());
            assert_eq!(extension.is_signed(), integer.sign() == IntegerSign::Signed);
        }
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
                    source_type: ClosedScalarType::BooleanBits(
                        semantic_vocabulary::BooleanWidth::BYTE
                    ),
                },
                ClosedScalarType::Integer(i8_ty),
            ),
            Some(SelectedInstructionKind::SignExtendI8)
        );
        for byte in [u8_ty, i8_ty] {
            assert_eq!(
                normalization(
                    &LegalizedScalarInstructionKind::ScalarRepresentationView {
                        operand,
                        source_type: ClosedScalarType::Integer(byte),
                    },
                    ClosedScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                ),
                Some(SelectedInstructionKind::MaterializeBooleanNotEqual)
            );
        }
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
