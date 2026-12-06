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
    let narrower = if source.bits() < target.bits() {
        source
    } else {
        target
    };
    Some(
        crate::instruction_selection::selection::scalar_call_abi::integer_carrier_normalization(
            semantic_vocabulary::ClosedScalarType::Integer(narrower),
        ),
    )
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
