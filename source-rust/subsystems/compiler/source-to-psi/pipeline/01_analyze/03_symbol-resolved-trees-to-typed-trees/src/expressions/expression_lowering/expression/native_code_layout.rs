use crate::declaration_selection::AuthoredDeclarationSelectionExposure as SelectionExposure;
use crate::source_resolved as resolved;
use crate::source_state as typed;
use diagnostics::{Diagnostic, TypingRefusalKind};
use symbols::SymbolKind;

pub(crate) fn lower_request(
    program: Option<&resolved::SymbolResolvedTrees>,
    target: &mut typed::TypedTrees,
    exposure: Option<SelectionExposure>,
    operands: &[resolved::expression::StaticMachineArgument],
    value_count: usize,
    evidence_count: usize,
) -> Result<typed::expression::NativeCodeLayoutRequest, Diagnostic> {
    if value_count != 0 || evidence_count != 0 || operands.len() != 1 {
        return Err(Diagnostic::error(
            "`code_layout` requires exactly one selected machine application and no value or evidence arguments",
        )
        .with_refusal_kind(TypingRefusalKind::LayoutQueryInvalid));
    }
    let operand = super::lower_static_machine_argument(program, target, exposure, &operands[0])?;
    let valid = program.is_some_and(|program| {
        operand.symbol.is_valid()
            && matches!(
                program.symbols.get(operand.symbol).kind,
                SymbolKind::Machine | SymbolKind::State | SymbolKind::MachineParameter
            )
    });
    if !valid || operand.const_literal.is_some() || operand.evidence_projection.is_some() {
        return Err(Diagnostic::error(
            "`code_layout` requires one exact executable machine application; data and proof-only declarations have no native realization",
        )
        .with_refusal_kind(TypingRefusalKind::LayoutQueryInvalid));
    }
    Ok(typed::expression::NativeCodeLayoutRequest {
        operand,
        discards_result: false,
    })
}

pub(crate) fn result_type(
    program: Option<&resolved::SymbolResolvedTrees>,
    target: &mut typed::TypedTrees,
) -> Result<typed::types::TypeReferenceHandle, Diagnostic> {
    let program = program.ok_or_else(|| {
        Diagnostic::error("native layout query requires its resolved core declarations")
            .with_refusal_kind(TypingRefusalKind::LayoutQueryInvalid)
    })?;
    let symbol = program
        .data_definitions
        .iter()
        .find(|data| {
            data.name.as_str() == "CodeLayout"
                && program.symbols.core_source(data.symbol)
                    == Some(language_core::core_vocabulary::CoreSource::CodeLayout)
        })
        .map(|data| data.symbol)
        .ok_or_else(|| {
            Diagnostic::error("native layout query lost its canonical core result declaration")
                .with_refusal_kind(TypingRefusalKind::LayoutQueryInvalid)
        })?;
    Ok(target
        .type_reference_table
        .find_named_type_reference(symbol)
        .unwrap_or_else(|| {
            target
                .type_reference_table
                .insert(typed::types::TypeReferenceNode::Named {
                    symbol,
                    name: typed::name::Identifier::generated_static("CodeLayout"),
                })
        }))
}
