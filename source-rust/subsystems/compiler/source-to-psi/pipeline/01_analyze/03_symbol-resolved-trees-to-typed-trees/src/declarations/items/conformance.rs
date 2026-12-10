use crate::lowerer::name::{lower_name, lower_names};
use crate::lowerer::{Lowerer, declaration_exposure};
use crate::signatures::type_parameters::lower_type_parameters;
use crate::source_resolved::trait_definition::Conformance;
use arena::HandleSpan;
use diagnostics::{Diagnostic, TypingRefusalKind};

pub(crate) fn lower_conformance(
    lowerer: &mut Lowerer,
    conformance: &Conformance,
) -> Result<(), Diagnostic> {
    let symbol_resolved_trees = lowerer.source_trees;
    let conformance_exposure = declaration_exposure(conformance.is_public);
    let trait_definition = symbol_resolved_trees.trait_definition(conformance.trait_symbol);
    if trait_definition.is_some_and(|definition| definition.refines.is_some()) {
        return Err(Diagnostic::error(format!(
            "conformance target `{}` is a transparent refinement — a refinement bounds existing conformance evidence, it is not implemented directly",
            conformance.trait_name.as_str(),
        ))
        .with_refusal_kind(TypingRefusalKind::RefinementCannotBeImplemented));
    }
    crate::types::type_reference::retain_type_reference_selection(
        symbol_resolved_trees,
        &mut lowerer.typed_trees,
        &conformance.trait_name,
        conformance.trait_symbol,
        conformance_exposure,
        crate::declaration_selection::AuthoredDeclarationSelectionKind::TypeReference,
    )?;
    let source_type_parameters = conformance.type_parameters;
    // The conformance declares the lifetimes its trait arguments name, as in
    // `Write<'value> satisfies TryFrom<Request<@'value Pair>, ...>`, so it owns
    // their regions.
    let operands = lowerer.with_source_owner(conformance.symbol, |lowerer| {
        lowerer.with_type_reference_exposure(conformance_exposure, |lowerer| {
            crate::types::type_reference::lower_trait_arguments(
                lowerer,
                conformance.trait_symbol,
                conformance.arguments,
            )
        })
    })?;
    let arguments = lowerer
        .typed_trees
        .type_reference_table
        .insert_type_reference_handles(operands);
    let trait_lifetime_arguments = if conformance.trait_lifetime_arguments.is_empty() {
        Vec::new()
    } else {
        let mut ordinals = Vec::with_capacity(conformance.trait_lifetime_arguments.len());
        for argument in &conformance.trait_lifetime_arguments {
            let ordinal = conformance
                .lifetime_parameters
                .iter()
                .position(|parameter| parameter == argument)
                .ok_or_else(|| {
                    Diagnostic::error(format!(
                        "conformance `{}` target trait lifetime `'{}' does not name an in-scope conformance lifetime binder",
                        conformance
                            .alias
                            .as_ref()
                            .map_or("<unnamed-conformance>", |name| name.as_str()),
                        argument.as_str(),
                    ))
                    .with_refusal_kind(TypingRefusalKind::InvalidLifetimeArgument)
                })?;
            let ordinal = u32::try_from(ordinal).map_err(|_| {
                Diagnostic::error(format!(
                    "conformance `{}` target trait lifetime ordinal exceeds the compiler limit",
                    conformance
                        .alias
                        .as_ref()
                        .map_or("<unnamed-conformance>", |name| name.as_str()),
                ))
                .with_refusal_kind(TypingRefusalKind::InvalidLifetimeArgument)
            })?;
            ordinals.push(ordinal);
        }
        ordinals
    };
    let mut conformance = crate::source_state::trait_definition::Conformance {
        symbol: conformance.symbol,
        is_public: conformance.is_public,
        lifetime_parameters: lower_names(&conformance.lifetime_parameters),
        type_parameters: HandleSpan::empty(),
        trait_name: lower_name(&conformance.trait_name),
        trait_symbol: conformance.trait_symbol,
        trait_lifetime_arguments,
        arguments,
        alias: conformance.alias.as_ref().map(lower_name),
        rows: conformance
            .rows
            .iter()
            .map(|row| {
                crate::source_state::trait_definition::ConformanceRow {
            declaring_trait: row.declaring_trait,
            declaring_trait_name: lower_name(&row.declaring_trait_name),
            requirement: row.requirement,
            requirement_name: lower_name(&row.requirement_name),
            realization_machine: row.realization_machine,
            realization_state: row.realization_state,
            realization_name: lower_name(&row.realization_name),
            source: match row.source {
                crate::source_resolved::trait_definition::ConformanceRowSource::Inline => {
                    crate::source_state::trait_definition::ConformanceRowSource::Inline
                }
                crate::source_resolved::trait_definition::ConformanceRowSource::Reference => {
                    crate::source_state::trait_definition::ConformanceRowSource::Reference
                }
                crate::source_resolved::trait_definition::ConformanceRowSource::TraitDefault => {
                    crate::source_state::trait_definition::ConformanceRowSource::TraitDefault
                }
                crate::source_resolved::trait_definition::ConformanceRowSource::Synthesized => {
                    crate::source_state::trait_definition::ConformanceRowSource::Synthesized
                }
            },
        }
            })
            .collect(),
        value_identity: Default::default(),
    };
    conformance.type_parameters = lowerer
        .with_type_reference_exposure(conformance_exposure, |lowerer| {
            lower_type_parameters(lowerer, source_type_parameters)
        })?;
    conformance.value_identity = lowerer
        .typed_trees
        .implementation_value_identity(&conformance);
    lowerer.typed_trees.push_conformance(conformance);
    Ok(())
}
