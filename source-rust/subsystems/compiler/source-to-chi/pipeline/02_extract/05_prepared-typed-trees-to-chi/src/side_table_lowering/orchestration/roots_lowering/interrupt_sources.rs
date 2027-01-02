// Resolve every source reference before the Chi handoff. Only a checked
// install operation may select one of these registrar candidates.
use super::*;
use chi_internal::handoff::{
    InterruptHelper, InterruptRegistrar, InterruptSelection, InterruptSources,
    SideTableLoweredConformanceMember,
};
use semantic_vocabulary::{BoundaryMachineId, StructuralTypeId};

pub(super) fn extract(
    context: &SideTableContext<'_>,
    members: &[SideTableLoweredConformanceMember],
) -> Result<InterruptSources, &'static str> {
    let mut sources = InterruptSources::default();
    completion_sources(context, members, &mut sources);
    for application in &context.interrupt_applications {
        let arguments = &application.arguments;
        let mut helpers = Vec::new();
        for &(index, binding) in &application.requirements {
            let definition = context
                .trait_definition(binding.owner)
                .ok_or("missing static interrupt helper trait")?;
            let signature = binding.signature;
            let selected = arguments
                .get(index)
                .and_then(|&arg| context.callback_machine(arg, arguments))
                .ok_or("static interrupt helper requires a closed machine")?;
            let requirement = crate::side_table_lowering::DeclaredBoundaryMethod::requirement_identity_for_signature(
                    context.syntax, definition, signature, &[]);
            helpers.push(InterruptHelper {
                selected,
                requirement: requirement.into(),
                owner: definition.name.as_str(context.syntax).into(),
            });
        }
        let recovery_record = if application.install {
            Some(recovery_record(context, arguments)?)
        } else {
            None
        };
        sources.selections.push(InterruptSelection {
            boundary: application.boundary,
            helpers,
            recovery_record,
        });
    }
    if sources
        .selections
        .iter()
        .any(|selection| selection.recovery_record.is_some())
    {
        for plan in &context.machine_plans {
            let Some(boundary) = plan
                .synthetic_spec
                .and_then(|index| context.synthetic_conformance_specs.get(index))
                .and_then(|provider| provider.boundary_id)
            else {
                continue;
            };
            sources.owners.push((plan.machine_id, boundary));
            if !sources.registrars.iter().any(|(id, _)| *id == boundary) {
                sources
                    .registrars
                    .push((boundary, registrar_operands(context, boundary)));
            }
        }
    }
    Ok(sources)
}

fn registrar_operands(
    context: &SideTableContext<'_>,
    registrar: BoundaryMachineId,
) -> Result<InterruptRegistrar, &'static str> {
    let mut handlers = Vec::new();
    let method = context
        .specialized_boundary_methods
        .iter()
        .find(|method| method.boundary_id == registrar)
        .ok_or("interrupt installer lost its selected registrar")?;
    let owner = context
        .trait_definition(method.requirement.owner)
        .ok_or("interrupt registrar lost its trait")?;
    let signature = context
        .syntax
        .items
        .state_signature(method.requirement.signature);
    for (index, parameter) in context
        .syntax
        .items
        .type_parameters(signature.type_parameters)
        .iter()
        .enumerate()
    {
        let syntax_trees::item::TypeParameterKind::Const { type_reference } = parameter.kind else {
            continue;
        };
        let Some(requirement) = context.callback_requirement(type_reference) else {
            continue;
        };
        let receiver = context
            .resolved
            .inherited_receiver(type_reference)
            .or_else(|| {
                context
                    .resolved
                    .type_symbol(context.dense_index, type_reference)
                    .filter(|&id| context.trait_definition(id).is_some())
            })
            .unwrap_or(requirement.owner);
        let mut inbounds = context.lowered_requirements.iter().filter(|row| {
            row.requirement.owner_symbol == receiver.raw()
                && row.requirement.same_signature(requirement.key())
        });
        let (Some(inbound), None) = (inbounds.next(), inbounds.next()) else {
            return Err("installed interrupt binder needs a unique inbound requirement");
        };
        let inbound_id = inbound.boundary;
        let selected = method
            .type_args
            .get(owner.type_parameters.len() + index)
            .and_then(|arg| context.callback_machine(*arg, &method.type_args))
            .ok_or("installed interrupt binder needs a closed handler body")?;
        let source = context
            .machine_plan(selected)
            .ok_or("installed handler lost its specialization")?
            .source;
        let handler = context
            .machine_decl(source)
            .ok_or("installed handler lost its declaration")?;
        let required_member = context
            .syntax
            .items
            .state_signature(requirement.signature)
            .name
            .as_str(context.syntax);
        // The receiver owns the calling policy even when a shared parent
        // declares the semantic entry. A sibling cannot supply this binder.
        let matches = match source {
            context::MachineSource::ConformanceMember {
                conformance_item, ..
            }
            | context::MachineSource::TraitDefault {
                conformance_item, ..
            } => {
                context.conformance_satisfies_trait(conformance_item, receiver)
                    && context
                        .conformance_requirement(source)
                        .and_then(|(_, req)| req)
                        == Some(requirement)
            }
            context::MachineSource::Item(_)
            | context::MachineSource::MathematicalEquation { .. } => context
                .syntax
                .items
                .satisfies_clauses(handler.satisfies)
                .iter()
                .any(|clause| {
                    context
                        .resolved
                        .satisfied_trait(clause.trait_name.source_span())
                        .is_some_and(|owner| context.trait_satisfies(owner, receiver))
                        && clause
                            .requirement
                            .as_ref()
                            .unwrap_or(&handler.name)
                            .as_str(context.syntax)
                            == required_member
                }),
        };
        if !matches {
            return Err(
                "installed handler does not satisfy its exact callback receiver and requirement",
            );
        }
        // Absence of a command is a positive statement by the receiver.
        // Consult the receiver's authenticated ancestry, never a marker
        // supplied by the completion implementation or a sibling entry.
        use language_core::bundled_files::BundledFile;
        use symbol_resolved_trees::side_table::SymbolId;
        let sources = context.sources.ok_or("missing interrupt contract source")?;
        let no_action = context
            .typed
            .qualifications
            .ancestry(receiver.raw())
            .any(|raw| {
                SymbolId::new(raw)
                    .and_then(|id| context.trait_definition(id))
                    .is_some_and(|parent| {
                        sources.bundled_core_file(parent.name.source_span().source_id)
                            == Some(BundledFile::CoreInterrupt)
                            && parent.name.as_str(context.syntax) == "NoDeviceAction"
                    })
            });
        let owner_name = context
            .trait_definition(receiver)
            .ok_or("missing receiver")?
            .name
            .as_str(context.syntax);
        let ordinal = handlers.len() as u32;
        handlers.push((
            context::LoweredNativeCallback {
                registrar_boundary: registrar,
                generic_formal_ordinal: index as u32,
                static_machine_ordinal: ordinal,
                binder_id: semantic_vocabulary::nominal_callback_binder_id(
                    owner.name.as_str(context.syntax),
                    ordinal,
                    parameter.name.as_str(context.syntax),
                ),
                native_ordinal: None,
                inbound_boundary: inbound_id,
                inbound_trait_symbol: receiver.raw(),
                inbound_owner_name: owner_name.into(),
                inbound_method_name: required_member.into(),
                body_machine: selected,
                body_span: Some(handler.name.source_span()),
            },
            no_action,
        ));
    }
    if handlers.is_empty() {
        return Err("interrupt registrar has no handler selections");
    }
    Ok(InterruptRegistrar {
        owner: owner.name.as_str(context.syntax).into(),
        handlers,
    })
}

// This x86 provider uses an IST-backed control block. Its final two
// arguments select a gate type and the exact policy applied to that type.
fn recovery_record(
    context: &SideTableContext<'_>,
    arguments: &[u32],
) -> Result<StructuralTypeId, &'static str> {
    let &[.., gate, policy] = arguments else {
        return Err("missing x86 recovery arguments");
    };
    let policy = context
        .static_conformance(policy)
        .and_then(|item| context.resolved.item_symbol(context.dense_index, item))
        .ok_or("interrupt recovery requires a fixed gate layout")?;
    let gate = typed_trees::side_table::TypeId::new(gate)
        .and_then(|ty| context.typed.type_pool.row(ty))
        .ok_or("interrupt recovery requires a closed gate type")?;
    let mut matching = context.layout_storage_records.iter().filter(|row| {
        row.value_symbol_id == gate.data_first
            && row.policy_symbol_id == policy.raw()
            && row.policy_const_args.is_empty()
    });
    let (Some(layout), None) = (matching.next(), matching.next()) else {
        return Err("recovery gate must identify one applied layout");
    };
    Ok(layout.record_id)
}

fn completion_sources(
    context: &SideTableContext<'_>,
    members: &[SideTableLoweredConformanceMember],
    output: &mut InterruptSources,
) {
    use language_core::core_vocabulary::{CoreVocabulary, CoreVocabularyCatalog};
    let Some(sources) = context.sources else {
        return;
    };
    for member in members {
        let Some(requirement) = member.requirement else {
            continue;
        };
        let signature = context.syntax.items.state_signature(
            syntax_trees::item::StateSignatureHandle::from_parts(
                requirement.signature_index,
                requirement.signature_generation,
            ),
        );
        let Some(file) = sources.bundled_core_file(signature.name.source_span().source_id) else {
            continue;
        };
        let Some(handle) = context.item_for_symbol(requirement.owner_symbol) else {
            continue;
        };
        let syntax_trees::item::Item::Trait(owner) = context.syntax.items.item(handle) else {
            continue;
        };
        let qualified = format!(
            "{}::{}",
            owner.name.as_str(context.syntax),
            signature.name.as_str(context.syntax)
        );
        if CoreVocabularyCatalog::classify_bundled(file, &qualified)
            != Some(CoreVocabulary::InterruptAcknowledgementCompletionComplete)
        {
            continue;
        }
        let installed_completion = context
            .item_for_symbol(member.conformance_symbol_id)
            .and_then(|handle| match context.syntax.items.item(handle) {
                syntax_trees::item::Item::Conformance(item) => item.alias.as_ref(),
                _ => None,
            })
            .is_some_and(|alias| {
                sources.bundled_core_file(alias.source_span().source_id)
                    == Some(language_core::bundled_files::BundledFile::CoreStaticInterrupt)
                    && alias.as_str(context.syntax) == "InstalledCompletion"
            });
        output
            .completions
            .push((member.machine_id, installed_completion));
    }
}
