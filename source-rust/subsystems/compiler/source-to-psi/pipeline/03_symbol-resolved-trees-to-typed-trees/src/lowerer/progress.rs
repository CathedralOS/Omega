use crate::source_state as typed;
use diagnostics::{Diagnostic, TypingRefusalKind};
use source_declarations::ProgressPremise;
use source_declarations::ProgressSubject;
use source_declarations::TerminationGuarantee;
use source_declarations::TerminationInterface;
use typed::machine::resolve_satisfied_declaration;

pub(crate) fn normalize_trait_progress_premises(
    program: &mut typed::TypedTrees,
) -> Result<(), Diagnostic> {
    let mut signature_updates = program
        .traits()
        .iter()
        .flat_map(|trait_definition| program.trait_machine_signatures(trait_definition))
        .map(|signature| {
            let guarantee = if signature.termination_guarantee.promises_termination() {
                TerminationGuarantee::Terminates {
                    premises: authored_premises(
                        program,
                        program.state_signature_contracts(signature),
                        program.state_signature_parameters(signature),
                    )?,
                }
            } else {
                TerminationGuarantee::NoGuarantee
            };
            Ok((signature.symbol, guarantee))
        })
        .collect::<Result<Vec<_>, Diagnostic>>()?;

    // Several retained rosters may name the same symbol. Keep the first
    // authored update, as before, and copy only signatures that change.
    signature_updates.sort_by_key(|(symbol, _)| (symbol.arena_index(), symbol.generation()));
    signature_updates.dedup_by_key(|(symbol, _)| *symbol);
    let changes = program
        .tables
        .trait_machine_signatures
        .iter()
        .filter_map(|(handle, signature)| {
            let position = signature_updates
                .binary_search_by_key(
                    &(
                        signature.symbol.arena_index(),
                        signature.symbol.generation(),
                    ),
                    |(symbol, _)| (symbol.arena_index(), symbol.generation()),
                )
                .ok()?;
            let guarantee = &signature_updates[position].1;
            (signature.termination_guarantee != *guarantee).then_some((handle, guarantee))
        })
        .collect::<Vec<_>>();
    for (handle, guarantee) in changes {
        program
            .tables
            .trait_machine_signatures
            .get_mut(handle)
            .termination_guarantee = guarantee.clone();
    }

    Ok(())
}

pub(crate) fn normalize_machine_progress_premises(
    program: &mut typed::TypedTrees,
    machine_frontier: usize,
) -> Result<(), Diagnostic> {
    let authored_updates = program
        .machines()
        .iter()
        .skip(machine_frontier)
        .filter(|machine| {
            matches!(
                machine.termination_plan.interface,
                TerminationInterface::Published(TerminationGuarantee::Terminates { .. })
            )
        })
        .map(|machine| {
            let parameters = program
                .machine_states(machine)
                .first()
                .map(|state| program.state_parameters(state))
                .unwrap_or_default();
            let interface = TerminationInterface::Published(TerminationGuarantee::Terminates {
                premises: authored_premises(
                    program,
                    program.machine_contracts(machine),
                    parameters,
                )?,
            });
            Ok((machine.symbol, interface))
        })
        .collect::<Result<Vec<_>, Diagnostic>>()?;

    for position in machine_frontier..program.machines().len() {
        let machine = program.machines().at(position);
        if let Some((_, interface)) = authored_updates
            .iter()
            .find(|(symbol, _)| *symbol == machine.symbol)
        {
            program.machine_mut(position).termination_plan.interface = interface.clone();
        }
    }

    let inherited_updates = program
        .machines()
        .iter()
        .skip(machine_frontier)
        .filter(|machine| {
            !machine
                .termination_plan
                .interface
                .published()
                .is_some_and(TerminationGuarantee::promises_termination)
        })
        .map(|machine| Ok((machine.symbol, inherited_guarantee(program, machine)?)))
        .collect::<Result<Vec<_>, Diagnostic>>()?;
    for position in machine_frontier..program.machines().len() {
        let machine = program.machines().at(position);
        if let Some((_, Some(guarantee))) = inherited_updates
            .iter()
            .find(|(symbol, _)| *symbol == machine.symbol)
        {
            program.machine_mut(position).termination_plan.interface =
                TerminationInterface::Published(guarantee.clone());
        }
    }

    Ok(())
}

pub(crate) fn settle_machine_ranking_default(
    program: &typed::TypedTrees,
    symbols: &crate::source_symbols::SymbolTable,
    machine: &mut typed::machine::Machine,
) {
    if let Some(view) = pending_ranking_default(program, symbols, machine)
        && let Some(witness) = &mut machine.termination_plan.implementation_witness
    {
        witness.ranking_view = view;
        witness.view_path = view.canonical_path().unwrap_or_default().to_string();
    }
}

fn pending_ranking_default(
    program: &typed::TypedTrees,
    symbols: &crate::source_symbols::SymbolTable,
    machine: &typed::machine::Machine,
) -> Option<semantic_vocabulary::RankingViewId> {
    use semantic_vocabulary::RankingViewId;
    use typed::types::TypeReferenceNode;

    let witness = machine.termination_plan.implementation_witness.as_ref()?;
    if witness.ranking_view != RankingViewId::NULL
        || !witness.view_path.is_empty()
        || !witness.view_arguments.is_empty()
    {
        return None;
    }
    let custody = program.ranking_expression_custody_for(machine.symbol)?;
    // A tuple of subjects is not a carrier, so it declares no default
    // (termination.md, "Ranking"). Bounded distance and a lexicographic
    // product both rank a pair; the author names the one they mean.
    let [subject] = custody.subjects.as_slice() else {
        return None;
    };
    let subject = *subject;
    // Only the selected builtin length observation is nat-like. A field
    // named `length` does not acquire a ranking theory from that spelling.
    // All defaults are settled here, after typed subject custody exists;
    // resolution retains authored views without a competing recognizer.
    if let Some(member) = program.expression_table.member_node(subject)
        && member.case_variant.is_none()
        && member.selection
            == typed::expression::MemberSelection::CollectionMeasure(
                crate::declaration_selection::CollectionMeasure::Length,
            )
    {
        return Some(RankingViewId::NAT_DESCENDING);
    }
    let entry = program.machine_states(machine).first()?;
    let mut reference =
        ranking_subject_type(program, machine, program.state_parameters(entry), subject)?;
    let types = &program.type_reference_table;
    // The table bounds malformed cycles without imposing an arbitrary
    // nesting limit on valid reference/qualification shells.
    for _ in 0..types.type_reference_count() {
        if !types.contains_type_reference(reference) {
            return None;
        }
        match types.type_reference(reference) {
            TypeReferenceNode::Constrained { base_type, .. } => reference = *base_type,
            TypeReferenceNode::Reference { referee, .. } => reference = *referee,
            TypeReferenceNode::Slice { .. } | TypeReferenceNode::FixedArray { .. } => {
                return Some(RankingViewId::SLICE_LENGTH);
            }
            TypeReferenceNode::Named { symbol, .. }
                if matches!(
                    symbols.builtin_type_atom(*symbol),
                    Some(symbols::BuiltinTypeAtom::Integer(carrier)) if !carrier.is_signed()
                ) || symbols.builtin_type_atom(*symbol)
                    == Some(symbols::BuiltinTypeAtom::Address) =>
            {
                return Some(RankingViewId::NAT_DESCENDING);
            }
            TypeReferenceNode::Generic { base_symbol, .. }
                if symbols.integer_family(*base_symbol)
                    == Some(semantic_vocabulary::IntegerSign::Unsigned) =>
            {
                return Some(RankingViewId::NAT_DESCENDING);
            }
            _ => return None,
        }
    }
    None
}

fn ranking_subject_type(
    program: &typed::TypedTrees,
    machine: &typed::machine::Machine,
    parameters: arena::RootRows<'_, typed::signature::StateParameter>,
    expression: typed::expression::ExpressionHandle,
) -> Option<typed::types::TypeReferenceHandle> {
    match program.expression_table.expression(expression) {
        typed::expression::ExpressionNode::Name(path) => {
            if !path.symbol.is_valid() || path.head_symbol != path.symbol {
                return None;
            }
            parameters
                .iter()
                .find(|parameter| parameter.symbol == path.symbol)
                .map(|parameter| parameter.type_reference)
                .or_else(|| {
                    let parameter = program
                        .machine_type_parameters(machine)
                        .iter()
                        .find(|parameter| parameter.symbol == path.symbol)?;
                    match parameter.kind {
                        typed::data::TypeParameterKind::Value { type_reference }
                        | typed::data::TypeParameterKind::Const { type_reference } => {
                            Some(type_reference)
                        }
                        _ => None,
                    }
                })
        }
        typed::expression::ExpressionNode::Member(member) if member.case_variant.is_none() => {
            let receiver_type =
                ranking_subject_type(program, machine, parameters, member.receiver)?;
            let (data, substitution) = replay_subject_position(program, receiver_type, &[])?;
            let field = if member.selection.field_symbol().is_valid() {
                declared_field_with_symbol(program, data, member.selection.field_symbol())?
            } else {
                program.data_members(data).iter().find_map(|item| {
                    let field = item.as_field()?;
                    (field.name.as_str() == member.member.as_str()).then_some(field)
                })?
            };
            let mut field_type = field.type_reference;
            if let typed::types::TypeReferenceNode::Named { symbol, .. } =
                program.type_reference_table.type_reference(field_type)
                && let Some((_, argument)) = substitution
                    .iter()
                    .find(|(parameter, _)| parameter == symbol)
            {
                field_type = *argument;
            }
            Some(field_type)
        }
        _ => None,
    }
}

fn inherited_guarantee(
    program: &typed::TypedTrees,
    machine: &typed::machine::Machine,
) -> Result<Option<TerminationGuarantee>, Diagnostic> {
    for conformance in program.machine_trait_conformances(machine) {
        let Some(declaration) = resolve_satisfied_declaration(program, machine, conformance) else {
            continue;
        };
        let (mut guarantee, required_parameters, requirement_name) = match declaration {
            typed::machine::SatisfiedDeclaration::Trait { requirement, .. } => (
                requirement.termination_guarantee.clone(),
                program.state_signature_parameters(requirement),
                &requirement.name,
            ),
            typed::machine::SatisfiedDeclaration::TopLevelRequirement(requirement) => (
                requirement
                    .termination_plan
                    .interface
                    .published()
                    .cloned()
                    .unwrap_or(TerminationGuarantee::NoGuarantee),
                program
                    .machine_states(requirement)
                    .first()
                    .map(|state| program.state_parameters(state))
                    .unwrap_or_default(),
                &requirement.name,
            ),
            typed::machine::SatisfiedDeclaration::Operator(_) => continue,
        };
        if let TerminationGuarantee::Terminates { premises } = &mut guarantee {
            let actual_parameters = program
                .machine_states(machine)
                .first()
                .map(|state| program.state_parameters(state))
                .unwrap_or_default();
            for premise in premises {
                let Some(index) = crate::source_state::signature::state_parameter_position(
                    required_parameters,
                    premise.subject.root,
                ) else {
                    return Err(Diagnostic::error(format!(
                        "progress premise inherited by `{}` is not rooted in requirement `{}`'s parameter telescope",
                        machine.name, requirement_name
                    ))
                    .with_refusal_kind(TypingRefusalKind::ProgressPremiseInvalid));
                };
                let Some(actual) = actual_parameters.get(index) else {
                    return Err(Diagnostic::error(format!(
                        "progress premise inherited by `{}` has no corresponding implementation parameter at position {index}",
                        machine.name
                    ))
                    .with_refusal_kind(TypingRefusalKind::ProgressPremiseInvalid));
                };
                premise.subject.root = actual.symbol;
            }
        }
        return Ok(Some(guarantee));
    }
    Ok(None)
}

fn authored_premises(
    program: &typed::TypedTrees,
    contracts: arena::RootRows<'_, typed::signature::SignatureContract>,
    parameters: arena::RootRows<'_, typed::signature::StateParameter>,
) -> Result<Vec<ProgressPremise>, Diagnostic> {
    let mut premises = Vec::new();
    for contract in contracts
        .iter()
        .filter(|contract| contract.kind == typed::signature::SignatureContractKind::Requires)
    {
        for fact in program.proof_facts.span_or_empty(contract.facts) {
            let Some(membership) = fact.as_membership() else {
                continue;
            };
            let Some(domain) = program.domain_definition(membership.domain_symbol) else {
                continue;
            };
            if domain.classification != Some(language_core::DomainClassification::ProgressProfile) {
                continue;
            }
            let Some(subject) = subject_path(program, membership.value, parameters) else {
                return Err(Diagnostic::error(format!(
                    "progress premise for `{}` must name one identity-preserving parameter or field path",
                    domain.name
                ))
                .with_refusal_kind(TypingRefusalKind::ProgressPremiseInvalid));
            };
            let premise = ProgressPremise {
                profile: domain.semantic_id,
                subject,
            };
            if !premises.contains(&premise) {
                premises.push(premise);
            }
        }
    }
    Ok(premises)
}

fn subject_path(
    program: &typed::TypedTrees,
    expression: typed::expression::ExpressionHandle,
    parameters: arena::RootRows<'_, typed::signature::StateParameter>,
) -> Option<ProgressSubject> {
    match program.expression_table.expression(expression) {
        typed::expression::ExpressionNode::Name(path)
            if program
                .expression_table
                .name_path_members(path.members)
                .len()
                == 1 =>
        {
            let identifier = &program.expression_table.name_path_members(path.members)[0];
            let name = identifier.as_str();
            let root = parameters
                .iter()
                .find(|parameter| path.symbol.is_valid() && parameter.symbol == path.symbol)
                .or_else(|| {
                    parameters
                        .iter()
                        .find(|parameter| parameter.name.as_str() == name)
                })
                .map(|parameter| parameter.symbol)?;
            Some(ProgressSubject {
                root,
                projections: Vec::new(),
            })
        }
        typed::expression::ExpressionNode::Member(member) => {
            let mut subject = subject_path(program, member.receiver, parameters)?;
            let symbol = member
                .selection
                .field_symbol()
                .is_valid()
                .then_some(member.selection.field_symbol())
                .or_else(|| {
                    resolve_subject_member_symbol(
                        program,
                        &subject,
                        member.member.as_str(),
                        parameters,
                    )
                })?;
            subject.projections.push(symbol);
            Some(subject)
        }
        _ => None,
    }
}

fn resolve_subject_member_symbol(
    program: &typed::TypedTrees,
    subject: &ProgressSubject,
    member_name: &str,
    parameters: arena::RootRows<'_, typed::signature::StateParameter>,
) -> Option<symbols::SymbolHandle> {
    let parameter = parameters
        .iter()
        .find(|parameter| parameter.symbol == subject.root)?;
    let mut position = parameter.type_reference;
    let mut substitution = Vec::new();
    for projection in &subject.projections {
        let field = match replay_subject_position(program, position, &substitution) {
            Some((data, bound)) => {
                substitution = bound;
                declared_field_with_symbol(program, data, *projection)?
            }
            None => {
                substitution = Vec::new();
                crate::types::typing_queries::exact_declared_field(program, *projection)?
            }
        };
        position = field.type_reference;
    }

    let (data, _) = replay_subject_position(program, position, &substitution)?;
    program.data_members(data).iter().find_map(|member| {
        let field = member.as_field()?;
        (field.name.as_str() == member_name).then_some(field.symbol)
    })
}

fn replay_subject_position<'program>(
    program: &'program typed::TypedTrees,
    position: typed::types::TypeReferenceHandle,
    substitution: &[(symbols::SymbolHandle, typed::types::TypeReferenceHandle)],
) -> Option<(
    &'program typed::data::DataDefinition,
    Vec<(symbols::SymbolHandle, typed::types::TypeReferenceHandle)>,
)> {
    use typed::types::TypeReferenceNode;
    let mut reference = position;
    let mut substituted = Vec::new();
    loop {
        match program.type_reference_table.type_reference(reference) {
            TypeReferenceNode::Reference { referee, .. }
            | TypeReferenceNode::Constrained {
                base_type: referee, ..
            } => reference = *referee,
            TypeReferenceNode::Generic {
                base_symbol,
                arguments,
                ..
            } if base_symbol.is_valid() => {
                let data = program.data_definition_by_symbol(*base_symbol)?;
                let bound = program
                    .data_type_parameters(data)
                    .iter()
                    .map(|parameter| parameter.symbol)
                    .zip(
                        program
                            .type_reference_table
                            .type_reference_handles(*arguments)
                            .iter()
                            .copied(),
                    )
                    .collect();
                return Some((data, bound));
            }
            TypeReferenceNode::Named { symbol, .. } if symbol.is_valid() => {
                if !substituted.contains(symbol)
                    && let Some(argument) = substitution
                        .iter()
                        .find(|(parameter, _)| parameter == symbol)
                        .map(|(_, argument)| *argument)
                {
                    substituted.push(*symbol);
                    reference = argument;
                    continue;
                }
                let data = program.data_definition_by_symbol(*symbol)?;
                return Some((data, Vec::new()));
            }
            _ => return None,
        }
    }
}

fn declared_field_with_symbol<'program>(
    program: &'program typed::TypedTrees,
    data: &'program typed::data::DataDefinition,
    symbol: symbols::SymbolHandle,
) -> Option<&'program typed::data::DataField> {
    program
        .data_members(data)
        .iter()
        .find_map(|member| match member {
            typed::data::DataMember::Field(field) => (field.symbol == symbol).then_some(field),
            typed::data::DataMember::Variant(variant) => {
                program.data_payload_field_by_symbol(variant, symbol)
            }
        })
}
#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn progress_normalization_copies_only_changed_signatures_and_keeps_first_symbol_update() {
        let mut program = typed::TypedTrees::default();
        let changed_symbol = symbols::SymbolHandle::from_parts(3, 1);
        let unchanged_symbol = symbols::SymbolHandle::from_parts(4, 1);
        let stale = TerminationGuarantee::Terminates {
            premises: vec![ProgressPremise {
                profile: semantic_vocabulary::SemanticDomainId::NULL,
                subject: ProgressSubject {
                    root: changed_symbol,
                    projections: Vec::new(),
                },
            }],
        };
        let signatures = program.trait_machine_signatures.insert_many([
            typed::signature::StateSignature {
                symbol: changed_symbol,
                termination_guarantee: stale.clone(),
                ..Default::default()
            },
            typed::signature::StateSignature {
                symbol: unchanged_symbol,
                ..Default::default()
            },
            typed::signature::StateSignature {
                symbol: changed_symbol,
                ..Default::default()
            },
        ]);
        // The old loop updates every stored row with the first matching
        // symbol, including rows no longer selected by a trait roster.
        let detached = program
            .trait_machine_signatures
            .insert(typed::signature::StateSignature {
                symbol: changed_symbol,
                ..Default::default()
            });
        program.push_trait_definition(typed::trait_definition::TraitDefinition {
            machines: signatures,
            ..Default::default()
        });
        let predecessor = program.clone();
        normalize_trait_progress_premises(&mut program).unwrap();
        let normalized = TerminationGuarantee::Terminates {
            premises: Vec::new(),
        };
        for handle in [signatures.start(), signatures.handle_at(2), detached] {
            assert_eq!(
                program
                    .trait_machine_signatures
                    .get(handle)
                    .termination_guarantee,
                normalized
            );
            assert!(!std::ptr::eq(
                program.trait_machine_signatures.get(handle),
                predecessor.trait_machine_signatures.get(handle)
            ));
        }
        assert_eq!(
            predecessor
                .trait_machine_signatures
                .get(signatures.start())
                .termination_guarantee,
            stale
        );
        let unchanged = signatures.handle_at(1);
        assert!(std::ptr::eq(
            program.trait_machine_signatures.get(unchanged),
            predecessor.trait_machine_signatures.get(unchanged)
        ));
        let settled = program.clone();
        normalize_trait_progress_premises(&mut program).unwrap();
        for (handle, signature) in settled.trait_machine_signatures.iter() {
            assert!(std::ptr::eq(
                signature,
                program.trait_machine_signatures.get(handle)
            ));
        }
    }
}
