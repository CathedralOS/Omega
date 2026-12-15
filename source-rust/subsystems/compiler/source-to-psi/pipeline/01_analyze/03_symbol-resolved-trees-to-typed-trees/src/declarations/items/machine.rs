use crate::contracts::invocations::lower_authored_invocations;
use crate::declaration_selection::AuthoredDeclarationSelectionExposure;
use crate::declaration_selection::AuthoredDeclarationSelectionKind;
use crate::declarations::items::state::{complete_state_body, lower_state_declaration};
use crate::expressions::expression::lower_expression_handle;
use crate::lowerer::Lowerer;
use crate::lowerer::name::{lower_name, lower_names};
use crate::signatures::type_parameters::lower_type_parameters;
use crate::source_resolved as resolved;
use crate::source_state as typed;
use crate::tables::resolved_expressions;
use crate::types::access_borrow_factory::access_borrow_factory;
use crate::types::type_reference::{
    lower_type_reference_into_table, retain_type_reference_selection,
};
use arena::HandleSpan;
use diagnostics::{Diagnostic, TypingRefusalKind};
use source_declarations::MachineSupplyMode;
use symbols::SymbolHandle;

pub(crate) mod generic_data {
    use crate::source_resolved::{SymbolResolvedTrees, machine::Machine, types::TypeReference};
    use diagnostics::{Diagnostic, TypingRefusalKind};

    pub(crate) fn is_derived(
        program: &SymbolResolvedTrees,
        machine: &Machine,
    ) -> Result<bool, Diagnostic> {
        let origin = &machine.generic_data_origin;
        if !origin.template_source.is_source_backed()
            && !origin.template.is_valid()
            && !origin.closed_owner.is_valid()
        {
            return Ok(false);
        }
        let template = program.machine(origin.template);
        let owner = program.data_definition_by_symbol(origin.closed_owner);
        let valid = origin.template_source.is_source_backed()
            && origin.template.is_valid()
            && origin.closed_owner.is_valid()
            && machine.attached_data_symbol == origin.closed_owner
            && template.zip(owner).is_some_and(|(template, owner)| {
                template.symbol != machine.symbol
                    && !template.generic_data_origin.template.is_valid()
                    && template.name.source_span() == origin.template_source.source_span()
                    && machine.name.source_span() == template.name.source_span()
                    && machine.is_public == template.is_public
                    && machine.supply_mode == template.supply_mode
                    && machine.type_parameters.is_empty()
                    && matches!(&owner.generic_instance, Some(TypeReference::Generic(application))
                if application.base_symbol == template.attached_data_symbol)
            });
        if valid {
            Ok(true)
        } else {
            Err(Diagnostic::error(
                "generic-data method lost its exact template and closed-owner derivation",
            )
            .with_refusal_kind(TypingRefusalKind::MachineDeclarationInvalid)
            .with_source_span(machine.name.source_span()))
        }
    }
}

pub(crate) fn lower_machine(
    lowerer: &mut Lowerer,
    machine: &resolved::machine::Machine,
) -> Result<(), Diagnostic> {
    if let Some(factory) = access_borrow_factory(lowerer.source_trees, machine.symbol)?
        && !lowerer
            .typed_trees
            .access_borrow_factories
            .contains(&factory)
    {
        lowerer.typed_trees.access_borrow_factories.push(factory);
    }
    let derived = generic_data::is_derived(lowerer.source_trees, machine)?;
    let exposure = if derived {
        None
    } else {
        lowerer.type_reference_exposure
    };
    lowerer.with_source_owner(machine.symbol, |lowerer| {
        lowerer.with_type_reference_exposure(exposure, |lowerer| {
            let mut declaration = lower_machine_contents(lowerer, machine)?;
            // Checking a body can instantiate a field type that names one of
            // this machine's lifetimes. Publish the signature before checking it.
            let completed_header =
                if machine.body_status == resolved::machine::MachineBodyStatus::Complete {
                    let position = lowerer.typed_trees.machines().len();
                    lowerer.typed_trees.push_machine(declaration.clone());
                    complete_machine_body(lowerer, machine, &mut declaration)?;
                    Some(position)
                } else {
                    None
                };
            if !derived
                && let Some(view) = lower_token_binding_view(lowerer, machine, &declaration)?
            {
                lowerer.typed_trees.push_machine_token_binding(view);
            }
            if let Some(position) = completed_header {
                lowerer.typed_trees.set_machine(position, declaration);
            } else {
                lowerer.typed_trees.push_machine(declaration);
            }
            Ok(())
        })
    })
}

fn lower_token_binding_view(
    lowerer: &mut Lowerer,
    machine: &resolved::machine::Machine,
    typed_machine: &typed::machine::Machine,
) -> Result<Option<typed::operator::OperatorDefinition>, Diagnostic> {
    let Some(spelling) = typed_machine.spelling else {
        return Ok(None);
    };
    let entry = lowerer
        .typed_trees
        .machine_states(typed_machine)
        .first()
        .ok_or_else(|| {
            Diagnostic::error(format!(
                "`{}` binds the fixed operator token `{}` but declares no entry state",
                typed_machine.name,
                spelling.symbol()
            ))
            .with_refusal_kind(TypingRefusalKind::MachineDeclarationInvalid)
        })?;
    let mut view = typed::operator::OperatorDefinition {
        is_public: typed_machine.is_public,
        is_boundary: matches!(
            typed_machine.supply_mode,
            MachineSupplyMode::Boundary | MachineSupplyMode::TopLevelRequirement
        ),
        symbol: typed_machine.symbol,
        name: Default::default(),
        lifetime_parameters: typed_machine.lifetime_parameters.clone(),
        type_parameters: typed_machine.type_parameters,
        parameters: entry.parameters,
        return_type: entry.return_type,
        contracts: typed_machine.contracts,
        spelling: Some(spelling),
        token_count: 0,
        home_domain: machine.attached_domain_symbol,
    };
    let leaf = machine
        .name
        .as_str()
        .rsplit("::")
        .next()
        .unwrap_or_default();
    if let Some(attached_data) = &typed_machine.attached_data {
        lowerer
            .typed_trees
            .push_operator_path_member(&mut view, attached_data.clone());
    }
    lowerer
        .typed_trees
        .push_operator_path_member(&mut view, typed::name::Identifier::generated(leaf));
    Ok(Some(view))
}

fn retain_attached_data_type_reference(lowerer: &mut Lowerer, symbol: SymbolHandle) {
    if !symbol.is_valid()
        || lowerer
            .typed_trees
            .type_reference_table
            .find_named_type_reference(symbol)
            .is_some()
    {
        return;
    }
    let Some(owner) = lowerer.source_trees.data_definition_by_symbol(symbol) else {
        return;
    };
    if !owner.type_parameters.is_empty() {
        return;
    }
    let name = lower_name(&owner.name);
    lowerer
        .typed_trees
        .type_reference_table
        .insert(typed::types::TypeReferenceNode::Named { symbol, name });
}

fn lower_machine_contents(
    lowerer: &mut Lowerer,
    machine: &resolved::machine::Machine,
) -> Result<typed::machine::Machine, Diagnostic> {
    if let Some(attached_data) = &machine.attached_data {
        retain_type_reference_selection(
            lowerer.source_trees,
            &mut lowerer.typed_trees,
            attached_data,
            machine.attached_data_symbol,
            lowerer.type_reference_exposure,
            AuthoredDeclarationSelectionKind::TypeReference,
        )?;
    }
    retain_attached_data_type_reference(lowerer, machine.attached_data_symbol);
    let mut typed_machine = typed::machine::Machine {
        lexical_region_origin: None,
        assembly_target_requirement: machine.assembly_target_requirement,
        symbol: machine.symbol,
        name: lower_name(&machine.name),
        attached_data: machine.attached_data.as_ref().map(lower_name),
        attached_data_symbol: machine.attached_data_symbol,
        attached_domain_symbol: machine.attached_domain_symbol,
        attached_data_application: typed::types::TypeReferenceHandle::invalid(),
        generic_data_template: machine.generic_data_origin.template,
        spelling: machine.spelling,
        is_public: machine.is_public,
        interface_exposure: machine.interface_exposure,
        supply_mode: machine.supply_mode,
        purpose: typed::machine::MachinePurpose::Runtime,
        body_is_present: machine.body_is_present,
        body_status: typed::machine::MachineBodyStatus::Deferred,
        structural_type_equations_pending: machine.structural_type_equations_pending,
        termination_plan: source_declarations::MachineTerminationPlan {
            interface: machine.termination_plan.interface.clone(),
            checked_summary: machine.termination_plan.checked_summary.clone(),
            implementation_witness: None,
        },
        service_reach_row: machine.service_reach_row,
        service_reach_is_installation_bound: machine.service_reach_is_installation_bound,
        admitted_same_stack_bytes: machine.admitted_same_stack_bytes,
        declares_no_crash_route: machine.declares_no_crash_route,
        suspends_keyword_source_spans: machine.suspends_keyword_source_spans.clone(),
        blocks_keyword_source_spans: machine.blocks_keyword_source_spans.clone(),
        lifetime_parameters: lower_names(&machine.lifetime_parameters),
        type_parameters: HandleSpan::empty(),
        declared_type_equations: HandleSpan::empty(),
        owned_data: HandleSpan::empty(),
        satisfies: HandleSpan::empty(),
        conformance_bounds: Vec::new(),
        invokes: HandleSpan::empty(),
        suspends: machine.suspends,
        blocks: machine.blocks,
        suspend_modality: machine.suspend_modality,
        block_modality: machine.block_modality,
        contracts: HandleSpan::empty(),
        states: HandleSpan::empty(),
    };

    typed_machine.type_parameters = lower_type_parameters(lowerer, machine.type_parameters)?;
    if machine.lexical_parent.is_valid() {
        let inherited =
            crate::signatures::lexical_context::enclosing_parameters(lowerer.source_trees, machine);
        if !inherited.is_empty() {
            // These are occurrences of their enclosing declaration's binders,
            // not new declarations. Reuse that owner's exact typed row, including
            // its schema/lifetime payload and original selection exposure.
            let mut parameters = inherited
                .into_iter()
                .map(|parameter| {
                    let trees = &lowerer.typed_trees;
                    let owner = trees
                        .symbols
                        .symbols()
                        .nodes()
                        .is_valid(parameter.symbol)
                        .then(|| trees.symbols.get(parameter.symbol).parent);
                    owner
                        .and_then(|owner| trees.machine_by_symbol(owner))
                        .and_then(|owner| {
                            trees
                                .machine_type_parameters(owner)
                                .iter()
                                .find(|declared| declared.symbol == parameter.symbol)
                        })
                        .cloned()
                        .ok_or_else(|| {
                            Diagnostic::error(
                                "an inherited static parameter lost its declaring machine's typed binder",
                            )
                            .with_refusal_kind(TypingRefusalKind::MachineDeclarationInvalid)
                            .with_source_span(parameter.name.source_span())
                        })
                })
                .collect::<Result<Vec<_>, _>>()?;
            parameters.extend(
                lowerer
                    .typed_trees
                    .data_type_parameters
                    .span_or_empty(typed_machine.type_parameters)
                    .iter()
                    .cloned(),
            );
            typed_machine.type_parameters = lowerer
                .typed_trees
                .data_type_parameters
                .insert_many(parameters);
        }
    }
    if !machine.declared_type_equations.is_empty() {
        let mut equations = Vec::with_capacity(machine.declared_type_equations.len());
        for equation in lowerer
            .source_trees
            .tables
            .declarations
            .declared_type_equations
            .span_or_empty(machine.declared_type_equations)
        {
            equations.push(typed::machine::DeclaredTypeEquation {
                parameter: lower_type_reference_into_table(lowerer, &equation.parameter)?,
                definition: lower_type_reference_into_table(lowerer, &equation.definition)?,
            });
        }
        typed_machine.declared_type_equations = lowerer
            .typed_trees
            .declared_type_equations
            .insert_many(equations);
    }

    if let Some(application) = &machine.attached_data_application {
        typed_machine.attached_data_application =
            lower_type_reference_into_table(lowerer, application)?;
    }

    for owned_data in lowerer.source_trees.machine_owned_data(machine.owned_data) {
        let owned_data = lowerer.with_type_reference_exposure(
            AuthoredDeclarationSelectionExposure::PrivateImplementation,
            |lowerer| {
                Ok::<_, Diagnostic>(typed::machine::OwnedData {
                    symbol: owned_data.symbol,
                    name: lower_name(&owned_data.name),
                    type_reference: lower_type_reference_into_table(
                        lowerer,
                        &owned_data.type_reference,
                    )?,
                    initial_value: typed::expression::ExpressionHandle::invalid(),
                })
            },
        )?;
        lowerer
            .typed_trees
            .push_machine_owned_data(&mut typed_machine, owned_data);
    }

    let conformances = lowerer
        .source_trees
        .machine_trait_conformances(machine.satisfies);
    if conformances.len() > 1 {
        return Err(Diagnostic::error(format!(
            "machine `{}` declares multiple requirements; bind each one separately with `satisfies`",
            machine.name,
        ))
        .with_refusal_kind(TypingRefusalKind::MachineDeclarationInvalid)
        .with_source_span(conformances[1].name.source_span()));
    }
    for conformance in conformances {
        if machine.is_public
            && lowerer
                .source_trees
                .trait_definition(conformance.symbol)
                .is_some_and(|trait_definition| !trait_definition.is_public)
        {
            return Err(Diagnostic::error(format!(
                "public machine `{}` cannot declare `satisfies {}` because `{}` is private",
                machine.name, conformance.name, conformance.name,
            ))
            .with_refusal_kind(TypingRefusalKind::MachineDeclarationInvalid)
            .with_source_span(conformance.name.source_span()));
        }
        retain_type_reference_selection(
            lowerer.source_trees,
            &mut lowerer.typed_trees,
            &conformance.name,
            conformance.symbol,
            lowerer.type_reference_exposure,
            AuthoredDeclarationSelectionKind::TypeReference,
        )?;
        let operands = crate::types::type_reference::lower_trait_arguments(
            lowerer,
            conformance.symbol,
            conformance.arguments,
        )?;
        let arguments = lowerer
            .typed_trees
            .type_reference_table
            .insert_type_reference_handles(operands);
        let trait_lifetime_arguments = if conformance.lifetime_arguments.is_empty() {
            Vec::new()
        } else {
            conformance
                .lifetime_arguments
                .iter()
                .map(|argument| {
                    machine
                        .lifetime_parameters
                        .iter()
                        .position(|parameter| parameter.as_str() == argument.as_str())
                        .ok_or_else(|| {
                            Diagnostic::error(format!(
                                "machine `{}` satisfies `{}` with lifetime `'{}'` outside its lifetime telescope",
                                machine.name, conformance.name, argument,
                            ))
                            .with_refusal_kind(TypingRefusalKind::InvalidLifetimeArgument)
                            .with_source_span(argument.source_span())
                        })
                        .and_then(|ordinal| {
                            u32::try_from(ordinal).map_err(|_| {
                                Diagnostic::error(format!(
                                    "machine `{}` lifetime telescope exceeds the supported ordinal range",
                                    machine.name,
                                ))
                                .with_refusal_kind(TypingRefusalKind::InvalidLifetimeArgument)
                                .with_source_span(argument.source_span())
                            })
                        })
                })
                .collect::<Result<Vec<_>, _>>()?
        };
        let via_expression = typed::expression::ExpressionHandle::invalid();
        lowerer.typed_trees.push_machine_trait_conformance(
            &mut typed_machine,
            typed::machine::TraitConformance {
                symbol: conformance.symbol,
                name: lower_name(&conformance.name),
                trait_lifetime_arguments,
                arguments,
                requirement: conformance.requirement.as_ref().map(lower_name),
                requirement_symbol: SymbolHandle::invalid(),
                requirement_source_span: conformance
                    .requirement
                    .as_ref()
                    .filter(|requirement| requirement.is_source_backed())
                    .map(|requirement| requirement.source_span()),
                alias: conformance.alias.as_ref().map(lower_name),
                external_binding: conformance.external_binding,
                via_expression,
                external_binding_source_span: conformance.external_binding_source_span,
            },
        );
    }

    if !machine.conformance_bounds.is_empty() || machine.lexical_parent.is_valid() {
        let source = lowerer.source_trees;
        typed_machine.conformance_bounds = crate::signatures::evidence::lower_conformance_bounds(
            lowerer,
            crate::signatures::lexical_context::enclosing_bounds(source, machine)
                .chain(&machine.conformance_bounds),
        )?;
    }

    let machine_invokes = lowerer.source_trees.machine_invokes(machine);
    if !machine_invokes.is_empty() {
        let invocation_parameters = lowerer
            .source_trees
            .machine_state_handles(machine.states)
            .first()
            .map(|state| {
                lowerer
                    .source_trees
                    .state_parameters(lowerer.source_trees.machine_state(*state).parameters)
            })
            .unwrap_or_default();
        let invocations = lower_authored_invocations(
            lowerer.source_trees,
            machine_invokes,
            invocation_parameters,
            machine.name.as_str(),
        )?;
        for invocation in invocations {
            lowerer
                .typed_trees
                .push_machine_invoke(&mut typed_machine, invocation);
        }
    }

    for contract in lowerer.source_trees.machine_contracts(machine) {
        let contract = crate::contracts::proof_facts::lower_signature_contract(lowerer, contract)?;
        lowerer
            .typed_trees
            .push_machine_contract(&mut typed_machine, contract);
    }

    let bodyless_header = typed_machine.has_bodyless_signature()
        && lowerer
            .source_trees
            .machine_state_handles(machine.states)
            .len()
            == 1;
    for (state_index, state) in lowerer
        .source_trees
        .machine_state_handles(machine.states)
        .iter()
        .enumerate()
    {
        let state = lowerer.source_trees.machine_state(*state);
        let exposure = lowerer.type_reference_exposure.map(|_| {
            if state_index == 0 {
                machine.interface_exposure
            } else {
                AuthoredDeclarationSelectionExposure::PrivateImplementation
            }
        });
        let complete_header = bodyless_header && state.statement_nodes.is_empty();
        let mut state = lowerer.with_type_reference_exposure(exposure, |lowerer| {
            lower_state_declaration(lowerer, state)
        })?;
        if complete_header {
            // A bodyless declaration has one header, not a state-local
            // precondition. Retain its qualified-formal memberships after
            // the authored machine rows once, with their original facts,
            // formal symbols and source coordinates. Later readers then
            // borrow the complete machine contract without copying it.
            let contracts = state.contracts;
            for ordinal in 0..contracts.len() {
                let contract = lowerer
                    .typed_trees
                    .signature_contracts
                    .get(contracts.handle_at(ordinal as u32))
                    .clone();
                lowerer
                    .typed_trees
                    .push_machine_contract(&mut typed_machine, contract);
            }
            state.contracts = HandleSpan::empty();
        }
        lowerer
            .typed_trees
            .push_machine_state(&mut typed_machine, state);
    }

    if !machine.ranking_subjects.is_empty()
        || !machine.ranking_view_arguments.is_empty()
        || machine.ranking_range.is_valid()
    {
        let ranking_exposure = lowerer
            .type_reference_exposure
            .map(|_| AuthoredDeclarationSelectionExposure::PrivateImplementation);
        lowerer.with_type_reference_exposure(ranking_exposure, |lowerer| {
            retain_machine_ranking_expressions(lowerer, machine)
        })?;
    }

    Ok(typed_machine)
}

fn retain_machine_ranking_expressions(
    lowerer: &mut Lowerer,
    machine: &resolved::machine::Machine,
) -> Result<(), Diagnostic> {
    let ranking_subjects = resolved_expressions(lowerer.source_trees)
        .expression_handles(machine.ranking_subjects)
        .iter()
        .map(|decrease| lower_expression_handle(lowerer, *decrease))
        .collect::<Result<Vec<_>, _>>()?;
    let ranking_view_arguments = resolved_expressions(lowerer.source_trees)
        .expression_handles(machine.ranking_view_arguments)
        .iter()
        .map(|argument| lower_expression_handle(lowerer, *argument))
        .collect::<Result<Vec<_>, _>>()?;
    let ranking_range = machine
        .ranking_range
        .is_valid()
        .then(|| lower_expression_handle(lowerer, machine.ranking_range))
        .transpose()?;
    if !ranking_subjects.is_empty() || !ranking_view_arguments.is_empty() || ranking_range.is_some()
    {
        lowerer.typed_trees.ranking_expression_custody.push(
            typed::ranking::RankingExpressionCustody {
                machine: machine.symbol,
                subjects: ranking_subjects,
                view: machine.selected_ranking_view,
                view_arguments: ranking_view_arguments,
                rank_range: ranking_range,
            },
        );
    }

    Ok(())
}

pub(crate) fn complete_machine_body(
    lowerer: &mut Lowerer,
    machine: &resolved::machine::Machine,
    typed_machine: &mut typed::machine::Machine,
) -> Result<(), Diagnostic> {
    lowerer.typed_trees.begin_declaration_output();
    let exposure = lowerer
        .type_reference_exposure
        .map(|_| AuthoredDeclarationSelectionExposure::PrivateImplementation);
    lowerer.with_source_owner(machine.symbol, |lowerer| {
        lowerer.with_type_reference_exposure(exposure, |lowerer| {
            lower_machine_implementation(lowerer, machine, typed_machine)
        })
    })
}

fn lower_machine_implementation(
    lowerer: &mut Lowerer,
    machine: &resolved::machine::Machine,
    typed_machine: &mut typed::machine::Machine,
) -> Result<(), Diagnostic> {
    if machine.body_status != resolved::machine::MachineBodyStatus::Complete
        || typed_machine.body_status != typed::machine::MachineBodyStatus::Deferred
        || machine.symbol != typed_machine.symbol
    {
        return Err(Diagnostic::error(
            "machine body completion does not match its deferred declaration",
        )
        .with_refusal_kind(TypingRefusalKind::SeededContinuationMismatch));
    }
    let owned = lowerer.source_trees.machine_owned_data(machine.owned_data);
    if owned.len() != lowerer.typed_trees.machine_owned_data(typed_machine).len() {
        return Err(
            Diagnostic::error("machine body completion changed owned declarations")
                .with_refusal_kind(TypingRefusalKind::SeededContinuationMismatch),
        );
    }
    for (ordinal, source) in owned.iter().enumerate() {
        let retained = &lowerer.typed_trees.machine_owned_data(typed_machine)[ordinal];
        if retained.symbol != source.symbol || retained.initial_value.is_valid() {
            return Err(
                Diagnostic::error("machine body completion changed an owned declaration")
                    .with_refusal_kind(TypingRefusalKind::SeededContinuationMismatch),
            );
        }
        if source.initial_value.is_valid() {
            let initial_value = lower_expression_handle(lowerer, source.initial_value)?;
            if initial_value.is_valid() {
                lowerer
                    .typed_trees
                    .machine_owned_data
                    .get_span_member_mut(typed_machine.owned_data, ordinal)
                    .initial_value = initial_value;
            }
        }
    }
    let conformances = lowerer
        .source_trees
        .machine_trait_conformances(machine.satisfies);
    if conformances.len()
        != lowerer
            .typed_trees
            .machine_trait_conformances(typed_machine)
            .len()
    {
        return Err(
            Diagnostic::error("machine body completion changed conformance declarations")
                .with_refusal_kind(TypingRefusalKind::SeededContinuationMismatch),
        );
    }
    for (ordinal, source) in conformances.iter().enumerate() {
        let via_expression = source
            .via_expression
            .is_valid()
            .then(|| lower_expression_handle(lowerer, source.via_expression))
            .transpose()?
            .unwrap_or_else(typed::expression::ExpressionHandle::invalid);
        let handle = typed_machine.satisfies.handle_at(ordinal as u32);
        if lowerer
            .typed_trees
            .machine_trait_conformances
            .get(handle)
            .via_expression
            != via_expression
        {
            lowerer
                .typed_trees
                .machine_trait_conformances
                .get_mut(handle)
                .via_expression = via_expression;
        }
    }

    let source_states = lowerer.source_trees.machine_state_handles(machine.states);
    let retained_count = lowerer.typed_trees.machine_states(typed_machine).len();
    if source_states.len() < retained_count {
        return Err(
            Diagnostic::error("machine body completion removed a state declaration")
                .with_refusal_kind(TypingRefusalKind::SeededContinuationMismatch),
        );
    }
    for (ordinal, source) in source_states.iter().enumerate() {
        let source = lowerer.source_trees.machine_state(*source);
        if ordinal < retained_count && source.statement_nodes.is_empty() {
            let retained = &lowerer.typed_trees.machine_states(typed_machine)[ordinal];
            if lowerer.typed_trees.state_parameters(retained).is_empty() {
                if retained.symbol != source.symbol || !retained.statement_nodes.is_empty() {
                    return Err(Diagnostic::error(
                        "internal compiler error: completed state body does not match its recorded declaration",
                    )
                    .with_refusal_kind(TypingRefusalKind::SeededContinuationMismatch));
                }
                if !lowerer.pending_blocks.is_empty() {
                    return Err(Diagnostic::error(
                        "internal compiler error: block expression typed outside its enclosing statement",
                    )
                    .with_refusal_kind(TypingRefusalKind::BlockValuePositionInvalid));
                }
                continue;
            }
        }
        let mut state = if ordinal < retained_count {
            lowerer.typed_trees.machine_states(typed_machine)[ordinal].clone()
        } else {
            lower_state_declaration(lowerer, source)?
        };
        complete_state_body(lowerer, source, &mut state)?;
        if ordinal < retained_count {
            lowerer
                .typed_trees
                .machine_states
                .set(typed_machine.states.handle_at(ordinal as u32), state);
        } else {
            lowerer.typed_trees.push_machine_state(typed_machine, state);
        }
    }
    typed_machine.termination_plan.implementation_witness =
        machine.termination_plan.implementation_witness.clone();
    // Explicit views retain normal name resolution. Only a selected
    // closed builtin or authenticated catalog declaration gets a view tag.
    if let Some(witness) = &mut typed_machine.termination_plan.implementation_witness {
        let explicit = match machine.selected_ranking_view {
            source_declarations::RankingViewSelection::Builtin(view) => Some(view),
            source_declarations::RankingViewSelection::Declaration(symbol) => lowerer
                .source_trees
                .machine(symbol)
                .filter(|candidate| {
                    lowerer
                        .source_trees
                        .symbols
                        .sealed_declaration(symbol, candidate.name.as_str())
                        == Some(
                            language_core::sealed_intrinsics::SealedIntrinsic::CompilerPrimitive(
                                language_core::sealed_intrinsics::CompilerPrimitive::NaturalRanking,
                            ),
                        )
                })
                .and_then(|candidate| {
                    semantic_vocabulary::RankingViewId::canonical(candidate.name.as_str())
                        .and_then(semantic_vocabulary::RankingViewId::catalog_declaration)
                        .map(|declaration| declaration.view)
                }),
            _ => None,
        };
        if let Some(view) = explicit {
            witness.ranking_view = view;
        }
    }
    typed_machine.body_status = typed::machine::MachineBodyStatus::Complete;
    Ok(())
}

pub(crate) fn settle_satisfied_declarations_from(
    program: &mut typed::TypedTrees,
    machine_frontier: usize,
) -> Result<(), Diagnostic> {
    let mut updates = Vec::new();
    for machine in program.machines().iter().skip(machine_frontier) {
        let exposure = machine.interface_exposure;
        for (ordinal, conformance) in program
            .machine_trait_conformances(machine)
            .iter()
            .enumerate()
        {
            let Some(declaration) =
                typed::machine::resolve_satisfied_declaration(program, machine, conformance)
            else {
                continue;
            };
            updates.push((
                machine.satisfies,
                ordinal,
                declaration.symbol(),
                conformance.requirement_source_span,
                exposure,
                matches!(
                    declaration,
                    typed::machine::SatisfiedDeclaration::TopLevelRequirement(_)
                ),
            ));
        }
    }

    for (span, ordinal, requirement_symbol, source_span, exposure, top_level_requirement) in updates
    {
        let Some(current) = program
            .machine_trait_conformances
            .span(span)
            .and_then(|rows| rows.get(ordinal))
        else {
            return Err(Diagnostic::error(
                "failed to settle an exact machine `satisfies` declaration",
            )
            .with_refusal_kind(TypingRefusalKind::MachineDeclarationInvalid));
        };
        if current.requirement_symbol != requirement_symbol
            || (top_level_requirement && current.symbol != requirement_symbol)
        {
            let row = program
                .machine_trait_conformances
                .get_mut(span.handle_at(ordinal as u32));
            row.requirement_symbol = requirement_symbol;
            if top_level_requirement {
                row.symbol = requirement_symbol;
            }
        }
        // Selection custody still publishes when the resolved row is unchanged.
        if let Some(source_span) = source_span {
            program
                .record_resolved_authored_declaration_selection_once(
                    source_span,
                    exposure,
                    AuthoredDeclarationSelectionKind::StaticPathSegment,
                    requirement_symbol,
                )
                .map_err(|error| {
                    Diagnostic::error(format!(
                    "internal compiler error: failed to record machine `satisfies` requirement selection: {error:?}"
                ))
                .with_refusal_kind(TypingRefusalKind::MachineDeclarationInvalid)
                .with_source_span(source_span)
                })?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod conformance_storage_tests {
    use super::*;

    #[test]
    fn body_completion_keeps_unchanged_conformances_shared_and_detaches_changed_rows() {
        let mut source = resolved::SymbolResolvedTrees::default();
        let value = source
            .tables
            .bodies
            .expressions
            .insert(resolved::expression::ExpressionNode::Boolean(true));
        let source_rows = source
            .tables
            .declarations
            .machine_trait_conformances
            .insert_many([
                resolved::machine::TraitConformance::default(),
                resolved::machine::TraitConformance {
                    via_expression: value,
                    ..Default::default()
                },
            ]);
        let machine = resolved::machine::Machine {
            storage: resolved::machine::MachineStorage {
                satisfies: source_rows,
                ..Default::default()
            },
            body_status: resolved::machine::MachineBodyStatus::Complete,
            ..Default::default()
        };
        let mut program = typed::TypedTrees::default();
        let rows = program.machine_trait_conformances.insert_many([
            typed::machine::TraitConformance::default(),
            typed::machine::TraitConformance::default(),
        ]);
        let predecessor = program.clone();
        let mut typed_machine = typed::machine::Machine {
            satisfies: rows,
            body_status: typed::machine::MachineBodyStatus::Deferred,
            ..Default::default()
        };
        let mut lowerer = Lowerer {
            typed_trees: program,
            source_trees: &source,
            generic_origins:
                crate::types::type_reference::generic_origins::GenericOriginIndex::build(&source),
            source_owner: SymbolHandle::invalid(),
            type_reference_exposure: None,
            admits_contract_policy_operators: false,
            local_types: Default::default(),
            pending_type_parameters: Vec::new(),
            pending_blocks: Vec::new(),
            block_captures: Vec::new(),
            pending_case_pattern_fields: std::collections::VecDeque::new(),
        };
        complete_machine_body(&mut lowerer, &machine, &mut typed_machine).unwrap();
        assert!(std::ptr::eq(
            predecessor.machine_trait_conformances.get(rows.start()),
            lowerer
                .typed_trees
                .machine_trait_conformances
                .get(rows.start())
        ));
        let changed = rows.handle_at(1);
        let via = lowerer
            .typed_trees
            .machine_trait_conformances
            .get(changed)
            .via_expression;
        assert!(
            !predecessor
                .machine_trait_conformances
                .get(changed)
                .via_expression
                .is_valid()
        );
        assert!(matches!(
            lowerer.typed_trees.expression_table.expression(via),
            typed::expression::ExpressionNode::Boolean(true)
        ));
        assert!(!std::ptr::eq(
            predecessor.machine_trait_conformances.get(changed),
            lowerer.typed_trees.machine_trait_conformances.get(changed)
        ));
    }
}
