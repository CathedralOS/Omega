use crate::contracts::proof_facts::lower_proof_facts;
use crate::declarations::items::operator::lower_operator_definition;
use crate::lowerer::Lowerer;
use crate::lowerer::name::lower_name;
use crate::source_resolved as resolved;
use crate::source_state as typed;
use crate::tables::expression_table_mut;
use crate::types::type_reference::lower_type_reference_into_table;
use arena::HandleSpan;
use diagnostics::Diagnostic;
use typed::static_applications::StaticMachineLifetimeBinding as LifetimeBinding;

pub(crate) fn lower_domain_definition(
    lowerer: &mut Lowerer,
    domain: &resolved::domain::DomainDefinition,
) -> Result<typed::domain::DomainDefinition, Diagnostic> {
    let facts = lower_proof_facts(lowerer, domain.facts)?;
    let alias = if let Some(alias) = domain.alias.as_ref() {
        let constituents = alias
            .constituents
            .iter()
            .map(|constituent| -> Result<_, Diagnostic> {
                let mut path = HandleSpan::empty();
                let members = lowerer.source_trees.domain_path_members(constituent.domain);
                crate::types::type_reference::retain_static_path_selection(
                    &mut lowerer.typed_trees,
                    members,
                    constituent.domain_symbol,
                    lowerer.type_reference_exposure,
                    "domain-alias",
                )?;
                for member in members {
                    lowerer
                        .typed_trees
                        .domain_path_members
                        .append_to_span(&mut path, lower_name(member));
                }
                Ok(typed::domain::DomainAliasConstituent {
                    domain: path,
                    domain_symbol: constituent.domain_symbol,
                    semantic_domain: Default::default(),
                })
            })
            .collect::<Result<Vec<_>, _>>()?;
        Some(typed::domain::DomainAliasDefinition { constituents })
    } else {
        None
    };
    let target_type = lower_type_reference_into_table(lowerer, &domain.target_type)?;
    let mut typed_domain = typed::domain::DomainDefinition {
        symbol: domain.symbol,
        name: lower_name(&domain.name),
        subject_name: lower_name(&domain.subject_name),
        subject_symbol: domain.subject_symbol,
        type_parameters: HandleSpan::empty(),
        target_type,
        index_arguments: lowerer
            .source_trees
            .child_type_references(domain.index_arguments)
            .iter()
            .map(|argument| lower_type_reference_into_table(lowerer, argument))
            .collect::<Result<Vec<_>, _>>()?,
        is_public: domain.is_public,
        alias,
        cleanup_selection: domain
            .cleanup_selection
            .as_ref()
            .map(|selection| {
                lower_cleanup_selection(lowerer, selection, target_type, domain.symbol)
            })
            .transpose()?,
        classification: domain.classification,
        predicate_presence: domain.predicate_presence,
        facts,
        operators: Default::default(),
        semantic_id: domain.semantic_id,
        semantic_roles: domain.semantic_roles,
        establishment_routes: domain.establishment_routes.clone(),
        content_projections: domain.content_projections.clone(),
        access_policy: domain
            .access_policy
            .as_ref()
            .map(|policy| {
                Ok::<_, Diagnostic>(typed::domain::DomainAccessPolicy {
                    selection: crate::expressions::expression::lower_static_machine_argument(
                        Some(lowerer.source_trees),
                        &mut lowerer.typed_trees,
                        lowerer.type_reference_exposure,
                        policy,
                    )?,
                    source_span: policy
                        .path
                        .last()
                        .map(|name| name.source_span())
                        .unwrap_or_default(),
                    plan: typed::domain::AccessPlanJudgment::Unevaluated,
                })
            })
            .transpose()?,
    };
    // Binding operand declarations does not judge the policy application
    // or evaluate its plan. Retain the application request for that later work.
    if let Some(policy) = &domain.access_policy
        && policy.application.is_some()
    {
        let source_span = policy
            .path
            .last()
            .map(|name| name.source_span())
            .unwrap_or_default();
        lowerer.typed_trees.record_deferred_refusal(
            domain.symbol,
            crate::source_state::deferred_refusals::DeferredRequest::AccessPolicyApplication,
            source_span,
        );
    }

    typed_domain.type_parameters =
        crate::signatures::type_parameters::lower_type_parameters(lowerer, domain.type_parameters)?;

    for operator in lowerer.source_trees.operator_definitions(domain.operators) {
        let operator = lowerer.with_type_reference_exposure(
        if operator.is_public {
            crate::declaration_selection::AuthoredDeclarationSelectionExposure::PublicInterface
        } else {
            crate::declaration_selection::AuthoredDeclarationSelectionExposure::PrivateImplementation
        },
        |lowerer| lower_operator_definition(lowerer, operator),
    )?;
        lowerer
            .typed_trees
            .push_domain_operator(&mut typed_domain, operator);
    }

    Ok(typed_domain)
}

pub(crate) fn lower_cleanup_selection(
    lowerer: &mut Lowerer,
    selection: &resolved::expression::StaticMachineArgument,
    subject: typed::types::TypeReferenceHandle,
    owner: symbols::SymbolHandle,
) -> Result<typed::domain::CleanupSelection, Diagnostic> {
    let authorization = crate::types::type_reference::retain_path_selection_occurrence(
        &mut lowerer.typed_trees,
        &selection.path,
        selection.symbol,
        lowerer.type_reference_exposure,
        crate::declaration_selection::AuthoredDeclarationSelectionKind::DomainCleanupSelection,
        "domain cleanup",
    )?;
    let selected = crate::expressions::expression::lower_static_machine_argument(
        Some(lowerer.source_trees),
        &mut lowerer.typed_trees,
        lowerer.type_reference_exposure,
        selection,
    )?;
    let arguments = selected
        .application
        .as_ref()
        .map_or(&[][..], |application| &application.arguments);
    let application = expression_table_mut(&mut lowerer.typed_trees)
        .retain_static_machine_application(
            selected.symbol,
            selected.path.last().cloned().unwrap_or_default(),
            arguments,
        );
    let row =
        expression_table_mut(&mut lowerer.typed_trees).static_machine_application_mut(application);
    row.lexical_owner = owner;
    row.binding_declaration = selected.symbol;
    if let Some(authored) = &selected.application {
        let target = lowerer
            .source_trees
            .machines
            .iter()
            .find(|machine| machine.symbol == selected.symbol);
        let parameters = target.map_or(&[][..], |machine| &machine.lifetime_parameters);
        if !authored.lifetime_arguments.is_empty()
            && authored.lifetime_arguments.len() != parameters.len()
        {
            return Err(Diagnostic::error(
                "cleanup application lifetime argument arity does not match its selected machine",
            ));
        }
        let lifetimes = parameters
            .iter()
            .zip(authored.lifetime_arguments.iter())
            .map(|(parameter, argument)| LifetimeBinding {
                parameter: crate::lowerer::name::lower_name(parameter),
                argument: argument.clone(),
            })
            .collect::<Vec<_>>();
        expression_table_mut(&mut lowerer.typed_trees).set_static_machine_application_lifetimes(
            application,
            selected.symbol,
            &lifetimes,
        );
    }
    Ok(typed::domain::CleanupSelection {
        application,
        subject,
        authorization,
    })
}
