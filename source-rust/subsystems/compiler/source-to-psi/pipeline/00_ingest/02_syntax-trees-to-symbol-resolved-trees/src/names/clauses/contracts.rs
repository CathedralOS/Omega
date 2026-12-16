use crate::source_resolved::SymbolResolvedTrees;
use crate::source_resolved::callable_values::RuntimeCallableContractHandle;
use crate::source_resolved::name::DiagnosticName;
use crate::source_resolved::signature::SignatureContractKind;
use crate::source_symbols::{JoinedPath, SymbolTable};
use diagnostics::Diagnostic;
use symbols::SymbolHandle;

use crate::names::expression_paths::resolve_expression_table_call_target_symbol;
use crate::names::expressions::{
    assign_member_symbol, assign_membership_symbol, assign_name_symbol,
    assign_struct_literal_symbols,
};
use crate::names::scopes::MachineScope;

macro_rules! assign_calls {
    ($symbols:ident, $machine:ident, $parameters:ident, $state_symbol:ident, $expression_table:ident, $child_type_references:ident, $expression:expr) => {
        assign_contract_call_symbols(
            $symbols,
            $machine,
            $parameters,
            $state_symbol,
            $expression_table,
            $child_type_references,
            $expression,
        )
    };
}

/*
    Resolve contract value references, call targets, and static machine
    arguments in the owning callable's scope. Machine contracts use entry
    parameters; state contracts use only that state's explicit parameters.
    Operator contracts use their own declared operand and generic binders.
    Static-machine signatures use their own parameter children, at every nesting
    depth; their contracts must not remain name-only for downstream consumers.
    Membership domain names retain their separate declaration lookup.
*/
#[allow(clippy::too_many_arguments)]
pub(in crate::names) fn assign_contract_reference_symbols(
    program: &mut SymbolResolvedTrees,
    symbols: &SymbolTable,
    new_runtime_contracts: &[RuntimeCallableContractHandle],
    openings: &crate::names::runtime_callable_types::CallableOpenings,
    assign_all_declarations: bool,
    declaration_scopes: Option<&crate::names::scopes::DeclarationScopeIndex>,
    roots_start: crate::lowering::lowerer::RootWatermarks,
    storage_start: crate::lowering::lowerer::StorageWatermarks,
) -> Result<(), Vec<Diagnostic>> {
    let has_new_declarations = assign_all_declarations
        && (roots_start.machines < program.roots.machines.len()
            || roots_start.traits < program.roots.traits.len()
            || storage_start.data_type_parameters
                < program.tables.declarations.data_type_parameters.len());
    if !has_new_declarations && new_runtime_contracts.is_empty() {
        return Ok(());
    }
    let owned_scopes;
    let scopes = match declaration_scopes {
        Some(scopes) => scopes,
        None => {
            owned_scopes = crate::names::scopes::DeclarationScopeIndex::build(program, symbols)?;
            &owned_scopes
        }
    };
    let conformance_scopes = &scopes.declaration_type_scopes;
    // A retained contract already has its names bound. Its original owner
    // can be outside the declarations selected for this extension.
    let runtime_scopes = new_runtime_contracts
        .iter()
        .map(|&handle| {
            crate::names::runtime_callable_types::callable_parameters(
                program,
                symbols,
                conformance_scopes,
                openings,
                handle,
            )
            .map(|parameters| (handle, parameters))
            .map_err(|error| vec![error])
        })
        .collect::<Result<Vec<_>, Vec<Diagnostic>>>()?;
    let attached_machines = &scopes.attached_machines;
    let binder_roles = &scopes.binder_roles;
    let trait_scopes = &scopes.trait_lexical_scopes;
    let SymbolResolvedTrees { roots, tables, .. } = program;
    let data_definitions = &roots.data_definitions;
    let data_members = &tables.declarations.data_members;
    let data_type_parameters = &tables.declarations.data_type_parameters;
    let machine_owned_data = &tables.declarations.machine_owned_data;
    let machine_state_handles = &tables.declarations.machine_state_handles;
    let machine_states = &tables.declarations.machine_states;
    let trait_machine_signatures = &tables.declarations.trait_machine_signatures;
    let state_parameters = &tables.declarations.state_parameters;
    let signature_contracts = &tables.declarations.signature_contracts;
    let proof_facts = &tables.declarations.proof_facts;
    let domain_paths = &tables.declarations.domain_path_members;
    let expression_table = &mut tables.bodies.expressions;
    let child_type_references = &mut tables.declarations.child_type_references;
    let declared_type_equations = &mut tables.declarations.declared_type_equations;
    let scope_context = crate::names::scopes::ContractScopeContext {
        attached_machines,
        binder_roles,
        data_definitions,
        type_aliases: &roots.type_aliases,
        conformances: &roots.conformances,
        traits: &roots.traits,
        operand_owners: &tables.types.operand_lifetime_owners,
        data_members,
        data_type_parameters,
        data_payload_fields: &tables.declarations.data_payload_fields,
        type_constraints: &tables.types.constraints,
    };

    if has_new_declarations {
        for machine in roots.machines.iter().skip(roots_start.machines) {
            let data_definition = data_definitions.by_symbol(machine.attached_data_symbol);
            let invocation_scope = scoped_type_parameters(
                data_type_parameters.span_or_empty(machine.type_parameters),
                conformance_scopes.parameters(machine.symbol),
            );
            let lexical_scope = scoped_type_parameters(
                &invocation_scope,
                data_definition.map_or(&[], |definition| {
                    data_type_parameters.span_or_empty(definition.type_parameters)
                }),
            );
            let scope = scope_context.scope(
                machine.symbol,
                trait_scopes.machine_requirements(machine.symbol),
                &lexical_scope,
                machine.attached_data_symbol,
                data_definition.map(|definition| data_members.span_or_empty(definition.members)),
                machine_owned_data.span_or_empty(machine.owned_data),
            );
            let states = machine_state_handles.span_or_empty(machine.states);
            let entry = states.first().map(|handle| machine_states.get(*handle));
            let entry_symbol = entry.map_or(SymbolHandle::invalid(), |state| state.symbol);
            let entry_parameters = entry
                .map(|state| state_parameters.span_or_empty(state.parameters))
                .unwrap_or_default();
            // Retained type equations use this same entry scope as the authored
            // requirement. Constructor arguments take their selected binder role:
            // Buffer<Element, N> reads Element as a type and N as a value.
            for equation in
                declared_type_equations.span_mut_or_empty(machine.declared_type_equations)
            {
                for reference in [&mut equation.parameter, &mut equation.definition] {
                    crate::names::type_references::assign_type_value_expression_symbols(
                        symbols,
                        &scope,
                        entry_parameters,
                        entry_symbol,
                        expression_table,
                        child_type_references,
                        reference,
                    );
                }
            }
            assign_callable_value_symbols(
                symbols,
                &scope,
                data_type_parameters.span_or_empty(machine.type_parameters),
                &machine.conformance_bounds,
                entry_parameters,
                entry.and_then(|state| state.return_type.as_ref()),
                entry_symbol,
                machine.contracts,
                signature_contracts,
                proof_facts,
                domain_paths,
                expression_table,
                child_type_references,
            );

            for handle in states {
                let state = machine_states.get(*handle);
                assign_callable_value_symbols(
                    symbols,
                    &scope,
                    &[],
                    &[],
                    state_parameters.span_or_empty(state.parameters),
                    state.return_type.as_ref(),
                    state.symbol,
                    state.contracts,
                    signature_contracts,
                    proof_facts,
                    domain_paths,
                    expression_table,
                    child_type_references,
                );
            }
        }

        for trait_definition in roots.traits.iter().skip(roots_start.traits) {
            let scope = scope_context.scope(
                trait_definition.symbol,
                trait_scopes.requirements_of(trait_definition.symbol),
                data_type_parameters.span_or_empty(trait_definition.type_parameters),
                SymbolHandle::invalid(),
                None,
                &[],
            );
            for signature in trait_machine_signatures
                .span_or_empty(trait_definition.machines)
                .iter()
                .chain(
                    trait_definition
                        .refinement_clauses
                        .iter()
                        .map(|clause| &clause.signature),
                )
            {
                assign_callable_value_symbols(
                    symbols,
                    &scope,
                    data_type_parameters.span_or_empty(signature.type_parameters),
                    &signature.conformance_bounds,
                    state_parameters.span_or_empty(signature.parameters),
                    signature.return_type.as_ref(),
                    signature.symbol,
                    signature.contracts,
                    signature_contracts,
                    proof_facts,
                    domain_paths,
                    expression_table,
                    child_type_references,
                );
            }
        }

        for (_, parameter) in data_type_parameters
            .iter()
            .skip(storage_start.data_type_parameters)
        {
            let Some(signature) = parameter.kind.contract_signature() else {
                continue;
            };
            let owner_parameters = if parameter.symbol.is_valid() {
                let parent = symbols.get(parameter.symbol).parent;
                if !parent.is_valid()
                    || matches!(
                        symbols.get(parent).kind,
                        symbols::SymbolKind::Machine | symbols::SymbolKind::Operator
                    )
                {
                    roots
                        .machines
                        .unique_by_symbol(parent)
                        .map(|machine| data_type_parameters.span_or_empty(machine.type_parameters))
                        .filter(|parameters| {
                            parameters
                                .iter()
                                .any(|candidate| candidate.symbol == parameter.symbol)
                        })
                        .or_else(|| {
                            roots.machines.iter().find_map(|machine| {
                                let parameters =
                                    data_type_parameters.span_or_empty(machine.type_parameters);
                                parameters
                                    .iter()
                                    .any(|candidate| candidate.symbol == parameter.symbol)
                                    .then_some(parameters)
                            })
                        })
                        .unwrap_or(&[])
                } else {
                    &[]
                }
            } else {
                &[]
            };
            let scope = scope_context.scope(
                signature.symbol,
                crate::names::scopes::LexicalRequirements::none(),
                owner_parameters,
                SymbolHandle::invalid(),
                None,
                &[],
            );
            assign_callable_value_symbols(
                symbols,
                &scope,
                data_type_parameters.span_or_empty(signature.type_parameters),
                &signature.conformance_bounds,
                state_parameters.span_or_empty(signature.parameters),
                signature.return_type.as_ref(),
                signature.symbol,
                signature.contracts,
                signature_contracts,
                proof_facts,
                domain_paths,
                expression_table,
                child_type_references,
            );
        }
    }
    for (handle, parameters) in &runtime_scopes {
        let declaration = tables.declarations.runtime_callable_contracts.get(*handle);
        let signature = &declaration.signature;
        let scope = scope_context.scope(
            signature.symbol,
            crate::names::scopes::LexicalRequirements::none(),
            parameters,
            SymbolHandle::invalid(),
            None,
            &[],
        );
        assign_callable_value_symbols(
            symbols,
            &scope,
            data_type_parameters.span_or_empty(signature.type_parameters),
            &signature.conformance_bounds,
            state_parameters.span_or_empty(signature.parameters),
            signature.return_type.as_ref(),
            signature.symbol,
            signature.contracts,
            signature_contracts,
            proof_facts,
            domain_paths,
            expression_table,
            child_type_references,
        );
    }
    Ok(())
}

fn scoped_type_parameters<'scope>(
    local: &'scope [crate::source_resolved::data::TypeParameter],
    owner: &'scope [crate::source_resolved::data::TypeParameter],
) -> std::borrow::Cow<'scope, [crate::source_resolved::data::TypeParameter]> {
    if local.is_empty() {
        std::borrow::Cow::Borrowed(owner)
    } else if owner.is_empty() {
        std::borrow::Cow::Borrowed(local)
    } else {
        std::borrow::Cow::Owned(crate::names::scopes::declaration_type_scope(local, owner))
    }
}

#[allow(clippy::too_many_arguments)]
fn assign_callable_value_symbols(
    symbols: &SymbolTable,
    machine: &MachineScope<'_>,
    signature_type_parameters: &[crate::source_resolved::data::TypeParameter],
    evidence_bounds: &[crate::source_resolved::machine::GenericConformanceBound],
    parameters: &[crate::source_resolved::signature::StateParameter],
    return_type: Option<&crate::source_resolved::types::TypeReference>,
    state_symbol: SymbolHandle,
    contracts: arena::HandleSpan<crate::source_resolved::signature::SignatureContract>,
    signature_contracts: &arena::RetainedArena<
        crate::source_resolved::signature::SignatureContract,
    >,
    proof_facts: &arena::RetainedArena<crate::source_resolved::domain::ProofFact>,
    domain_paths: &arena::RetainedArena<DiagnosticName>,
    expression_table: &mut crate::source_resolved::expression::ExpressionTable,
    child_type_references: &mut crate::source_resolved::types::TypeReferenceArena,
) {
    if evidence_bounds.is_empty()
        && signature_type_parameters.is_empty()
        && parameters.is_empty()
        && return_type.is_none()
        && contracts.is_empty()
    {
        return;
    }
    let type_parameters =
        scoped_type_parameters(signature_type_parameters, machine.type_parameters);
    let contract_scope = &MachineScope {
        type_parameters: &type_parameters,
        contract_result_data: if contracts.is_empty() && evidence_bounds.is_empty() {
            Default::default()
        } else {
            return_type
                .and_then(|reference| {
                    crate::names::expression_paths::projected_receivers::declared_nominal(
                        reference,
                        child_type_references,
                    )
                })
                .unwrap_or_default()
        },
        ..*machine
    };
    for bound in evidence_bounds {
        crate::names::type_references::assign_type_argument_value_expression_symbols(
            symbols,
            contract_scope,
            bound.trait_symbol,
            expression_table,
            child_type_references,
            bound.arguments,
        );
    }
    // A static formal's carrier may itself read a value argument, as in
    // Reading<K>. Bind that use with the same lexical scope as the result.
    let static_carriers = signature_type_parameters.iter().filter_map(|parameter| {
        use crate::source_resolved::data::TypeParameterKind;
        match &parameter.kind {
            TypeParameterKind::Const { type_reference }
            | TypeParameterKind::Value { type_reference } => Some(type_reference),
            _ => None,
        }
    });
    for reference in static_carriers
        .chain(parameters.iter().map(|parameter| &parameter.type_reference))
        .chain(return_type)
    {
        if !type_reference_needs_value_resolution(reference) {
            continue;
        }
        let mut reference = reference.clone();
        crate::names::type_references::assign_type_value_expression_symbols(
            symbols,
            contract_scope,
            parameters,
            state_symbol,
            expression_table,
            child_type_references,
            &mut reference,
        );
    }
    if contracts.is_empty() {
        return;
    }
    for contract in signature_contracts.span_or_empty(contracts) {
        for fact in proof_facts.span_or_empty(contract.facts) {
            let expression = match fact {
                crate::source_resolved::domain::ProofFact::Expression(expression) => *expression,
                crate::source_resolved::domain::ProofFact::Membership(membership) => {
                    assign_contract_domain_arguments(
                        symbols,
                        contract_scope,
                        parameters,
                        domain_paths.span_or_empty(membership.domain),
                        membership.domain_arguments,
                        child_type_references,
                    );
                    membership.value
                }
            };
            assign_calls!(
                symbols,
                contract_scope,
                parameters,
                state_symbol,
                expression_table,
                child_type_references,
                expression
            );
        }
    }
}

fn type_reference_needs_value_resolution(
    type_reference: &crate::source_resolved::types::TypeReference,
) -> bool {
    use crate::source_resolved::types::TypeReference;
    match type_reference {
        TypeReference::Named {
            supplied_operand_owner,
            ..
        } => supplied_operand_owner.is_valid(),
        TypeReference::Callable { .. } | TypeReference::Unit => false,
        _ => true,
    }
}

/// A contract uses the declaration's slot kind to select a const binder or
/// a value after resolving its ordinary type arguments in the callable scope.
fn assign_contract_domain_arguments(
    symbols: &SymbolTable,
    machine: &MachineScope<'_>,
    parameters: &[crate::source_resolved::signature::StateParameter],
    path: &[DiagnosticName],
    arguments: arena::HandleSpan<crate::source_resolved::types::TypeReference>,
    child_types: &mut crate::source_resolved::types::TypeReferenceArena,
) {
    if arguments.is_empty() {
        return;
    }
    crate::names::type_references::assign_type_reference_argument_symbols_with_constraints(
        symbols,
        child_types,
        machine.type_constraints,
        machine.type_parameters,
        arguments,
    );
    if let Some(last) = path.last() {
        crate::names::type_references::assign_domain_index_values(
            symbols,
            machine,
            parameters,
            &DiagnosticName::from_str(&path.joined_path(), last.source_span()),
            arguments,
            child_types,
            &[],
        );
    }
}

#[allow(clippy::too_many_arguments)]
fn assign_contract_call_symbols(
    symbols: &SymbolTable,
    machine: &MachineScope<'_>,
    parameters: &[crate::source_resolved::signature::StateParameter],
    state_symbol: SymbolHandle,
    expression_table: &mut crate::source_resolved::expression::ExpressionTable,
    child_type_references: &mut crate::source_resolved::types::TypeReferenceArena,
    expression: crate::source_resolved::expression::ExpressionHandle,
) {
    use crate::source_resolved::expression::ExpressionNode;

    if !expression.is_valid() {
        return;
    }

    macro_rules! assign_calls {
        ($expression:expr) => {
            assign_contract_call_symbols(
                symbols,
                machine,
                parameters,
                state_symbol,
                expression_table,
                child_type_references,
                $expression,
            )
        };
    }

    enum Action {
        Done,
        One(crate::source_resolved::expression::ExpressionHandle),
        Two(
            crate::source_resolved::expression::ExpressionHandle,
            crate::source_resolved::expression::ExpressionHandle,
        ),
        Match(crate::source_resolved::expression::TableMatchExpression),
        ArrayLiteral(arena::HandleSpan<crate::source_resolved::expression::ExpressionHandle>),
        Cast {
            value: crate::source_resolved::expression::ExpressionHandle,
            target_type: arena::Handle<crate::source_resolved::types::TypeReference>,
            semantic_domain: arena::HandleSpan<DiagnosticName>,
            semantic_domain_arguments:
                arena::HandleSpan<crate::source_resolved::types::TypeReference>,
        },
        Call {
            callee: crate::source_resolved::expression::ExpressionHandle,
            requirement_application: arena::Handle<crate::source_resolved::types::TypeReference>,
            receiver: crate::source_resolved::expression::ExpressionHandle,
            arguments: arena::HandleSpan<crate::source_resolved::expression::ExpressionHandle>,
        },
        Member {
            receiver: crate::source_resolved::expression::ExpressionHandle,
            member: DiagnosticName,
        },
        Membership {
            value: crate::source_resolved::expression::ExpressionHandle,
            domain: arena::HandleSpan<DiagnosticName>,
            domain_arguments: arena::HandleSpan<crate::source_resolved::types::TypeReference>,
        },
        StructLiteral(
            arena::HandleSpan<crate::source_resolved::expression::TableStructLiteralField>,
        ),
        RequirementBinding(crate::source_resolved::expression::ExpressionHandle),
        TypeRef(arena::Handle<crate::source_resolved::types::TypeReference>),
        Name(crate::source_resolved::expression::TableNamePath),
    }

    let action = match expression_table.expression(expression) {
        // Typing refuses a block value in a contract.
        ExpressionNode::Block(_)
        | ExpressionNode::SavedSubject(_)
        | ExpressionNode::Boolean(_)
        | ExpressionNode::Float(_)
        | ExpressionNode::UndeterminedNaN(_)
        | ExpressionNode::Integer(_)
        | ExpressionNode::String(_) => Action::Done,
        ExpressionNode::Match(dispatch) => Action::Match(*dispatch),
        ExpressionNode::ArrayLiteral(values) => Action::ArrayLiteral(*values),
        ExpressionNode::Atomic(atomic) => Action::One(atomic.value),
        ExpressionNode::Binary(binary) => Action::Two(binary.left, binary.right),
        ExpressionNode::Cast(cast) => Action::Cast {
            value: cast.value,
            target_type: cast.target_type,
            semantic_domain: cast.semantic_domain,
            semantic_domain_arguments: cast.semantic_domain_arguments,
        },
        ExpressionNode::Call(call) => Action::Call {
            callee: call.callee,
            requirement_application: call.requirement_application,
            receiver: call.receiver,
            arguments: call.arguments,
        },
        ExpressionNode::Indexed(indexed) => Action::Two(indexed.collection, indexed.index),
        ExpressionNode::Member(member) => Action::Member {
            receiver: member.receiver,
            member: member.member.clone(),
        },
        ExpressionNode::Membership(membership) => Action::Membership {
            value: membership.value,
            domain: membership.domain,
            domain_arguments: membership.domain_arguments,
        },
        ExpressionNode::Borrow(inner) => Action::One(inner.target),
        ExpressionNode::Range(range) => Action::Two(range.start, range.end),
        ExpressionNode::StructLiteral(literal) => Action::StructLiteral(literal.fields),
        ExpressionNode::RequirementBinding(binding) => Action::RequirementBinding(binding.machine),
        ExpressionNode::Unary(unary) => Action::One(unary.operand),
        ExpressionNode::TypeExpression(type_reference)
        | ExpressionNode::ZeroValue(type_reference) => Action::TypeRef(*type_reference),
        ExpressionNode::Name(path) => Action::Name(*path),
    };

    match action {
        Action::Done => {}
        Action::One(child) => assign_calls!(child),
        Action::Two(first, second) => {
            assign_calls!(first);
            assign_calls!(second);
        }
        Action::Match(dispatch) => {
            for subject in expression_table
                .match_subject_values(dispatch)
                .collect::<Vec<_>>()
            {
                assign_calls!(subject);
            }
            for arm in expression_table.match_arms(dispatch.arms).to_vec() {
                for pattern in expression_table
                    .match_row_dependencies(&arm)
                    .collect::<Vec<_>>()
                {
                    assign_calls!(pattern);
                }
                for index in 0..arm.patterns.len() {
                    if let crate::source_resolved::expression::MatchPattern::Destructure(pattern) =
                        expression_table.match_patterns(arm.patterns)[index]
                    {
                        crate::names::expression_paths::assign_pattern_field_symbols(
                            symbols,
                            expression_table,
                            pattern,
                        );
                    }
                }
                assign_calls!(arm.value);
            }
        }
        Action::ArrayLiteral(values) => {
            for offset in 0..values.count() {
                let value = *expression_table.expression_handle_at_offset(values, offset);
                assign_calls!(value);
            }
        }
        Action::Cast {
            value,
            target_type,
            semantic_domain,
            semantic_domain_arguments,
        } => {
            assign_calls!(value);
            crate::names::type_references::reassign_type_reference_symbols_and_values(
                symbols,
                machine,
                parameters,
                state_symbol,
                expression_table,
                child_type_references,
                target_type,
            );
            assign_contract_domain_arguments(
                symbols,
                machine,
                parameters,
                expression_table.name_path_members(semantic_domain),
                semantic_domain_arguments,
                child_type_references,
            );
        }
        Action::Call {
            callee,
            requirement_application,
            receiver,
            arguments,
        } => {
            assign_calls!(callee);
            if requirement_application.is_valid() {
                crate::names::type_references::reassign_type_reference_symbols_and_values(
                    symbols,
                    machine,
                    parameters,
                    state_symbol,
                    expression_table,
                    child_type_references,
                    requirement_application,
                );
            }
            assign_calls!(receiver);
            for offset in 0..arguments.count() {
                let argument = *expression_table.expression_handle_at_offset(arguments, offset);
                assign_calls!(argument);
            }
            let callback_relation =
                if let ExpressionNode::Call(call) = expression_table.expression(expression) {
                    crate::names::expression_paths::resolve_callback_result_relation(
                        machine,
                        state_symbol,
                        call,
                        expression_table,
                        symbols,
                    )
                } else {
                    None
                };
            // A contract call takes the same static qualification as a
            // body call, so a fixed `core::` name such as
            // `core::Identity::<T>(left, right)` and a module-qualified
            // machine select their declarations here too.
            let target_symbol = callback_relation
                .or_else(|| {
                    crate::names::targets::normalize_expression_module_call(
                        symbols,
                        machine.type_parameters,
                        expression_table,
                        expression,
                    )
                })
                .unwrap_or_else(|| {
                    if let ExpressionNode::Call(call) = expression_table.expression(expression) {
                        resolve_expression_table_call_target_symbol(
                            machine,
                            parameters,
                            state_symbol,
                            call,
                            expression_table,
                            child_type_references,
                            symbols,
                        )
                    } else {
                        SymbolHandle::invalid()
                    }
                });
            let mut machine_arguments = Box::default();
            if let ExpressionNode::Call(call) = expression_table.expression_mut(expression) {
                call.target_symbol = target_symbol;
                if let Some(binder) = callback_relation {
                    call.callback_result_relation = binder;
                }
                if !call.machine_arguments.is_empty() {
                    machine_arguments = std::mem::take(&mut call.machine_arguments);
                }
            }
            if !machine_arguments.is_empty() {
                crate::names::expressions::assign_static_arguments_type_symbols(
                    symbols,
                    machine,
                    parameters,
                    state_symbol,
                    expression_table,
                    child_type_references,
                    &machine_arguments,
                );
                for (position, argument) in machine_arguments.iter_mut().enumerate() {
                    crate::names::targets::assign_call_static_argument_symbol(
                        symbols,
                        machine,
                        state_symbol,
                        expression_table,
                        child_type_references,
                        target_symbol,
                        position,
                        argument,
                    );
                }
                if let ExpressionNode::Call(call) = expression_table.expression_mut(expression) {
                    call.machine_arguments = machine_arguments;
                }
            }
            if target_symbol.is_valid() {
                expression_table.set_unresolved_name(expression, Default::default());
            } else if let ExpressionNode::Call(call) = expression_table.expression(expression) {
                let call = call.clone();
                crate::names::expressions::retain_unresolved_call(
                    symbols,
                    machine,
                    parameters,
                    expression_table,
                    &call,
                    target_symbol,
                    expression,
                );
            }
        }
        Action::Member { receiver, member } => {
            assign_calls!(receiver);
            assign_member_symbol(
                symbols,
                machine,
                state_symbol,
                expression_table,
                receiver,
                &member,
                expression,
            );
        }
        Action::Membership {
            value,
            domain,
            domain_arguments,
        } => {
            assign_calls!(value);
            assign_contract_domain_arguments(
                symbols,
                machine,
                parameters,
                expression_table.name_path_members(domain),
                domain_arguments,
                child_type_references,
            );
            assign_membership_symbol(symbols, None, expression_table, domain, expression);
        }
        Action::StructLiteral(fields) => {
            for index in 0..fields.len() {
                let value = expression_table.struct_fields(fields)[index].value;
                assign_calls!(value);
            }
            assign_struct_literal_symbols(symbols, None, expression_table, expression);
        }
        Action::RequirementBinding(machine_expr) => {
            assign_calls!(machine_expr);
            crate::names::expressions::assign_requirement_binding_symbols(
                symbols,
                expression_table,
                expression,
            );
        }
        Action::TypeRef(type_reference) => {
            crate::names::type_references::reassign_type_reference_symbols_and_values(
                symbols,
                machine,
                parameters,
                state_symbol,
                expression_table,
                child_type_references,
                type_reference,
            );
        }
        Action::Name(path) => {
            if path.static_application.is_valid()
                && let Some(written) = crate::names::propositions::foundation_arguments(
                    symbols,
                    machine.symbol,
                    machine.type_parameters,
                    child_type_references,
                    expression_table,
                    expression,
                )
            {
                for argument in written {
                    assign_calls!(argument);
                }
                return;
            }
            if matches!(expression_table.name_path_members(path.members), [name]
            if language_core::is_reserved_result(name.as_str()))
                && language_core::signature_reserves_result(
                    parameters.iter().map(|parameter| parameter.name.as_str()),
                )
            {
                // This is the one place the reserved result is told apart
                // from a parameter or local spelled `result`: the source
                // rule is a spelling, decided here once. Record the
                // decision as the contract owner's identity so later
                // stages need not repeat the spelling test; the symbol
                // stays invalid, as every existing reader expects.
                if let ExpressionNode::Name(resolved) = expression_table.expression_mut(expression)
                {
                    resolved.reserved_result_of = state_symbol;
                }
                return;
            }
            assign_name_symbol(
                symbols,
                machine,
                parameters,
                state_symbol,
                expression_table,
                &path,
                expression,
            )
        }
    }
}

/*
    Bind every pending outcome-specific contract to the result data and case
    it names, once top-level symbols exist.
*/
pub(crate) fn finalize_outcome_specific_contract_symbols(
    program: &mut crate::source_resolved::SymbolResolvedTrees,
    pending: &[crate::lowering::lowerer::PendingOutcomeSpecificContract],
) -> Result<(), Diagnostic> {
    if pending.is_empty() {
        return Ok(());
    }
    for pending in pending {
        let (result_data, result_case) = {
            let data_symbol = program
                .symbols
                .find_top_level_by_name_and_kinds_from_source(
                    &pending.result_data_name,
                    &[symbols::SymbolKind::Data],
                    pending.result_data_source_span,
                )
                .unwrap_or_else(SymbolHandle::invalid);
            let data = program.data_definition_by_symbol(data_symbol)
            .ok_or_else(|| {
                Diagnostic::error(format!(
                    "outcome-specific ensures lost declared result sum `{}` during symbol assignment",
                    pending.result_data_name
                ))
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect)
            })?;
            let result_case = program
            .data_members(data.members)
            .iter()
            .find_map(|member| match member {
                crate::source_resolved::data::DataMember::Variant(variant)
                    if variant.name.as_str() == pending.result_case_name =>
                {
                    Some(variant.symbol)
                }
                _ => None,
            })
            .ok_or_else(|| {
                Diagnostic::error(format!(
                    "outcome-specific ensures lost declared result case `{}::{}` during symbol assignment",
                    pending.result_data_name, pending.result_case_name
                ))
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect)
            })?;
            (data.symbol, result_case)
        };
        let contract = program
            .tables
            .declarations
            .signature_contracts
            .get_mut(pending.contract);
        let SignatureContractKind::EnsuresForResultCase {
            result_data: contract_data,
            result_case: contract_case,
        } = &mut contract.kind
        else {
            return Err(Diagnostic::error(
                "outcome-specific ensures changed kind before symbol normalization",
            )
            .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect));
        };
        *contract_data = result_data;
        *contract_case = result_case;
    }
    Ok(())
}
