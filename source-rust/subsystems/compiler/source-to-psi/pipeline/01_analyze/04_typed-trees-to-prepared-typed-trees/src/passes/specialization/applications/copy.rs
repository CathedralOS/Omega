//! Declaration-tree validation, symbol allocation, body copying, and receipt generation.

use arena::HandleSpan;
use symbols::{SymbolHandle, SymbolKind};
use typed_trees::data_applications;
use typed_trees::static_operand_binding::{Operand, Served, Stop, unserved};

use crate::source_state::data::TypeParameterKind;
use crate::source_state::domain::ProofFact;
use crate::source_state::expression::{ExpressionHandle, ExpressionNode, ExpressionTable};
use crate::source_state::machine::Machine;
use crate::source_state::name::Identifier;
use crate::source_state::state::State;
use crate::source_state::statement::StatementNode;
use crate::source_state::static_applications::{
    StaticMachineApplicationHandle, StaticMachineBindingValue,
};
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
use crate::source_state::{
    CopiedCallableBody, MachineSpecialization, PreparedSymbolRebinding, SubtreeEdges,
    SymbolRebinding, TypedTreeTables, TypedTrees,
};

use super::callable_binder;
use super::requirements::selections;
use super::substitution::{
    copied_record_receivers, select_closed_overloads, select_requirements,
    settle_const_expressions, substitute_arguments, substitute_record_receivers, substitute_values,
    substitute_widths,
};
use super::{Generated, symbol_order};

/// Validates a declaration tree as one unit so sibling calls resolve only after
/// all fresh symbols exist. Runtime values stay explicit parameters; only the
/// enclosing static context is supplied here.
pub(super) fn template(
    program: &TypedTrees,
    symbol: SymbolHandle,
) -> Served<Vec<(Machine, State)>> {
    let root = program
        .machine_by_symbol(symbol)
        .ok_or_else(|| unserved("a declaration template has no exact machine"))?;
    // Cloned signatures may create fresh type-reference handles, but the
    // declaration symbol still identifies the same enclosing parameter.
    let root_type_parameters = program.machine_type_parameters(root);
    let mut parameters =
        Vec::with_capacity(root_type_parameters.len() + root.conformance_bounds.len());
    parameters.extend(
        root_type_parameters
            .iter()
            .map(|parameter| parameter.symbol),
    );
    for bound in &root.conformance_bounds {
        if !root_type_parameters
            .iter()
            .any(|parameter| parameter.symbol == bound.binder)
        {
            parameters.push(bound.binder);
        }
    }
    if parameters.len() > 1
        && !parameters
            .windows(2)
            .all(|pair| symbol_order(pair[0]) < symbol_order(pair[1]))
    {
        parameters.sort_unstable_by_key(|symbol| symbol_order(*symbol));
        if parameters.windows(2).any(|pair| pair[0] == pair[1]) {
            return Err(unserved("a declaration template repeats a callable binder"));
        }
    }
    let mut pending = vec![symbol];
    let mut parts = Vec::new();
    let mut staging: Option<TypedTreeTables> = None;
    let mut embedded = Vec::new();
    let mut position = 0;
    while position < pending.len() {
        let declaration = pending[position];
        let (machine, state, types) = copied_parts(program, declaration)?;
        // Enclosing parameters bind here. A nested child's own type parameters
        // stay on the child for later specialization; other child parameter kinds
        // are not yet supported.
        if position != 0 {
            let child_type_parameters = program.machine_type_parameters(&machine);
            let has_foreign_binder = child_type_parameters.iter().any(|parameter| {
                parameter.kind != TypeParameterKind::Type
                    && parameters
                        .binary_search_by_key(&symbol_order(parameter.symbol), |symbol| {
                            symbol_order(*symbol)
                        })
                        .is_err()
            }) || machine.conformance_bounds.iter().any(|bound| {
                !child_type_parameters
                    .iter()
                    .any(|parameter| parameter.symbol == bound.binder)
                    && parameters
                        .binary_search_by_key(&symbol_order(bound.binder), |symbol| {
                            symbol_order(*symbol)
                        })
                        .is_err()
            });
            if has_foreign_binder {
                return Err(unserved(
                    "a nested declaration has static binders different from its enclosing template",
                ));
            }
        }
        if has_unserved_type_expression(program, &types, &mut staging, &mut embedded) {
            return Err(unserved(
                "a declaration template has an embedded type expression without a retained static operand",
            ));
        }
        for owner in [machine.symbol, state.symbol] {
            for child in program
                .symbols
                .child_handles(owner)
                .ok_or_else(|| unserved("a declaration template lost its owned child roster"))?
            {
                if program.symbols.get(child).kind == SymbolKind::Machine {
                    pending.push(child);
                }
            }
        }
        parts.push((machine, state));
        position += 1;
    }
    Ok(parts)
}

/// Returns the machine, its entry state, and all type references in its
/// signature, contracts, and body that the copier must clone.
fn copied_parts(
    program: &TypedTrees,
    symbol: SymbolHandle,
) -> Served<(Machine, State, Vec<TypeReferenceHandle>)> {
    let Some(machine) = program.machine_by_symbol(symbol) else {
        return Err(unserved("a copied declaration has no machine"));
    };
    let Some([state]) = program.machine_states(machine).as_array() else {
        return Err(unserved("a copied declaration needs exactly one entry"));
    };
    let plan = &machine.termination_plan;
    // Lifetimes stay as parameters on each copied declaration; invocation
    // lifetimes do not generate separate bodies.
    let sealed_header = machine.has_bodyless_signature()
        && matches!(
            machine.supply_mode,
            source_declarations::MachineSupplyMode::Boundary
                | source_declarations::MachineSupplyMode::CompilerProvided
        )
        && super::application::specializes_sealed_header(program, symbol);
    let attached_namespace_only = (machine.attached_data_symbol.is_valid()
        || machine.attached_data_application.is_valid()
        || machine.generic_data_template.is_valid())
        && (sealed_header || machine.spelling.is_none());
    let plain = ((machine.body_is_present
        && machine.supply_mode == source_declarations::MachineSupplyMode::CheckedBody)
        || sealed_header)
        && machine.owned_data.is_empty()
        && (!machine.attached_data_symbol.is_valid() || attached_namespace_only)
        && (!machine.attached_data_application.is_valid() || attached_namespace_only)
        && (!machine.generic_data_template.is_valid() || attached_namespace_only)
        && !machine.structural_type_equations_pending
        && !machine.service_reach_is_installation_bound
        && (sealed_header
            || plan.checked_summary == source_declarations::TerminationGuarantee::NoGuarantee)
        && program.signature_invokes.span(machine.invokes).is_some()
        && program
            .machine_trait_conformances(machine)
            .iter()
            .all(|edge| {
                edge.external_binding.is_none()
                    && edge.external_binding_source_span.is_none()
                    && !edge.via_expression.is_valid()
            })
        && program.authored_service_reach_rows_for(symbol).all(|row| {
            !row.installation_bound
                && row.targets.iter().all(|target| {
                    target
                        .service
                        .symbol(program)
                        .is_some_and(|symbol| program.symbols.symbols().nodes().is_valid(symbol))
                })
        })
        && !program
            .proof_output_calls
            .iter()
            .any(|call| call.machine_symbol == symbol)
        && !program
            .evidence_forwardings
            .iter()
            .any(|forwarding| forwarding.machine_symbol == symbol);
    if !plain {
        return Err(unserved(
            "the declaration copier does not yet retain this machine's complete interface",
        ));
    }
    let facts = program
        .machine_contracts(machine)
        .iter()
        .chain(program.state_contracts(state))
        .flat_map(|contract| program.proof_facts.span_or_empty(contract.facts));
    let mut roots = Vec::new();
    let mut fact_types = program
        .declared_type_equations
        .span_or_empty(machine.declared_type_equations)
        .iter()
        .flat_map(|equation| [equation.parameter, equation.definition])
        .collect::<Vec<_>>();
    match (
        &plan.implementation_witness,
        program.ranking_expression_custody_for(symbol),
    ) {
        (None, None) => {}
        (Some(witness), Some(custody))
            if witness.subjects.len() == custody.subjects.len()
                && witness.view_arguments.len() == custody.view_arguments.len()
                && witness.rank_range.is_some() == custody.rank_range.is_some() =>
        {
            roots.extend(custody.subjects.iter().copied());
            roots.extend(custody.view_arguments.iter().copied());
            roots.extend(custody.rank_range);
        }
        _ => {
            return Err(unserved(
                "a copied termination witness needs its original expression custody",
            ));
        }
    }
    for fact in facts {
        match fact {
            ProofFact::Expression(expression) => roots.push(*expression),
            ProofFact::Membership(membership) => {
                roots.push(membership.value);
                fact_types.extend_from_slice(
                    program
                        .type_reference_table
                        .type_reference_handles(membership.domain_arguments),
                );
            }
            ProofFact::Proposition(application) => roots.extend_from_slice(
                program
                    .expression_table
                    .expression_handles(application.arguments),
            ),
        }
    }
    for handle in state.statement_nodes.handles() {
        let statement = program.statement_table.statement(handle);
        let copied = match statement {
            // Copy assembly graphs and include their operands in `roots` so
            // substitution updates them like any other expression.
            StatementNode::Assembly(point) => {
                if let crate::source_state::statement::AssemblyControlPoint::Entry(graph) = point {
                    let graph = program.statement_table.assembly(*graph);
                    roots.extend_from_slice(
                        program.statement_table.expression_handles(graph.primitives),
                    );
                    roots.extend(graph.scratch);
                }
                true
            }
            StatementNode::AssemblyFact(_) => true,
            StatementNode::Call(call) => call.reflected_field_origin.is_none(),
            StatementNode::LocalData(local) => local.reflected_query_origin.is_none(),
            StatementNode::Assignment(_)
            | StatementNode::Expression(_)
            | StatementNode::Evaluate { .. }
            | StatementNode::Transition(_) => true,
        };
        if !copied {
            return Err(unserved(
                "a copied statement has unserved retained metadata",
            ));
        }
        roots.extend(
            program
                .tables
                .expression_roots(statement)
                .into_iter()
                .map(|(_, root)| root),
        );
    }
    let mut types = program
        .state_parameters(state)
        .iter()
        .map(|parameter| parameter.type_reference)
        .chain([state.return_type])
        .collect::<Vec<_>>();
    for edge in program.machine_trait_conformances(machine) {
        types.extend_from_slice(
            program
                .type_reference_table
                .type_reference_handles(edge.arguments),
        );
    }
    types.extend(fact_types);
    for root in roots.into_iter().filter(|root| root.is_valid()) {
        let mut root_copied = true;
        program.subtree_for_each(root, SubtreeEdges::default(), |_handle, node| {
            if !root_copied {
                return;
            }
            root_copied = match node {
                ExpressionNode::Call(call) => {
                    // Keep layout queries and interrupt requests; specialization
                    // substitutes their operands and clears prepared registrations.
                    call.quotient_operation.is_none() && call.private_layout_operation.is_none()
                }
                ExpressionNode::Cast(cast) => cast_indices_can_be_copied(program, cast),
                _ => true,
            };
        });
        if !root_copied {
            return Err(unserved(
                "a copied expression has unserved retained metadata",
            ));
        }
        types.extend(
            crate::source_state::references::collect_expression_references(program, root)
                .type_references,
        );
    }
    Ok((machine.clone(), state.clone(), types))
}

/// Checks that written cast domain arguments match the stored domain instance
/// before substitution updates both.
fn cast_indices_can_be_copied(
    program: &TypedTrees,
    cast: &crate::source_state::expression::TableCastExpression,
) -> bool {
    use crate::source_state::domain;
    use std::borrow::Cow;

    if cast.semantic_domain_arguments.is_empty() {
        return true;
    }
    let symbol = cast.semantic_domain_symbol;
    let Some(definition) = program.domain_definition(symbol) else {
        return false;
    };
    let Some(retained) = program.domain_arguments_for_instance(symbol, cast.semantic_domain_id)
    else {
        return false;
    };
    let implicit = usize::from(domain::has_carrier_parameter(program, definition));
    let Some(carrier) = retained.get(..implicit) else {
        return false;
    };
    let written = program
        .type_reference_table
        .type_reference_handles(cast.semantic_domain_arguments);
    let complete = if carrier.is_empty() {
        Cow::Borrowed(written)
    } else {
        Cow::Owned([carrier, written].concat())
    };
    domain::indexed_domain_instance_name(
        program,
        definition,
        program.domain_type_parameters(definition),
        &complete,
    )
    .is_ok_and(|name| program.semantic_domains.name(cast.semantic_domain_id) == Some(name.as_str()))
}

/// Clones `expression` into fresh rows of `program` via a reused staging table
/// and remaps its symbols.
fn copy_expression(
    program: &mut TypedTrees,
    staging: &mut ExpressionTable,
    expression: ExpressionHandle,
    symbols: SymbolRebinding<'_>,
) -> ExpressionHandle {
    if !expression.is_valid() {
        return expression;
    }
    let staged = staging.copy_from(&program.expression_table, expression);
    let copied = program.expression_table.copy_from(staging, staged);
    program.expression_table.remap_symbols_in(copied, symbols);
    copied
}

/// Returns false when `reference` peels strictly through single-child wrappers
/// (`Reference`, `Slice`, `FixedArray` with literal/const-parameter length) to
/// a leaf (`Named` or `Unit`), guaranteeing zero embedded type expressions.
fn may_contain_embedded_type_expression(
    program: &TypedTrees,
    mut reference: TypeReferenceHandle,
) -> bool {
    use crate::source_state::types::FixedArrayLength;

    let max_depth = program.type_reference_table.type_reference_count().max(1);
    for _ in 0..max_depth {
        if !reference.is_valid() {
            return false;
        }
        match program.type_reference_table.type_reference(reference) {
            TypeReferenceNode::Named { .. } | TypeReferenceNode::Unit => return false,
            TypeReferenceNode::Reference { referee, .. } => reference = *referee,
            TypeReferenceNode::Slice { element_type } => reference = *element_type,
            TypeReferenceNode::FixedArray {
                element_type,
                length: FixedArrayLength::Literal(_) | FixedArrayLength::ConstParameter { .. },
            } => reference = *element_type,
            TypeReferenceNode::Callable { .. }
            | TypeReferenceNode::Constrained { .. }
            | TypeReferenceNode::FixedArray { .. }
            | TypeReferenceNode::Generic { .. }
            | TypeReferenceNode::ConstExpression(_) => return true,
        }
    }
    true
}

/// Returns true if any non-contract embedded type expression lacks a valid
/// static operand for the copier to carry over.
fn has_unserved_type_expression(
    program: &TypedTrees,
    references: &[TypeReferenceHandle],
    staging: &mut Option<TypedTreeTables>,
    embedded: &mut Vec<typed_trees::types::TypeExpressionCopy>,
) -> bool {
    for &reference in references {
        if !may_contain_embedded_type_expression(program, reference) {
            continue;
        }
        let table = staging.get_or_insert_with(TypedTreeTables::default);
        embedded.clear();
        table.copy_type_reference_with_expressions(&program.tables, reference, embedded);
        if embedded.iter().any(|copied| {
            !copied.contract_expression
                && program
                    .static_operand_from_type_reference(copied.source)
                    .is_err()
        }) {
            return true;
        }
    }
    false
}

/// Fresh symbols and originals produced by copying a declaration tree.
pub(super) struct CopiedDeclarations {
    pub(super) machine: SymbolHandle,
    pub(super) state: SymbolHandle,
    pub(super) symbols: PreparedSymbolRebinding,
    pub(super) originals: Vec<(Machine, State)>,
}

/// Copies termination premises and ranking expressions using the fresh
/// parameter symbols; checked termination summaries are never inherited.
fn copy_progress(
    program: &mut TypedTrees,
    source_symbol: SymbolHandle,
    machine: &mut Machine,
    symbols: SymbolRebinding<'_>,
) -> Served<()> {
    if let source_declarations::TerminationInterface::Published(
        source_declarations::TerminationGuarantee::Terminates { premises },
    ) = &mut machine.termination_plan.interface
    {
        for premise in premises {
            premise.subject.root = symbols.lookup(premise.subject.root).ok_or(Stop::Defect(
                "a copied progress premise lost its original parameter",
            ))?;
            for field in &mut premise.subject.projections {
                *field = symbols.lookup(*field).unwrap_or(*field);
            }
        }
    }
    if let Some(mut custody) = program
        .ranking_expression_custody_for(source_symbol)
        .cloned()
    {
        let mut staging = ExpressionTable::default();
        custody.machine = machine.symbol;
        for expression in custody
            .subjects
            .iter_mut()
            .chain(&mut custody.view_arguments)
            .chain(custody.rank_range.iter_mut())
        {
            *expression = copy_expression(program, &mut staging, *expression, symbols);
        }
        program.ranking_expression_custody.push(custody);
    }
    Ok(())
}

/// Copies a validated declaration tree with the given static bindings; the
/// caller records any application or selection link separately.
pub(super) fn copy_declarations(
    program: &mut TypedTrees,
    template_symbol: SymbolHandle,
    operands: &[Operand],
) -> Served<CopiedDeclarations> {
    copy_declarations_with_region_binders(program, template_symbol, operands, None, true)
}

// If a type equation supplies a lifetime omitted from a reference argument,
// attach that lifetime to the specialized signature while keeping access and
// referent unchanged for later equality checking.
fn reference_with_declared_lifetime(
    program: &mut TypedTrees,
    template: &Machine,
    parameter: SymbolHandle,
    actual: TypeReferenceHandle,
) -> Served<TypeReferenceHandle> {
    if template.declared_type_equations.is_empty() {
        return Ok(actual);
    }
    let table = &program.type_reference_table;
    let TypeReferenceNode::Reference {
        lifetime: None,
        access,
        referee,
    } = *table.type_reference(actual)
    else {
        return Ok(actual);
    };
    for equation in program
        .declared_type_equations
        .span_or_empty(template.declared_type_equations)
    {
        if !matches!(table.type_reference(equation.parameter), TypeReferenceNode::Named {symbol, ..} if *symbol == parameter)
        {
            continue;
        }
        let TypeReferenceNode::Reference {
            lifetime: Some(name),
            ..
        } = table.type_reference(equation.definition)
        else {
            continue;
        };
        let region = crate::source_state::type_identity::lifetime_parameter_identity(
            program,
            template.symbol,
            name.as_str(),
        )
        .ok_or_else(|| unserved("reference equation has no declared lifetime"))?;
        let node = TypeReferenceNode::Reference {
            referee,
            access,
            lifetime: Some(name.clone()),
        };
        let table = &mut program.type_reference_table;
        let result = table.fresh_occurrence(actual);
        table.replace_type_reference(result, node);
        table
            .retain_operand_lifetime_owner(result, template.symbol)
            .map_err(unserved)?;
        table
            .retain_operand_lifetimes(result, [region])
            .map_err(unserved)?;
        return Ok(result);
    }
    Ok(actual)
}

fn copy_declarations_with_region_binders(
    program: &mut TypedTrees,
    template_symbol: SymbolHandle,
    operands: &[Operand],
    specialization_application: Option<StaticMachineApplicationHandle>,
    retain_originals: bool,
) -> Served<CopiedDeclarations> {
    let parts = template(program, template_symbol)?;
    let single_bound = match operands {
        [single] => Some(symbol_order(single.parameter)),
        _ => None,
    };
    let bound_parameters = if operands.len() > 1 {
        let mut params = operands
            .iter()
            .map(|operand| symbol_order(operand.parameter))
            .collect::<Vec<_>>();
        if !params.is_sorted() {
            params.sort_unstable();
        }
        params
    } else {
        Vec::new()
    };
    let is_bound = |symbol| {
        let key = symbol_order(symbol);
        if let Some(single) = single_bound {
            return single == key;
        }
        !bound_parameters.is_empty() && bound_parameters.binary_search(&key).is_ok()
    };
    let selections = selections(program, operands)?;
    // Validate and stage the whole tree before adding any generated symbols.
    let mut staging = TypedTreeTables::default();
    let mut embedded = Vec::new();
    let mut staged = Vec::with_capacity(parts.len());
    for (_, state) in &parts {
        staged.push(staging.copy_statement_nodes_with_type_expressions(
            &program.tables,
            state.statement_nodes,
            &mut embedded,
        ));
    }
    if embedded.iter().any(|copied| {
        !copied.contract_expression
            && program
                .static_operand_from_type_reference(copied.source)
                .is_err()
    }) {
        return Err(unserved(
            "a copied body has an embedded type expression without a retained static operand",
        ));
    }
    embedded.clear();
    // Type iteration starts at a 0-based count; expression iteration starts at 1-based ID.
    let type_start = program.type_reference_table.type_reference_count();
    let expression_start = program.expression_table.expression_count() + 1;
    let base_name = parts[0].0.name.as_str();
    let mut root_name = String::with_capacity(base_name.len() + 24 + operands.len() * 8);
    root_name.push_str(base_name);
    root_name.push_str("$specialized$");
    for (index, operand) in operands.iter().enumerate() {
        if index > 0 {
            root_name.push('$');
        }
        root_name.push_str(&operand.spelled(program));
    }
    root_name.push('$');
    use std::fmt::Write as _;
    let _ = write!(root_name, "{}", program.symbols.symbols().len() + 1);
    let machine_symbol = program.symbols.insert_generated_root_from(
        template_symbol,
        SymbolKind::Machine,
        &root_name,
    );
    let runtime_value_operands = operands
        .iter()
        .filter_map(|operand| match operand.value {
            StaticMachineBindingValue::RuntimeValue { type_reference, .. } => {
                Some((operand.parameter, type_reference))
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    let mut renamed = PreparedSymbolRebinding::default();
    record_symbol(&mut renamed, template_symbol, machine_symbol, false)?;
    // Allocate all copied symbols before rebinding bodies so sibling and recursive calls resolve.
    let mut machine_children: Vec<(SymbolHandle, SymbolKind, Identifier)> = Vec::new();
    let mut state_children: Vec<(SymbolHandle, SymbolKind, Identifier)> = Vec::new();
    for (source, source_state) in &parts {
        let owner = renamed.execution_symbol(source.symbol).ok_or(Stop::Defect(
            "a copied nested declaration lost its lexical owner",
        ))?;
        let nested = |parent| {
            program
                .symbols
                .child_handles(parent)
                .into_iter()
                .flatten()
                .filter(|symbol| program.symbols.get(*symbol).kind == SymbolKind::Machine)
                .map(|symbol| {
                    (
                        symbol,
                        SymbolKind::Machine,
                        program
                            .machine_by_symbol(symbol)
                            .expect("preflighted child")
                            .name
                            .clone(),
                    )
                })
        };
        machine_children.clear();
        machine_children.push((
            source_state.symbol,
            SymbolKind::State,
            source_state.name.clone(),
        ));
        machine_children.extend(nested(source.symbol));
        machine_children.extend(
            program
                .machine_type_parameters(source)
                .iter()
                .filter(|parameter| {
                    program.symbols.get(parameter.symbol).parent == source.symbol
                        && !is_bound(parameter.symbol)
                })
                .map(|parameter| {
                    (
                        parameter.symbol,
                        SymbolKind::TypeParameter,
                        parameter.name.clone(),
                    )
                }),
        );
        // Promote runtime-value generic parameters to leading ordinary parameters
        // so later parameter and return types can reference them.
        state_children.clear();
        if source.symbol == template_symbol {
            for &(parameter, _) in &runtime_value_operands {
                state_children.push((
                    parameter,
                    SymbolKind::Parameter,
                    Identifier::generated(program.symbols.name(parameter)),
                ));
            }
        }
        state_children.extend(
            program
                .state_parameters(source_state)
                .iter()
                .map(|parameter| {
                    (
                        parameter.symbol,
                        SymbolKind::Parameter,
                        parameter.name.clone(),
                    )
                }),
        );
        state_children.extend(
            program
                .body_statement_spans(source_state.statement_nodes)
                .into_iter()
                .flat_map(|span| program.statement_table.statements(span))
                .filter_map(|statement| statement.as_local_data())
                .filter(|local| local.symbol.is_valid())
                .map(|local| (local.symbol, SymbolKind::Local, local.name.clone())),
        );
        state_children.extend(nested(source_state.symbol));

        copy_child_symbols(program, owner, &machine_children, &mut renamed)?;
        let state = copied_symbol(&renamed, source_state.symbol)?;
        copy_child_symbols(program, state, &state_children, &mut renamed)?;
    }
    let state_symbol = copied_symbol(&renamed, parts[0].1.symbol)?;
    let symbols = renamed.rebinding();
    let mut substitutions = Vec::with_capacity(operands.len());
    let (mut lifetimes, generalized_refs, mut operand_region_formals) =
        if let Some(application) = specialization_application {
            let mut lifetimes = parts[0].0.lifetime_parameters.clone();
            let supplier = program
                .expression_table
                .static_machine_application(application)
                .lexical_owner;
            let region_operands = operands
                .iter()
                .filter_map(|operand| match &operand.value {
                    StaticMachineBindingValue::Type(actual) => {
                        Some((operand.parameter, *actual, false))
                    }
                    StaticMachineBindingValue::Const(actual)
                        if program.is_applied_conformance_reference(*actual) =>
                    {
                        Some((operand.parameter, *actual, true))
                    }
                    StaticMachineBindingValue::Machine(selection)
                        if selection.is_lifetime_only_application()
                            && selection.type_reference.is_valid() =>
                    {
                        Some((operand.parameter, selection.type_reference, true))
                    }
                    _ => None,
                })
                .collect::<Vec<_>>();
            let (refs, formals) = program
                .generalize_specialization_operands(
                    template_symbol,
                    supplier,
                    machine_symbol,
                    &mut lifetimes,
                    &region_operands,
                )
                .map_err(unserved)?;
            (Some(lifetimes), refs, formals)
        } else {
            (None, Vec::new(), Vec::new())
        };
    let mut generalized_iter = generalized_refs.into_iter();
    for operand in operands {
        let reference = match &operand.value {
            StaticMachineBindingValue::Type(actual) => {
                let reference = if specialization_application.is_some() {
                    generalized_iter.next().ok_or(Stop::Defect(
                        "generalized specialization lost a type operand",
                    ))?
                } else {
                    *actual
                };
                reference_with_declared_lifetime(
                    program,
                    &parts[0].0,
                    operand.parameter,
                    reference,
                )?
            }
            StaticMachineBindingValue::Const(actual) => {
                if specialization_application.is_some()
                    && program.is_applied_conformance_reference(*actual)
                {
                    generalized_iter.next().ok_or(Stop::Defect(
                        "generalized specialization lost a conformance operand",
                    ))?
                } else {
                    *actual
                }
            }
            StaticMachineBindingValue::RuntimeValue { .. } => {
                let fresh = copied_symbol(&renamed, operand.parameter)?;
                let name = Identifier::generated(program.symbols.name(fresh));
                program
                    .type_reference_table
                    .insert(TypeReferenceNode::Named {
                        symbol: fresh,
                        name,
                    })
            }
            StaticMachineBindingValue::Machine(selection)
                if specialization_application.is_some()
                    && selection.is_lifetime_only_application()
                    && selection.type_reference.is_valid() =>
            {
                generalized_iter.next().ok_or(Stop::Defect(
                    "generalized specialization lost a lifetime-qualified callback operand",
                ))?
            }
            StaticMachineBindingValue::Machine(selection)
                if selection.application.is_some()
                    || selection.evidence_projection.is_some()
                    || selection.requirement_binding.is_some() =>
            {
                program
                    .static_operand_type_reference(selection)
                    .map_err(Stop::Defect)?
            }
            StaticMachineBindingValue::Machine(selection) => {
                // Calls target a state, while data types reference the machine
                // declaration; normalize to the machine symbol without altering call bindings.
                let declaration = program
                    .unique_machine_by_entry_state_symbol(selection.symbol)
                    .map_or(selection.symbol, |(machine, _)| machine.symbol);
                let name = Identifier::generated(program.symbols.name(declaration));
                program
                    .type_reference_table
                    .insert(TypeReferenceNode::Named {
                        symbol: declaration,
                        name,
                    })
            }
            _ => continue,
        };
        substitutions.push((operand.parameter, reference));
    }
    let bound_count = parts[0].0.type_parameters.count();
    let part_meta = parts
        .iter()
        .map(|(source, source_state)| (source.symbol, source_state.symbol, source.type_parameters))
        .collect::<Vec<_>>();
    let mut root_name = Some(root_name);
    let mut copied = Vec::with_capacity(parts.len());
    let (originals, work_parts): (Vec<(Machine, State)>, Vec<(Machine, State)>) =
        if retain_originals {
            let cloned = parts.clone();
            (parts, cloned)
        } else {
            (Vec::new(), parts)
        };
    for ((mut machine, mut state), staged) in work_parts.into_iter().zip(staged) {
        let first_expression = program.expression_table.expression_count() + 1;
        let source_symbol = machine.symbol;
        let source_type_parameters = machine.type_parameters;
        let source_contracts = machine.contracts;
        let source_state_symbol = state.symbol;
        let source_state_parameters = state.parameters;
        let source_state_contracts = state.contracts;
        machine.symbol = copied_symbol(&renamed, source_symbol)?;
        if source_symbol == template_symbol {
            machine.name = Identifier::generated(
                root_name
                    .take()
                    .expect("template root appears once in parts"),
            );
            if let Some(generalized_lifetimes) = lifetimes.take() {
                machine.lifetime_parameters = generalized_lifetimes;
            }
        }
        machine.is_public = false;
        copy_progress(program, source_symbol, &mut machine, symbols)?;
        machine.type_parameters = if source_type_parameters.is_empty() {
            HandleSpan::empty()
        } else {
            let remaining = program
                .tables
                .data_type_parameters
                .span_or_empty(source_type_parameters)
                .iter()
                .filter(|parameter| !is_bound(parameter.symbol))
                .cloned()
                .map(|mut parameter| {
                    parameter.symbol = copied_symbol(&renamed, parameter.symbol)?;
                    Ok(parameter)
                })
                .collect::<Served<Vec<_>>>()?;
            if remaining.is_empty() {
                HandleSpan::empty()
            } else {
                program.tables.data_type_parameters.insert_many(remaining)
            }
        };
        machine.conformance_bounds.clear();
        machine.contracts = HandleSpan::empty();
        machine.states = HandleSpan::empty();
        if !source_contracts.is_empty() {
            let source_list = program
                .signature_contracts
                .span_or_empty(source_contracts)
                .to_vec();
            let mut copied_contracts = Vec::with_capacity(source_list.len());
            for contract in &source_list {
                copied_contracts.push(
                    program
                        .copy_callable_contract(contract, symbols, &substitutions, source_symbol)
                        .map_err(unserved)?,
                );
            }
            machine.contracts = program.signature_contracts.insert_many(copied_contracts);
        }
        state.symbol = copied_symbol(&renamed, source_state_symbol)?;
        state.parameters = HandleSpan::empty();
        state.contracts = HandleSpan::empty();
        embedded.clear();
        state.statement_nodes = program.tables.copy_statement_nodes_with_type_expressions(
            &staging,
            staged,
            &mut embedded,
        );
        program
            .tables
            .remap_statement_symbols(state.statement_nodes, symbols);
        let promoted_len = if source_symbol == template_symbol {
            runtime_value_operands.len()
        } else {
            0
        };
        let total_params = promoted_len + source_state_parameters.len();
        if total_params > 0 {
            let mut parameters = Vec::with_capacity(total_params);
            if source_symbol == template_symbol {
                for &(source_parameter, carrier_type) in &runtime_value_operands {
                    let fresh = copied_symbol(&renamed, source_parameter)?;
                    let name = Identifier::generated(program.symbols.name(source_parameter));
                    parameters.push(crate::source_state::signature::StateParameter {
                        symbol: fresh,
                        name,
                        type_reference: carrier_type,
                        is_const: false,
                        is_mutable: false,
                        relevance: language_core::BindingRelevance::Relevant,
                    });
                }
            }
            if !source_state_parameters.is_empty() {
                for mut parameter in program
                    .state_parameters
                    .span_or_empty(source_state_parameters)
                    .iter()
                    .cloned()
                {
                    parameter.symbol = copied_symbol(&renamed, parameter.symbol)?;
                    parameters.push(parameter);
                }
            }
            state.parameters = program.state_parameters.insert_many(parameters);
        }
        if !source_state_contracts.is_empty() {
            let source_list = program
                .signature_contracts
                .span_or_empty(source_state_contracts)
                .to_vec();
            let mut copied_contracts = Vec::with_capacity(source_list.len());
            for contract in &source_list {
                copied_contracts.push(
                    program
                        .copy_callable_contract(contract, symbols, &substitutions, source_symbol)
                        .map_err(unserved)?,
                );
            }
            state.contracts = program.signature_contracts.insert_many(copied_contracts);
        }
        let expression_count = program.expression_table.expression_count() + 1 - first_expression;
        let body = CopiedCallableBody {
            first_expression,
            expression_count,
            statements: program
                .body_statement_handles(state.statement_nodes)
                .collect(),
        };
        copied.push((machine, state, body));
    }
    let record_receivers = copied_record_receivers(
        program,
        copied
            .iter()
            .map(|(machine, _, body)| (machine.symbol, body)),
        operands,
        &substitutions,
    );
    // Substitute requirement dispatches and forwarded operands while calls still
    // name their original parameters.
    for (machine, _, body) in &copied {
        select_requirements(program, body, &selections);
        substitute_arguments(program, body, machine.symbol, operands, &substitutions)?;
    }
    let mut header_positions = Vec::with_capacity(copied.len());
    let mut bodies = Vec::with_capacity(copied.len());
    for ((mut machine, state, body), &(source_symbol, _, _)) in copied.into_iter().zip(&part_meta) {
        let copied_machine = machine.symbol;
        let position = program.roots.machines.len();
        program.push_machine_state(&mut machine, state);
        program.push_machine(machine);
        header_positions.push((source_symbol, position));
        bodies.push((source_symbol, copied_machine, body));
    }
    if let Some(application) = specialization_application {
        // Record the enclosing application's specialization entry for each nested child.
        let mut conformance_arguments: Vec<SymbolHandle> = operands
            .iter()
            .filter(|operand| matches!(operand.value, StaticMachineBindingValue::Conformance(_)))
            .filter_map(Operand::declaration)
            .collect();
        for (index, &(source_symbol, source_state_symbol, source_type_parameters)) in
            part_meta.iter().enumerate()
        {
            // Keep the child's own prefix of enclosing parameter handles so
            // downstream correspondence checks see the child's signature references.
            if source_type_parameters.count() < bound_count {
                return Err(Stop::Defect("a copied child lost its enclosing binders"));
            }
            let template_parameters =
                HandleSpan::from_parts_or_empty(source_type_parameters.start(), bound_count);
            let is_last = index + 1 == part_meta.len();
            program.machine_specializations.push(MachineSpecialization {
                template: source_symbol,
                instance: copied_symbol(&renamed, source_symbol)?,
                template_parameters,
                binding_application: application,
                states: program.captured_machine_states.insert_many([
                    crate::source_state::CapturedMachineState {
                        template: source_state_symbol,
                        instance: copied_symbol(&renamed, source_state_symbol)?,
                    },
                ]),
                conformance_arguments: if is_last {
                    std::mem::take(&mut conformance_arguments)
                } else {
                    conformance_arguments.clone()
                },
                operand_region_formals: if source_symbol == template_symbol {
                    std::mem::take(&mut operand_region_formals)
                } else {
                    Vec::new()
                },
                ..MachineSpecialization::default()
            });
        }
    }
    program
        .apply_copied_callable_headers(header_positions, symbols, &substitutions)
        .map_err(Stop::Defect)?;
    let body_entries = bodies
        .iter()
        .map(|(source, copied_machine, body)| (*source, *copied_machine, body));
    program
        .apply_copied_callable_bodies(body_entries, symbols, &substitutions)
        .map_err(Stop::Defect)?;
    substitute_record_receivers(program, &record_receivers)?;
    substitute_widths(program, type_start, operands)?;
    substitute_values(program, expression_start, operands)?;
    select_closed_overloads(program, expression_start, template_symbol, machine_symbol)?;
    settle_const_expressions(program, type_start, operands)?;
    // Prepare substituted data views for copied type references before later
    // stages query their fields or identities; open child applications stay open.
    data_applications::prepare_from(program, type_start).map_err(Stop::Rejected)?;
    Ok(CopiedDeclarations {
        machine: machine_symbol,
        state: state_symbol,
        symbols: renamed,
        originals,
    })
}

/// Validates callable operand shapes, copies the template tree, and records
/// `application` on every generated `MachineSpecialization`.
pub(super) fn generate(
    program: &mut TypedTrees,
    template_symbol: SymbolHandle,
    application: StaticMachineApplicationHandle,
    operands: &[Operand],
) -> Served<Generated> {
    if operands
        .iter()
        .any(|operand| matches!(operand.value, StaticMachineBindingValue::Machine(_)))
    {
        let bound = operands
            .iter()
            .filter_map(|operand| match operand.value {
                StaticMachineBindingValue::Type(reference)
                | StaticMachineBindingValue::Const(reference) => {
                    Some((operand.parameter, callable_binder::Bound::Type(reference)))
                }
                _ => None,
            })
            .collect::<Vec<_>>();
        for operand in operands {
            let StaticMachineBindingValue::Machine(argument) = &operand.value else {
                continue;
            };
            let binder = program
                .retained_static_machine_contract(operand.parameter)
                .ok_or(Stop::Defect("a callable operand lost its published binder"))?
                .signature();
            let machine = if !argument.symbol.is_valid() {
                None
            } else {
                match program.symbols.get(argument.symbol).kind {
                    SymbolKind::Machine => program.machine_by_symbol(argument.symbol),
                    SymbolKind::State => program
                        .unique_machine_by_entry_state_symbol(argument.symbol)
                        .map(|(machine, _)| machine),
                    _ => None,
                }
            }
            .ok_or(unserved("a static callable argument has no machine entry"))?;
            callable_binder::binder_shape(
                program,
                binder,
                machine,
                &format!(
                    "`{}::{}`",
                    program.symbols.name(template_symbol),
                    program.symbols.name(operand.parameter)
                ),
                &bound,
                None,
            )?;
        }
    }
    let copied = copy_declarations_with_region_binders(
        program,
        template_symbol,
        operands,
        Some(application),
        false,
    )?;
    Ok(Generated {
        machine: copied.machine,
        state: copied.state,
    })
}

/// Allocates fresh child symbols under `owner` and records their old-to-new map
/// (including authored mappings for parameters, type parameters, and locals).
fn copy_child_symbols(
    program: &mut TypedTrees,
    owner: SymbolHandle,
    children: &[(SymbolHandle, SymbolKind, Identifier)],
    renamed: &mut PreparedSymbolRebinding,
) -> Served<()> {
    let fresh = program.symbols.insert_generated_children_from(
        owner,
        children
            .iter()
            .map(|(symbol, kind, name)| (*symbol, *kind, name.as_str())),
    );
    for ((original, kind, _), copy) in children.iter().zip(fresh.handles()) {
        let authored = matches!(
            kind,
            SymbolKind::Parameter | SymbolKind::TypeParameter | SymbolKind::Local
        );
        record_symbol(renamed, *original, copy, authored)?;
    }
    Ok(())
}

fn record_symbol(
    symbols: &mut PreparedSymbolRebinding,
    source: SymbolHandle,
    fresh: SymbolHandle,
    authored: bool,
) -> Served<()> {
    if symbols.insert_execution(source, fresh).is_some()
        || (authored && symbols.insert_authored(source, fresh).is_some())
    {
        return Err(Stop::Defect(
            "a copied declaration has repeated source coordinates",
        ));
    }
    Ok(())
}

pub(super) fn copied_symbol(
    symbols: &PreparedSymbolRebinding,
    source: SymbolHandle,
) -> Served<SymbolHandle> {
    symbols
        .execution_symbol(source)
        .ok_or(Stop::Defect("a copied declaration lost its fresh symbol"))
}
