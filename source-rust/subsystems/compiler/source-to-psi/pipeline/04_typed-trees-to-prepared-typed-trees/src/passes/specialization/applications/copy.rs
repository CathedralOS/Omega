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
    copied_record_receivers, select_requirements, settle_const_expressions, substitute_arguments,
    substitute_record_receivers, substitute_values, substitute_widths,
};
use super::{Generated, symbol_order};

/// A declaration tree is copied as one unit: every child keeps its lexical
/// owner, and calls between siblings resolve only after all fresh symbols
/// exist. Runtime values remain explicit parameters; this supplies only the
/// enclosing declaration's already selected static context.
pub(super) fn template(
    program: &TypedTrees,
    symbol: SymbolHandle,
) -> Served<Vec<(Machine, State)>> {
    let root = program
        .machine_by_symbol(symbol)
        .ok_or_else(|| unserved("a declaration template has no exact machine"))?;
    // Cloning a signature can give a captured binder's carrier or contract
    // fresh type-reference handles. Its declaration symbol still identifies
    // the same enclosing binder, whose application was checked at the owner.
    let mut parameters = program
        .machine_callable_parameters(root)
        .into_iter()
        .map(|parameter| parameter.symbol)
        .collect::<Vec<_>>();
    parameters.sort_unstable_by_key(|symbol| symbol_order(*symbol));
    if parameters.windows(2).any(|pair| pair[0] == pair[1]) {
        return Err(unserved("a declaration template repeats a callable binder"));
    }
    let mut pending = vec![symbol];
    let mut parts = Vec::new();
    let mut position = 0;
    while position < pending.len() {
        let declaration = pending[position];
        let (machine, state, types) = copied_parts(program, declaration)?;
        // Enclosing binders use this application. Independent type binders
        // remain on the copied child and receive their own later application.
        // Other independent binder kinds need their full interface copied.
        if position != 0
            && program
                .machine_callable_parameters(&machine)
                .iter()
                .any(|parameter| {
                    parameters
                        .binary_search_by_key(&symbol_order(parameter.symbol), |symbol| {
                            symbol_order(*symbol)
                        })
                        .is_err()
                        && parameter.kind != TypeParameterKind::Type
                })
        {
            return Err(unserved(
                "a nested declaration has static binders different from its enclosing template",
            ));
        }
        if has_unserved_type_expression(program, &types) {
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

/// The machine and its state, with every type the copy will have to copy:
/// the signature's and the ones the contract and body expressions hold.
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
    // Lifetimes remain binders of each copied declaration. The shared type
    // copier preserves their supplying owners, and the specialization receipt
    // identifies the original declaration; invocation regions do not select a
    // separate executable body.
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
    let plain_satisfies = program
        .machine_trait_conformances(machine)
        .iter()
        .all(|edge| {
            edge.external_binding.is_none()
                && edge.external_binding_source_span.is_none()
                && !edge.via_expression.is_valid()
                && edge.alias.is_none()
        });
    let plain = ((machine.body_is_present
        && machine.supply_mode == source_declarations::MachineSupplyMode::CheckedBody)
        || sealed_header)
        && machine.owned_data.is_empty()
        && plain_satisfies
        && program.signature_invokes.span(machine.invokes).is_some()
        && (!machine.attached_data_symbol.is_valid() || attached_namespace_only)
        && (!machine.attached_data_application.is_valid() || attached_namespace_only)
        && (!machine.generic_data_template.is_valid() || attached_namespace_only)
        && !machine.structural_type_equations_pending
        && !machine.service_reach_is_installation_bound
        && (sealed_header
            || plan.checked_summary == source_declarations::TerminationGuarantee::NoGuarantee)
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
            // The shared statement copier carries an assembly block's graph,
            // operands and facts; the operands join the roots below so the
            // copy substitutes inside them as it does in any expression.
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
    let mut copied = true;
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
        types.extend(
            crate::source_state::references::collect_expression_references(program, root)
                .type_references,
        );
        program.subtree_for_each(root, SubtreeEdges::default(), |_handle, node| {
            copied &= match node {
                ExpressionNode::Call(call) => {
                    // The shared expression copier retains layout queries and
                    // installed interrupt requests; specialization substitutes
                    // their static operands and clears prepared registrations
                    // so the copied machine prepares its own closed registrar.
                    call.quotient_operation.is_none() && call.private_layout_operation.is_none()
                }
                ExpressionNode::Cast(cast) => cast_indices_can_be_copied(program, cast),
                _ => true,
            };
        });
    }
    if !copied {
        return Err(unserved(
            "a copied expression has unserved retained metadata",
        ));
    }
    Ok((machine.clone(), state.clone(), types))
}

/// The copier substitutes both the written indices and the retained domain
/// instance. They must describe the same application before substitution.
fn cast_indices_can_be_copied(
    program: &TypedTrees,
    cast: &crate::source_state::expression::TableCastExpression,
) -> bool {
    use crate::source_state::domain;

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
    let complete = [carrier, written].concat();
    domain::indexed_domain_instance_name(
        program,
        definition,
        program.domain_type_parameters(definition),
        &complete,
    )
    .is_ok_and(|name| program.semantic_domains.name(cast.semantic_domain_id) == Some(name.as_str()))
}

/// Copies `expression` into fresh rows of the same program and renames the
/// declarations it mentions. The copy passes through a table of its own
/// because the expression table copies only from another table.
fn copy_expression(
    program: &mut TypedTrees,
    expression: ExpressionHandle,
    symbols: SymbolRebinding<'_>,
) -> ExpressionHandle {
    if !expression.is_valid() {
        return expression;
    }
    let mut staging = ExpressionTable::default();
    let staged = staging.copy_from(&program.expression_table, expression);
    let copied = program.expression_table.copy_from(&staging, staged);
    program.expression_table.remap_symbols_in(copied, symbols);
    copied
}

/// Canonical value operands are carried by the shared type copier, not
/// evaluated again here. Tagged contract/callee graphs keep their copied
/// owners and ordinary checks; only constant type roots need this evaluator.
fn has_unserved_type_expression(program: &TypedTrees, references: &[TypeReferenceHandle]) -> bool {
    let mut staging = TypedTreeTables::default();
    let mut embedded = Vec::new();
    for reference in references.iter().filter(|reference| reference.is_valid()) {
        staging.copy_type_reference_with_expressions(&program.tables, *reference, &mut embedded);
    }
    embedded.iter().any(|copied| {
        !copied.contract_expression
            && program
                .static_operand_from_type_reference(copied.source)
                .is_err()
    })
}

/// Structural result of the one declaration copier. This mapping names
/// actual fresh declarations; it grants no conformance or execution receipt.
pub(super) struct CopiedDeclarations {
    pub(super) machine: SymbolHandle,
    pub(super) state: SymbolHandle,
    pub(super) symbols: PreparedSymbolRebinding,
    pub(super) originals: Vec<(Machine, State)>,
}

/// A copied body must prove the same progress promise using its own formals.
/// Copy the original witness expressions with the body; rendered witness names
/// cannot identify the fresh parameters, and no checked summary is inherited.
fn copy_progress(
    program: &mut TypedTrees,
    source: &Machine,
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
        .ranking_expression_custody_for(source.symbol)
        .cloned()
    {
        custody.machine = machine.symbol;
        for expression in custody
            .subjects
            .iter_mut()
            .chain(&mut custody.view_arguments)
            .chain(custody.rank_range.iter_mut())
        {
            *expression = copy_expression(program, *expression, symbols);
        }
        program.ranking_expression_custody.push(custody);
    }
    Ok(())
}

/// Copies one validated declaration tree at the supplied static bindings.
/// The caller retains its actual application/selection association separately.
pub(super) fn copy_declarations(
    program: &mut TypedTrees,
    template_symbol: SymbolHandle,
    operands: &[Operand],
) -> Served<CopiedDeclarations> {
    copy_declarations_with_region_binders(program, template_symbol, operands, None)
}

// A type equation can name the lifetime omitted from a supplied reference.
// Use that binder in the generated signature, leaving the actual access and
// pointee intact for the original equality requirement to check.
fn reference_with_declared_lifetime(
    program: &mut TypedTrees,
    template: &Machine,
    parameter: SymbolHandle,
    actual: TypeReferenceHandle,
) -> Served<TypeReferenceHandle> {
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
) -> Served<CopiedDeclarations> {
    let parts = template(program, template_symbol)?;
    let mut bound_parameters = operands
        .iter()
        .map(|operand| symbol_order(operand.parameter))
        .collect::<Vec<_>>();
    bound_parameters.sort_unstable();
    let is_bound = |symbol| {
        bound_parameters
            .binary_search(&symbol_order(symbol))
            .is_ok()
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
    // Type-row iteration takes a storage offset; expression iteration takes
    // an arena identity. Keep the first copied type in the prepared range.
    let type_start = program.type_reference_table.type_reference_count();
    let expression_start = program.expression_table.expression_count() + 1;
    let spelled = operands
        .iter()
        .map(|operand| operand.spelled(program))
        .collect::<Vec<_>>()
        .join("$");
    let root_name = format!(
        "{}$specialized${spelled}${}",
        parts[0].0.name.as_str(),
        program.symbols.symbols().len() + 1
    );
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
    // Allocate the complete declaration graph before rebinding any body.
    // Forward sibling calls and recursive calls then use the same exact map.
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
        let mut machine_children = vec![(
            source_state.symbol,
            SymbolKind::State,
            source_state.name.clone(),
        )];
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
        // Runtime-value generic binders become leading ordinary parameters of
        // the shared specialized body so later parameter and return types can
        // reference them directly.
        let mut state_children = Vec::new();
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
    let mut lifetimes = parts[0].0.lifetime_parameters.clone();
    let (generalized_refs, operand_region_formals) =
        if let Some(application) = specialization_application {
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
                    _ => None,
                })
                .collect::<Vec<_>>();
            program
                .generalize_specialization_operands(
                    template_symbol,
                    supplier,
                    machine_symbol,
                    &mut lifetimes,
                    &region_operands,
                )
                .map_err(unserved)?
        } else {
            (Vec::new(), Vec::new())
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
                if selection.application.is_some()
                    || selection.evidence_projection.is_some()
                    || selection.requirement_binding.is_some() =>
            {
                program
                    .static_operand_type_reference(selection)
                    .map_err(Stop::Defect)?
            }
            StaticMachineBindingValue::Machine(selection) => {
                // Calls enter a state, but the same machine in a data type
                // names its declaration. Keep the caller's selected machine at
                // both positions without changing the call's binder provenance.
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
    let mut copied = Vec::with_capacity(parts.len());
    for ((source, source_state), staged) in parts.iter().zip(staged) {
        let first_expression = program.expression_table.expression_count() + 1;
        let mut machine = source.clone();
        machine.symbol = copied_symbol(&renamed, source.symbol)?;
        if source.symbol == template_symbol {
            machine.name = Identifier::generated(root_name.clone());
            machine.lifetime_parameters = lifetimes.clone();
        }
        machine.is_public = false;
        copy_progress(program, source, &mut machine, symbols)?;
        let remaining = program
            .machine_type_parameters(source)
            .iter()
            .filter(|parameter| !is_bound(parameter.symbol))
            .cloned()
            .map(|mut parameter| {
                parameter.symbol = copied_symbol(&renamed, parameter.symbol)?;
                Ok(parameter)
            })
            .collect::<Served<Vec<_>>>()?;
        machine.type_parameters = program.tables.data_type_parameters.insert_many(remaining);
        machine.conformance_bounds.clear();
        machine.contracts = HandleSpan::empty();
        machine.states = HandleSpan::empty();
        for contract in program.machine_contracts(source).to_vec() {
            let contract = program
                .copy_callable_contract(&contract, symbols, &substitutions, source.symbol)
                .map_err(unserved)?;
            program.push_machine_contract(&mut machine, contract);
        }
        let mut state = source_state.clone();
        state.symbol = copied_symbol(&renamed, source_state.symbol)?;
        state.parameters = HandleSpan::empty();
        state.contracts = HandleSpan::empty();
        state.statement_nodes = program.tables.copy_statement_nodes_with_type_expressions(
            &staging,
            staged,
            &mut embedded,
        );
        program
            .tables
            .remap_statement_symbols(state.statement_nodes, symbols);
        if source.symbol == template_symbol {
            for &(source_parameter, carrier_type) in &runtime_value_operands {
                let fresh = copied_symbol(&renamed, source_parameter)?;
                let name = Identifier::generated(program.symbols.name(source_parameter));
                program.push_state_parameter(
                    &mut state,
                    crate::source_state::signature::StateParameter {
                        symbol: fresh,
                        name,
                        type_reference: carrier_type,
                        is_const: false,
                        is_mutable: false,
                        relevance: language_core::BindingRelevance::Relevant,
                    },
                );
            }
        }
        for mut parameter in program.state_parameters(source_state).to_vec() {
            parameter.symbol = copied_symbol(&renamed, parameter.symbol)?;
            program.push_state_parameter(&mut state, parameter);
        }
        for contract in program.state_contracts(source_state).to_vec() {
            let contract = program
                .copy_callable_contract(&contract, symbols, &substitutions, source.symbol)
                .map_err(unserved)?;
            program.push_state_contract(&mut state, contract);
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
    // Forward the complete operand while the call still names its binder. Applying
    // a machine as a type keeps its declaration, while a call also needs the
    // selected entry and the source occurrence that authorized it.
    for (machine, _, body) in &copied {
        select_requirements(program, body, &selections);
        substitute_arguments(program, body, machine.symbol, operands, &substitutions)?;
    }
    let header_entries = copied
        .iter_mut()
        .zip(&parts)
        .map(|((machine, state, _), (source, _))| (source.symbol, machine, state));
    program
        .apply_copied_callable_headers(header_entries, symbols, &substitutions)
        .map_err(Stop::Defect)?;
    let mut bodies = Vec::with_capacity(copied.len());
    for ((mut machine, state, body), (source, _)) in copied.into_iter().zip(&parts) {
        let copied_machine = machine.symbol;
        program.push_machine_state(&mut machine, state);
        program.push_machine(machine);
        bodies.push((source.symbol, copied_machine, body));
    }
    if let Some(application) = specialization_application {
        // Each nested declaration is specialized by the actual enclosing
        // application's bindings, not by an invented call or runtime capture.
        let bound_count = parts[0].0.type_parameters.count();
        for (source, state) in &parts {
            // The application consumes the same declaring binders, but a child's
            // copied signature owns its carrier references. Retain that exact
            // prefix so receiving source correspondence can check it strictly.
            if source.type_parameters.count() < bound_count {
                return Err(Stop::Defect("a copied child lost its enclosing binders"));
            }
            let template_parameters =
                HandleSpan::from_parts_or_empty(source.type_parameters.start(), bound_count);
            program.machine_specializations.push(MachineSpecialization {
                template: source.symbol,
                instance: copied_symbol(&renamed, source.symbol)?,
                template_parameters,
                binding_application: application,
                states: program.captured_machine_states.insert_many([
                    crate::source_state::CapturedMachineState {
                        template: state.symbol,
                        instance: copied_symbol(&renamed, state.symbol)?,
                    },
                ]),
                conformance_arguments: operands
                    .iter()
                    .filter(|operand| {
                        matches!(operand.value, StaticMachineBindingValue::Conformance(_))
                    })
                    .filter_map(Operand::declaration)
                    .collect(),
                operand_region_formals: if source.symbol == template_symbol {
                    operand_region_formals.clone()
                } else {
                    Vec::new()
                },
                ..MachineSpecialization::default()
            });
        }
    }
    let body_entries = bodies
        .iter()
        .map(|(source, copied_machine, body)| (*source, *copied_machine, body));
    program
        .apply_copied_callable_bodies(body_entries, symbols, &substitutions)
        .map_err(Stop::Defect)?;
    substitute_record_receivers(program, &record_receivers)?;
    substitute_widths(program, type_start, operands)?;
    substitute_values(program, expression_start, operands)?;
    settle_const_expressions(program, type_start, operands)?;
    // Copied references are new receiving occurrences, even when their
    // canonical identity equals an existing application. Retain their own
    // substituted data views before a later reader asks about their fields or
    // type identity. Open child applications keep their unresolved binders.
    data_applications::prepare_from(program, type_start).map_err(Stop::Rejected)?;
    Ok(CopiedDeclarations {
        machine: machine_symbol,
        state: state_symbol,
        symbols: renamed,
        originals: parts,
    })
}

/// Retains the genuine enclosing application for every declaration copied
/// from it. Other structural callers use the same copier and retain their
/// own source associations, without manufacturing this specialization row.
pub(super) fn generate(
    program: &mut TypedTrees,
    template_symbol: SymbolHandle,
    application: StaticMachineApplicationHandle,
    operands: &[Operand],
) -> Served<Generated> {
    let bound = operands
        .iter()
        .filter_map(|operand| match operand.value {
            StaticMachineBindingValue::Type(reference) => {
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
        let machine = program
            .machine_by_symbol(argument.symbol)
            .or_else(|| {
                program
                    .unique_machine_by_entry_state_symbol(argument.symbol)
                    .map(|(machine, _)| machine)
            })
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
    let copied = copy_declarations_with_region_binders(
        program,
        template_symbol,
        operands,
        Some(application),
    )?;
    Ok(Generated {
        machine: copied.machine,
        state: copied.state,
    })
}

/// Allocate the owner's entire child roster before recording the fresh identities.
/// Formals and locals also need fresh authored references inside the copied body.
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
