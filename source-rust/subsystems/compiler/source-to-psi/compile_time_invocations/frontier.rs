//! Carry unresolved evaluation requests on their typed declarations until a
//! consumer demands those declarations. Retained inputs require the same
//! declaration-selection authority when they are reopened.

use declaration_scope::PackageDeclarationScope;
use diagnostics::{Diagnostic, DriverRefusalKind};
use std::sync::Arc;
use typed_trees::source_state::TypedTrees;
use typed_trees::source_state::deferred_refusals::DeferredRequest;

/// One evaluation request written inside a declaration, and the declaration
/// that holds it.
type SourceJob = (symbols::SymbolHandle, DeferredRequest);

fn unsupported(job: &str) -> Vec<Diagnostic> {
    vec![
        Diagnostic::error(format!("no product route yet: {job}"))
            .with_refusal_kind(DriverRefusalKind::DeferredEvaluationUnsupported),
    ]
}

/// Snapshot of typed table lengths at a point where every declaration already
/// carries its deferred evaluation requests and `require_no_recorded_work` has
/// passed. A later incremental extension or body completion can scan only the
/// declarations and sidecar rows added or completed since this snapshot.
#[derive(Clone, Copy, Debug)]
pub struct DeferredRequestFrontier {
    wire_schemas: usize,
    designated_static_type_arguments: usize,
    type_aliases: usize,
    data_definitions: usize,
    traits: usize,
    conformances: usize,
    propositions: usize,
    mathematical_definitions: usize,
    measures: usize,
    const_declarations: usize,
    operators: usize,
    machine_token_bindings: usize,
    domain_definitions: usize,
    applied_domain_applications: usize,
    applied_data_cleanup_selections: usize,
    machines: usize,
    applied_callable_signatures_revision: u64,
    product_operand_applications: usize,
    data_implementation_applications: usize,
    trait_implementation_applications: usize,
    captured_machine_applications: usize,
    machine_specializations: usize,
    ranking_expression_custody: usize,
    proof_output_calls: usize,
    authored_service_reach_rows: usize,
}

impl DeferredRequestFrontier {
    pub fn capture(typed: &TypedTrees) -> Self {
        Self {
            wire_schemas: typed.wire_schemas().len(),
            designated_static_type_arguments: typed.tables.designated_static_type_arguments.len(),
            type_aliases: typed.type_aliases().len(),
            data_definitions: typed.data_definitions().len(),
            traits: typed.traits().len(),
            conformances: typed.conformances().len(),
            propositions: typed.propositions().len(),
            mathematical_definitions: typed.mathematical_definitions().len(),
            measures: typed.measures().len(),
            const_declarations: typed.const_declarations().len(),
            operators: typed.operators().len(),
            machine_token_bindings: typed.machine_token_bindings().len(),
            domain_definitions: typed.domain_definitions().len(),
            applied_domain_applications: typed.applied_domain_applications.iter().len(),
            applied_data_cleanup_selections: typed.applied_data_cleanup_selections.len(),
            machines: typed.machines().len(),
            applied_callable_signatures_revision: typed.applied_callable_signatures_revision(),
            product_operand_applications: typed.product_operand_applications.len(),
            data_implementation_applications: typed.data_implementation_applications.len(),
            trait_implementation_applications: typed.trait_implementation_applications.len(),
            captured_machine_applications: typed.captured_machine_applications.len(),
            machine_specializations: typed.machine_specializations.len(),
            ranking_expression_custody: typed.ranking_expression_custody.len(),
            proof_output_calls: typed.proof_output_calls.len(),
            authored_service_reach_rows: typed.authored_service_reach_rows.len(),
        }
    }
}

/// Records every evaluation request written inside a declaration on that
/// declaration (`typed_trees::source_state::deferred_refusals`). This stage sees the
/// program with every bundled library, so a type with a layout policy in a
/// library declaration is not an error of a program that never reaches it.
/// Work recorded beside the program (recipes, plans, schemas) still refuses.
fn defer_source_jobs(typed: &mut TypedTrees) -> Result<(), Vec<Diagnostic>> {
    let jobs = source_jobs(typed)?;
    record_jobs(typed, jobs);
    Ok(())
}

/// Incremental counterpart to `defer_source_jobs`: when `frontier` records a
/// prior state where every declaration already carried its deferred requests,
/// only declarations appended or completed since `frontier` can introduce new
/// declaration-owned requests. Falls back to a full scan whenever a sidecar or
/// generic data instantiation could attach new references to an older
/// declaration.
fn defer_source_jobs_since(
    typed: &mut TypedTrees,
    frontier: DeferredRequestFrontier,
    completed_machines: &[symbols::SymbolHandle],
) -> Result<(), Vec<Diagnostic>> {
    require_no_recorded_work_since(typed, frontier)?;
    let jobs = declared_jobs_since(typed, frontier, completed_machines)?;
    record_jobs(typed, jobs);
    Ok(())
}

/// Brings the rows of evaluated requests up to date after values settled.
/// Each declaration keeps its other independently issued obligations.
///
/// A layout policy occurrence is recomputed: its row stays while no plan is
/// installed for it. A type expression or array extent row is recorded only
/// from the program's declared requests (`declared_jobs`), so it is current
/// exactly when that inventory still lists it, and is dropped otherwise. A
/// declaration that held such a request is refused wherever it is demanded
/// while it carries the row, so the row goes before the next value reads it.
pub(super) fn refresh_evaluated_requests(typed: &mut TypedTrees) -> Result<(), Vec<Diagnostic>> {
    let jobs = declared_jobs(typed)?;
    let written = |request| {
        matches!(
            request,
            DeferredRequest::TypeExpressionEvaluation | DeferredRequest::ArrayExtentEvaluation
        )
    };
    let key = |declaration: symbols::SymbolHandle, request| {
        (
            (declaration.arena_index(), declaration.generation()),
            request,
        )
    };
    let mut current = jobs
        .iter()
        .filter(|(_, request)| written(*request))
        .map(|&(declaration, request)| key(typed.refusal_declaration(declaration), request))
        .collect::<Vec<_>>();
    if current.len() > 1 {
        current.sort_unstable();
        current.dedup();
    }
    typed.deferred_refusals.retain(|row| {
        row.request != DeferredRequest::LayoutPolicyStorage
            && (!written(row.request)
                || current
                    .binary_search(&key(row.declaration, row.request))
                    .is_ok())
    });
    record_jobs(
        typed,
        jobs.into_iter()
            .filter(|(_, request)| *request == DeferredRequest::LayoutPolicyStorage),
    );
    Ok(())
}

fn record_jobs(typed: &mut TypedTrees, jobs: impl IntoIterator<Item = SourceJob>) {
    for (declaration, request) in jobs {
        let source_span = typed
            .symbols
            .symbol_source_span(declaration)
            .unwrap_or_default();
        typed.record_deferred_refusal(declaration, request, source_span);
    }
}

/// The evaluation requests of the program's declarations, after refusing
/// every request the program holds outside them.
fn source_jobs(typed: &TypedTrees) -> Result<Vec<SourceJob>, Vec<Diagnostic>> {
    require_no_recorded_work(typed)?;
    declared_jobs(typed)
}

/// Refuses work recorded beside the program rather than inside one of its
/// declarations: nothing could raise it later.
fn require_no_recorded_work(typed: &TypedTrees) -> Result<(), Vec<Diagnostic>> {
    require_no_recorded_work_from(typed, 0, 0)
}

fn require_no_recorded_work_since(
    typed: &TypedTrees,
    frontier: DeferredRequestFrontier,
) -> Result<(), Vec<Diagnostic>> {
    let wire_start = if typed.wire_schemas().len() >= frontier.wire_schemas {
        frontier.wire_schemas
    } else {
        0
    };
    let designated_start = if typed.tables.designated_static_type_arguments.len()
        >= frontier.designated_static_type_arguments
    {
        frontier.designated_static_type_arguments
    } else {
        0
    };
    require_no_recorded_work_from(typed, wire_start, designated_start)
}

fn require_no_recorded_work_from(
    typed: &TypedTrees,
    wire_start: usize,
    designated_start: usize,
) -> Result<(), Vec<Diagnostic>> {
    require_no_unevaluated_constant_use(typed)?;
    if !typed.constant_recipes.is_empty()
        || !typed.constant_expression_contexts.is_empty()
        || !typed.constant_recipe_closure.values.is_empty()
        || !typed.constant_recipe_closure.receipts.is_empty()
    {
        return Err(unsupported("source constant evaluation"));
    }
    if !typed.pending_const_range_endpoints.is_empty() {
        return Err(unsupported("source constant range-endpoint evaluation"));
    }
    // A numbered record contributes a derived schema for later selection.
    // Evaluation is owed once an encoding or its executable plan is present.
    if typed
        .wire_schemas()
        .iter()
        .skip(wire_start)
        .any(|schema| schema.encoding.is_some())
    {
        return Err(unsupported("source wire-schema evaluation"));
    }
    if !typed.access_policy_invocations.is_empty()
        || !typed.access_view_plans.is_empty()
        || !typed.access_lifecycle_plans.is_empty()
    {
        return Err(unsupported("source access-policy evaluation"));
    }
    if !typed.plan_laid_layouts.is_empty() || !typed.plan_laid_target_layouts.is_empty() {
        return Err(unsupported("source layout-policy evaluation"));
    }
    for argument in typed
        .designated_static_type_arguments()
        .skip(designated_start)
    {
        if !typed
            .type_reference_table
            .contains_type_reference(argument.reference)
            || !typed.symbols.symbols().nodes().is_valid(argument.owner)
        {
            return Err(unsupported(
                "source designated type argument has no exact declaration/type custody",
            ));
        }
    }
    Ok(())
}

fn is_callable_description_call(
    typed: &TypedTrees,
    callable_targets: &[symbols::SymbolHandle],
    expression: typed_trees::expression::ExpressionHandle,
) -> bool {
    if callable_targets.is_empty() {
        return false;
    }
    let typed_trees::expression::ExpressionNode::Call(call) =
        typed.expression_table.expression(expression)
    else {
        return false;
    };
    callable_targets.contains(&call.target_symbol)
}

fn is_callable_description_const_expression(
    typed: &TypedTrees,
    callable_targets: &[symbols::SymbolHandle],
    expression: typed_trees::expression::ExpressionHandle,
) -> bool {
    if is_callable_description_call(typed, callable_targets, expression) {
        return true;
    }
    let typed_trees::expression::ExpressionNode::ArrayLiteral(elements) =
        typed.expression_table.expression(expression)
    else {
        return false;
    };
    typed
        .expression_table
        .expression_handles(*elements)
        .iter()
        .all(|element| is_callable_description_call(typed, callable_targets, *element))
}

/// An open extent such as `[u8; Count + Bias]` or `[u8; bits::<T>()]` reads
/// const or type binders and constants. Whichever application closes a binder
/// supplies its value, wherever the binder is declared: a copied trait member
/// reads its implementation's `Count`, not one of its own. Stage 05 forms the
/// length symbolically in the generic check and evaluates it at each closed
/// use. Any other free input still needs evaluation.
fn is_symbolic_open_array_extent(
    typed: &TypedTrees,
    reference: typed_trees::source_state::types::TypeReferenceHandle,
) -> bool {
    use typed_trees::source_state::data::TypeParameterKind;
    use typed_trees::source_state::domain::{index_argument_is_closed, index_argument_is_in_scope};
    use typed_trees::source_state::types::{FixedArrayLength, TypeReferenceNode};

    let TypeReferenceNode::FixedArray {
        length: FixedArrayLength::Expression(argument),
        ..
    } = typed.type_reference_table.type_reference(reference)
    else {
        return false;
    };
    if index_argument_is_closed(typed, *argument) {
        return false;
    }
    let binders: Vec<_> = match typed.type_reference_table.type_reference(*argument) {
        TypeReferenceNode::ConstExpression(expression) => {
            typed_trees::source_state::references::collect_expression_references(typed, *expression)
                .symbols
                .into_iter()
                .filter(|symbol| {
                    typed
                        .data_type_parameter_by_symbol(*symbol)
                        .is_some_and(|parameter| {
                            matches!(
                                parameter.kind,
                                TypeParameterKind::Const { .. } | TypeParameterKind::Type
                            )
                        })
                })
                .collect()
        }
        _ => Vec::new(),
    };
    index_argument_is_in_scope(typed, *argument, &[], &[], &binders)
}

/// Evaluation requests introduced by declarations appended or completed since
/// `frontier`. Returns `declared_jobs(typed)` whenever an older declaration
/// could have gained a new reference edge (e.g. a new generic data instance or
/// sidecar attachment).
fn declared_jobs_since(
    typed: &TypedTrees,
    frontier: DeferredRequestFrontier,
    completed_machines: &[symbols::SymbolHandle],
) -> Result<Vec<SourceJob>, Vec<Diagnostic>> {
    use typed_trees::source_state::domain::index_argument_is_closed;
    use typed_trees::source_state::types::{FixedArrayLength, TypeReferenceNode};

    if typed.wire_schemas().len() < frontier.wire_schemas
        || typed.type_aliases().len() < frontier.type_aliases
        || typed.data_definitions().len() < frontier.data_definitions
        || typed.traits().len() < frontier.traits
        || typed.conformances().len() < frontier.conformances
        || typed.propositions().len() < frontier.propositions
        || typed.mathematical_definitions().len() < frontier.mathematical_definitions
        || typed.measures().len() < frontier.measures
        || typed.const_declarations().len() < frontier.const_declarations
        || typed.operators().len() < frontier.operators
        || typed.machine_token_bindings().len() < frontier.machine_token_bindings
        || typed.domain_definitions().len() < frontier.domain_definitions
        || typed.applied_domain_applications.iter().len() < frontier.applied_domain_applications
        || typed.applied_data_cleanup_selections.len() < frontier.applied_data_cleanup_selections
        || typed.machines().len() < frontier.machines
        || typed.proof_output_calls.len() < frontier.proof_output_calls
        || typed.applied_callable_signatures_revision()
            != frontier.applied_callable_signatures_revision
        || typed.product_operand_applications.len() != frontier.product_operand_applications
        || typed.data_implementation_applications.len() != frontier.data_implementation_applications
        || typed.trait_implementation_applications.len()
            != frontier.trait_implementation_applications
        || typed.captured_machine_applications.len() != frontier.captured_machine_applications
        || typed.machine_specializations.len() != frontier.machine_specializations
        || typed.ranking_expression_custody.len() != frontier.ranking_expression_custody
        || typed.authored_service_reach_rows.len() < frontier.authored_service_reach_rows
    {
        return declared_jobs(typed);
    }

    // A newly instantiated generic data view lets `visit_applied_data_members`
    // walk its fields under any pre-existing declaration holding that type.
    if typed
        .data_definitions()
        .iter()
        .skip(frontier.data_definitions)
        .any(|data| data.generic_instance.is_some())
    {
        return declared_jobs(typed);
    }

    let mut changed = Vec::with_capacity(completed_machines.len() + 8);
    changed.extend_from_slice(completed_machines);
    changed.extend(
        typed
            .type_aliases()
            .iter()
            .skip(frontier.type_aliases)
            .map(|alias| alias.symbol),
    );
    changed.extend(
        typed
            .data_definitions()
            .iter()
            .skip(frontier.data_definitions)
            .map(|data| data.symbol),
    );
    changed.extend(
        typed
            .traits()
            .iter()
            .skip(frontier.traits)
            .map(|definition| definition.symbol),
    );
    changed.extend(
        typed
            .conformances()
            .iter()
            .skip(frontier.conformances)
            .map(|conformance| conformance.symbol),
    );
    changed.extend(
        typed
            .propositions()
            .iter()
            .skip(frontier.propositions)
            .map(|proposition| proposition.symbol),
    );
    changed.extend(
        typed
            .mathematical_definitions()
            .iter()
            .skip(frontier.mathematical_definitions)
            .map(|definition| definition.symbol),
    );
    changed.extend(
        typed
            .measures()
            .iter()
            .skip(frontier.measures)
            .map(|measure| measure.symbol),
    );
    changed.extend(
        typed
            .const_declarations()
            .iter()
            .skip(frontier.const_declarations)
            .map(|declaration| declaration.symbol),
    );
    changed.extend(
        typed
            .operators()
            .iter()
            .skip(frontier.operators)
            .map(|operator| operator.symbol),
    );
    changed.extend(
        typed
            .machine_token_bindings()
            .iter()
            .skip(frontier.machine_token_bindings)
            .map(|operator| operator.symbol),
    );
    for domain in typed
        .domain_definitions()
        .iter()
        .skip(frontier.domain_definitions)
    {
        changed.push(domain.symbol);
        changed.extend(
            typed
                .domain_operators(domain)
                .iter()
                .map(|operator| operator.symbol),
        );
    }
    let mut domain_app_pos = frontier.applied_domain_applications;
    while let Some(application) = typed.applied_domain_applications.get(domain_app_pos) {
        domain_app_pos += 1;
        changed.push(application.declaration);
    }
    changed.extend(
        typed.applied_data_cleanup_selections[frontier.applied_data_cleanup_selections..]
            .iter()
            .map(|application| application.declaration),
    );
    changed.extend(
        typed
            .wire_schemas()
            .iter()
            .skip(frontier.wire_schemas)
            .map(|schema| schema.symbol),
    );
    changed.extend(
        typed
            .machines()
            .iter()
            .skip(frontier.machines)
            .map(|machine| machine.symbol),
    );
    changed.extend(
        typed.proof_output_calls[frontier.proof_output_calls..]
            .iter()
            .map(|row| row.machine_symbol),
    );
    if typed.authored_service_reach_rows.len() > frontier.authored_service_reach_rows {
        for row in typed.authored_service_reach_rows.iter() {
            let has_applied_service = row.targets.iter().any(|target| {
                matches!(
                    target.service,
                    typed_trees::source_state::signature::ReachSubject::Service(id)
                        if typed
                            .service_reaches
                            .definition(id)
                            .is_some_and(|definition| definition.application.is_some())
                )
            });
            if has_applied_service {
                changed.push(row.owner);
            }
        }
    }

    if changed.iter().any(|symbol| !symbol.is_valid()) {
        return declared_jobs(typed);
    }
    if changed.is_empty() {
        return Ok(Vec::new());
    }

    let selection =
        typed_trees::source_state::references::DeclarationSelection::from_symbols(changed);
    let owners =
        typed_trees::source_state::references::collect_selected_source_evaluation_operand_owners(
            typed, selection,
        );
    let mut jobs = Vec::new();
    for (expression, owner) in owners.expression_occurrences() {
        if typed
            .expression_table
            .materialization_source(expression)
            .is_valid()
        {
            if !owner.is_valid() {
                if !owners
                    .expression_owners(expression)
                    .any(|candidate| candidate.is_valid())
                {
                    return Err(unsupported(&format!(
                        "outside every declaration, one {}",
                        DeferredRequest::MaterializedExpression.construct()
                    )));
                }
                continue;
            }
            jobs.push((owner, DeferredRequest::MaterializedExpression));
        }
    }
    let mut callable_targets: Option<Vec<symbols::SymbolHandle>> = None;
    for (reference, owner) in owners.type_occurrences() {
        let node = typed.type_reference_table.type_reference(reference);
        let request = if matches!(
            node,
            TypeReferenceNode::Named { .. }
                | TypeReferenceNode::Generic { .. }
                | TypeReferenceNode::Constrained { .. }
        ) && typed.layout_storage_arguments(reference).is_some()
        {
            if typed.plan_laid_layout_for_type(reference).is_none() {
                Some(DeferredRequest::LayoutPolicyStorage)
            } else {
                None
            }
        } else {
            match node {
                TypeReferenceNode::ConstExpression(expression)
                    if !matches!(
                        typed.expression_table.expression(*expression),
                        typed_trees::expression::ExpressionNode::Integer(_)
                            | typed_trees::expression::ExpressionNode::Boolean(_)
                    ) && !typed
                        .expression_table
                        .materialization_source(*expression)
                        .is_valid()
                        && !is_callable_description_const_expression(
                            typed,
                            callable_targets.get_or_insert_with(|| {
                                #[cfg(feature = "legacy-typed-trees")]
                                {
                                    super::reflect_callable_targets(typed)
                                }
                                #[cfg(not(feature = "legacy-typed-trees"))]
                                {
                                    Vec::new()
                                }
                            }),
                            *expression,
                        )
                        && !typed
                            .constant_recipe_for_const_application(reference)
                            .is_valid()
                        && index_argument_is_closed(typed, reference) =>
                {
                    Some(DeferredRequest::TypeExpressionEvaluation)
                }
                TypeReferenceNode::FixedArray {
                    length: FixedArrayLength::Expression(_) | FixedArrayLength::ConstCall { .. },
                    ..
                } if typed.declared_array_extent(reference).is_none() => {
                    Some(DeferredRequest::ArrayExtentEvaluation)
                }
                _ => None,
            }
        };
        let Some(request) = request else {
            continue;
        };
        if !owner.is_valid() {
            if !owners
                .type_owners(reference)
                .any(|candidate| candidate.is_valid())
            {
                return Err(unsupported(&format!(
                    "outside every declaration, one {}",
                    request.construct()
                )));
            }
            continue;
        }
        if request == DeferredRequest::ArrayExtentEvaluation
            && is_symbolic_open_array_extent(typed, reference)
        {
            continue;
        }
        jobs.push((owner, request));
    }
    Ok(jobs)
}

/// The evaluation requests written inside declarations, each with the
/// declaration that holds it. One that no declaration owns refuses.
fn declared_jobs(typed: &TypedTrees) -> Result<Vec<SourceJob>, Vec<Diagnostic>> {
    use typed_trees::source_state::domain::index_argument_is_closed;
    use typed_trees::source_state::types::{FixedArrayLength, TypeReferenceNode};

    // Pre-scan the flat tables for candidate evaluation requests before
    // running the parallel lexical-owner walk. This avoids a separate
    // single-threaded reference walk and skips walking altogether when no
    // candidate exists.
    let mut expressions = Vec::new();
    for (expression, _) in typed.expression_table.iter_expressions() {
        if typed
            .expression_table
            .materialization_source(expression)
            .is_valid()
        {
            expressions.push((expression, DeferredRequest::MaterializedExpression));
        }
    }
    #[cfg(feature = "legacy-typed-trees")]
    let layout_candidates = super::LayoutStorageCandidates::of(typed);
    let callable_targets = {
        #[cfg(feature = "legacy-typed-trees")]
        {
            super::reflect_callable_targets(typed)
        }
        #[cfg(not(feature = "legacy-typed-trees"))]
        {
            Vec::new()
        }
    };
    let mut types = Vec::new();
    for (reference, node) in typed.type_reference_table.type_reference_rows() {
        #[cfg(feature = "legacy-typed-trees")]
        let may_match_layout = layout_candidates.may_match(typed, reference, node);
        #[cfg(not(feature = "legacy-typed-trees"))]
        let may_match_layout = false;
        if may_match_layout && typed.layout_storage_arguments(reference).is_some() {
            if typed.plan_laid_layout_for_type(reference).is_none() {
                types.push((reference, DeferredRequest::LayoutPolicyStorage));
            }
            continue;
        }
        match node {
            TypeReferenceNode::ConstExpression(expression)
                if !matches!(
                    typed.expression_table.expression(*expression),
                    typed_trees::expression::ExpressionNode::Integer(_)
                        | typed_trees::expression::ExpressionNode::Boolean(_)
                ) && !typed
                    .expression_table
                    .materialization_source(*expression)
                    .is_valid()
                    && !is_callable_description_const_expression(
                        typed,
                        &callable_targets,
                        *expression,
                    )
                    && !typed
                        .constant_recipe_for_const_application(reference)
                        .is_valid()
                    && index_argument_is_closed(typed, reference) =>
            {
                types.push((reference, DeferredRequest::TypeExpressionEvaluation));
            }
            TypeReferenceNode::FixedArray {
                length: FixedArrayLength::Expression(_) | FixedArrayLength::ConstCall { .. },
                ..
            } if typed.declared_array_extent(reference).is_none() => {
                types.push((reference, DeferredRequest::ArrayExtentEvaluation));
            }
            TypeReferenceNode::ConstExpression(_)
            | TypeReferenceNode::Reference { .. }
            | TypeReferenceNode::Constrained { .. }
            | TypeReferenceNode::FixedArray { .. }
            | TypeReferenceNode::Slice { .. }
            | TypeReferenceNode::Generic { .. }
            | TypeReferenceNode::Named { .. }
            | TypeReferenceNode::Callable { .. }
            | TypeReferenceNode::Unit => {}
        }
    }
    let mut jobs = Vec::new();
    if expressions.is_empty() && types.is_empty() {
        return Ok(jobs);
    }
    // A request is its declaration's to carry. One that no declaration owns
    // has no reader that could raise it, so it still refuses the program.
    let owners =
        typed_trees::source_state::references::collect_source_evaluation_operand_owners(typed);
    for (expression, request) in expressions {
        let mut raw_owners = owners.expression_owners(expression).peekable();
        if raw_owners.peek().is_none() {
            continue;
        }
        let before = jobs.len();
        jobs.extend(
            raw_owners
                .filter(|owner| owner.is_valid())
                .map(|owner| (owner, request)),
        );
        if jobs.len() == before {
            return Err(unsupported(&format!(
                "outside every declaration, one {}",
                request.construct()
            )));
        }
    }
    for (reference, request) in types {
        let mut raw_owners = owners.type_owners(reference).peekable();
        if raw_owners.peek().is_none() {
            continue;
        }
        let mut declarations = raw_owners.filter(|owner| owner.is_valid()).peekable();
        if declarations.peek().is_none() {
            return Err(unsupported(&format!(
                "outside every declaration, one {}",
                request.construct()
            )));
        }
        if request == DeferredRequest::ArrayExtentEvaluation
            && is_symbolic_open_array_extent(typed, reference)
        {
            continue;
        }
        jobs.extend(declarations.map(|owner| (owner, request)));
    }
    Ok(jobs)
}

/// Refuse the first use of a constant whose value no stage has recorded.
///
/// Declaring a constant asks for nothing: the program can carry it unread.
/// What needs a value is a reference to the constant from some other
/// declaration, such as a machine body or a type. Resolution records the
/// value of each initializer it owns the folding of; a referenced constant
/// without a recorded value is work for an evaluator that does not exist
/// yet, so the reference is refused by the constant's name. The initializer
/// is never read here as a substitute for the missing value.
fn require_no_unevaluated_constant_use(typed: &TypedTrees) -> Result<(), Vec<Diagnostic>> {
    let unevaluated = typed
        .const_declarations()
        .iter()
        .filter(|declaration| {
            declaration.evaluated_value.is_none()
                && !typed.tables.machines.is_valid(declaration.evaluation_entry)
        })
        .map(|declaration| declaration.symbol)
        .collect::<Vec<_>>();
    if unevaluated.is_empty() {
        return Ok(());
    }
    // Constants and the derived machines that would compute them are
    // declarations, not uses.
    let mut uses =
        typed_trees::source_state::references::ConstantUses::new(unevaluated, |declaration| {
            typed.const_declaration_by_symbol(declaration).is_none()
                && typed
                    .const_declaration_for_evaluation_entry(declaration)
                    .is_none()
        });
    typed_trees::source_state::references::visit_program(typed, &mut uses);
    for argument in typed.designated_static_type_arguments() {
        typed_trees::source_state::references::visit_type_reference(
            typed,
            &mut uses,
            argument.reference,
        );
    }
    let Some(typed_trees::source_state::references::ConstantUse {
        constant,
        expression,
    }) = uses.into_uses().into_iter().next()
    else {
        return Ok(());
    };
    let name = if typed.symbols.symbols().nodes().is_valid(constant) {
        typed.symbols.name(constant)
    } else {
        "<unnamed>"
    };
    let mut refusal = Diagnostic::error(format!(
        "no product route yet: source constant evaluation: `{name}` is used but no stage has \
         evaluated it"
    ))
    .with_refusal_kind(DriverRefusalKind::DeferredEvaluationUnsupported);
    if expression.is_valid() {
        refusal = refusal.with_source_span(typed.expression_table.source_span(expression));
    }
    Err(vec![refusal])
}

/// Declaration visibility accompanying a retained or activated typed source program.
#[derive(Clone)]
pub struct PreCheckEvaluation {
    declaration_scope: Option<Arc<PackageDeclarationScope>>,
    // A stored permission is evidence of the earlier run. Compare it with the package
    // owner's current grants before using the continuation in this run.
    needs_scope_check: bool,
}
impl PreCheckEvaluation {
    pub fn new(declaration_scope: Option<Arc<PackageDeclarationScope>>) -> Self {
        Self {
            declaration_scope,
            needs_scope_check: false,
        }
    }

    /// Move this continuation's requests to the `current` declaration scope.
    ///
    /// `retained` holds exactly the files whose declarations this
    /// continuation typed. Each package among them must keep every grant it
    /// had. Files the successor adds are typed afresh under `current` by
    /// their own continuation, so this one does not answer for them.
    pub fn rejoin_source_authority(
        &mut self,
        retained: &crate::source_inputs::SourceMap,
        current: Option<Arc<PackageDeclarationScope>>,
    ) -> Result<(), String> {
        self.needs_scope_check = true;
        PackageDeclarationScope::require_current(
            self.declaration_scope.as_deref(),
            current.as_deref(),
            retained
                .selected_files()
                .filter(|file| !file.origin.is_toolchain())
                .filter_map(|file| file.package_identity),
        )?;
        self.declaration_scope = current;
        self.needs_scope_check = false;
        Ok(())
    }

    pub fn same_pending_work(&self, other: &Self) -> bool {
        !self.needs_scope_check
            && !other.needs_scope_check
            && self.declaration_scope == other.declaration_scope
    }

    pub(crate) fn parts(&self) -> (Option<&Arc<PackageDeclarationScope>>, bool) {
        (self.declaration_scope.as_ref(), self.needs_scope_check)
    }

    pub(crate) fn from_parts(
        declaration_scope: Option<Arc<PackageDeclarationScope>>,
        needs_scope_check: bool,
    ) -> Self {
        Self {
            declaration_scope,
            needs_scope_check,
        }
    }

    /// Records the evaluation requests written inside the declarations of a
    /// freshly typed program on those declarations. The owner of the typing
    /// calls this once it has the program, before any narrowing or
    /// comparison of it: those only read, and accept a request only where
    /// its declaration already carries the refusal.
    pub fn defer_declared_requests(typed: &mut TypedTrees) -> Result<(), Vec<Diagnostic>> {
        defer_source_jobs(typed)
    }

    /// Incremental counterpart to `defer_declared_requests` for a typed
    /// program whose declarations up to `frontier` already carry their
    /// deferred requests and passed `require_no_recorded_work`.
    pub fn defer_declared_requests_since(
        typed: &mut TypedTrees,
        frontier: DeferredRequestFrontier,
        completed_machines: &[symbols::SymbolHandle],
    ) -> Result<(), Vec<Diagnostic>> {
        defer_source_jobs_since(typed, frontier, completed_machines)
    }
    /// A request written inside a declaration is accepted here only when that
    /// declaration already carries its refusal (`defer_source_jobs` records
    /// it): the declaration is then refused wherever it is demanded, and this
    /// program, which may never reach it, goes on.
    pub fn require_recorded_requests(typed: &TypedTrees) -> Result<(), Vec<Diagnostic>> {
        for (declaration, request) in source_jobs(typed)? {
            if !typed
                .deferred_refusals_of(typed.refusal_declaration(declaration))
                .any(|row| row.request == request)
            {
                return Err(unsupported(&format!(
                    "declaration `{}` {}",
                    typed.symbols.name(declaration),
                    request.construct()
                )));
            }
        }
        Ok(())
    }

    /// Refuses until every continuation of one typed program has rejoined
    /// the current declaration authority. The program's requests are already
    /// recorded on its declarations (`defer_declared_requests`).
    pub fn require_rejoined_authorities(continuations: &[Self]) -> Result<(), Vec<Diagnostic>> {
        if continuations
            .iter()
            .any(|pending| pending.needs_scope_check)
        {
            return Err(vec![
                Diagnostic::error("source normalization authority has not been rejoined")
                    .with_refusal_kind(DriverRefusalKind::SourceAuthorityNotRejoined),
            ]);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_inputs::SourceMap;
    use semantic_vocabulary::PackageKeyIdentity;
    use source_admission::{SourceOrigin, SourceResolutionStratum};
    use source_provenance::DependencyScope;

    /// A continuation whose package lost a grant refuses its program until it
    /// rejoins an authority that keeps every grant it had.
    #[test]
    fn retained_requests_require_the_current_source_authority() {
        let [root, helper] = [1, 2].map(|id| PackageKeyIdentity::from_digest([id; 32]).unwrap());
        let scope = |edges: &[(PackageKeyIdentity, PackageKeyIdentity)]| {
            Some(Arc::new(PackageDeclarationScope::from_direct_dependencies(
                &[root, helper],
                edges.iter().copied(),
            )))
        };
        let mut retained = SourceMap::default();
        retained.add_checked_instance(
            "root/entry.omg".into(),
            "",
            "root".into(),
            Some(root),
            SourceOrigin::User,
            SourceResolutionStratum::Base,
            DependencyScope::Product,
        );
        let current = PreCheckEvaluation::new(scope(&[(root, helper)]));
        let mut lost = current.clone();
        assert!(lost.rejoin_source_authority(&retained, scope(&[])).is_err());

        let error =
            PreCheckEvaluation::require_rejoined_authorities(&[current.clone(), lost.clone()])
                .unwrap_err();
        assert_eq!(
            error[0].refusal_kind,
            Some(diagnostics::RefusalKind::Driver(
                DriverRefusalKind::SourceAuthorityNotRejoined
            ))
        );

        lost.rejoin_source_authority(&retained, scope(&[(root, helper)]))
            .unwrap();
        PreCheckEvaluation::require_rejoined_authorities(&[current, lost]).unwrap();
    }
}
