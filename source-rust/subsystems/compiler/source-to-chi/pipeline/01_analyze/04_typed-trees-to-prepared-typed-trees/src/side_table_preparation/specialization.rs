use super::*;
use prepared_source::side_table::StaticSyntaxArgument;
use syntax_trees::expression::{MatchFieldAction, MatchPattern};
use syntax_trees::item::MachineBody;
use syntax_trees::statement::StatementHandle;

// =============================================================================
// Pass 3: Specialization closure & per-specialization dense slice population
// =============================================================================

pub(super) fn collect_machine_expressions<'a>(
    syntax: &'a SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    machine: &Machine,
    default_body: Option<MachineBody>,
    guard_value: Option<&(impl Fn(ExpressionHandle) -> Option<bool> + ?Sized)>,
    out: &mut Vec<(ExpressionHandle, u32, &'a ExpressionNode)>,
    minimum_slot: &mut u32,
    maximum_slot: &mut u32,
) {
    if let Some(body) = default_body {
        for &statement in syntax.items.statements(body.statements) {
            collect_statement_expressions(
                syntax,
                dense_index,
                statement,
                guard_value,
                out,
                minimum_slot,
                maximum_slot,
            );
        }
    }
    for &state_handle in syntax.items.state_handles(machine.states) {
        let state = syntax.items.state(state_handle);
        for &statement_handle in syntax.items.statements(state.statements) {
            collect_statement_expressions(
                syntax,
                dense_index,
                statement_handle,
                guard_value,
                out,
                minimum_slot,
                maximum_slot,
            );
        }
    }
}

fn collect_statement_expressions<'a>(
    syntax: &'a SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    statement_handle: StatementHandle,
    guard_value: Option<&(impl Fn(ExpressionHandle) -> Option<bool> + ?Sized)>,
    out: &mut Vec<(ExpressionHandle, u32, &'a ExpressionNode)>,
    minimum_slot: &mut u32,
    maximum_slot: &mut u32,
) {
    if !statement_handle.is_valid() {
        return;
    }
    match syntax.statements.statement(statement_handle) {
        StatementNode::Expression(expression) => {
            collect_expression_tree(
                syntax,
                dense_index,
                *expression,
                out,
                minimum_slot,
                maximum_slot,
            );
        }
        StatementNode::Assignment(assignment) => {
            collect_expression_tree(
                syntax,
                dense_index,
                assignment.target,
                out,
                minimum_slot,
                maximum_slot,
            );
            collect_expression_tree(
                syntax,
                dense_index,
                assignment.value,
                out,
                minimum_slot,
                maximum_slot,
            );
        }
        StatementNode::Call(call) => {
            collect_expression_tree(
                syntax,
                dense_index,
                call.expression,
                out,
                minimum_slot,
                maximum_slot,
            );
        }
        StatementNode::LocalData(local_handle) => {
            let local = syntax.statements.local_data(*local_handle);
            collect_expression_tree(
                syntax,
                dense_index,
                local.initial_value,
                out,
                minimum_slot,
                maximum_slot,
            );
        }
        StatementNode::AssemblyFact(fact) => {
            collect_expression_tree(
                syntax,
                dense_index,
                fact.expression,
                out,
                minimum_slot,
                maximum_slot,
            );
        }
        StatementNode::ProofOutputBindingStatement(binding) => {
            collect_expression_tree(
                syntax,
                dense_index,
                binding.call,
                out,
                minimum_slot,
                maximum_slot,
            );
        }
        StatementNode::RootBinding(binding_handle) => {
            let binding = syntax.statements.root_binding(*binding_handle);
            collect_expression_tree(
                syntax,
                dense_index,
                binding.receiver,
                out,
                minimum_slot,
                maximum_slot,
            );
            collect_expression_tree(
                syntax,
                dense_index,
                binding.implementation_operand,
                out,
                minimum_slot,
                maximum_slot,
            );
        }
        StatementNode::Transition(transition_handle) => {
            let transition = syntax.statements.transition(*transition_handle);
            for pattern in syntax.statements.transition_patterns(transition.patterns) {
                collect_expression_tree(
                    syntax,
                    dense_index,
                    pattern.subject,
                    out,
                    minimum_slot,
                    maximum_slot,
                );
                collect_expression_tree(
                    syntax,
                    dense_index,
                    pattern.pattern.head,
                    out,
                    minimum_slot,
                    maximum_slot,
                );
                for field in syntax.expressions.match_fields(pattern.pattern.fields) {
                    if let MatchFieldAction::Equal(value) = field.action {
                        collect_expression_tree(
                            syntax,
                            dense_index,
                            value,
                            out,
                            minimum_slot,
                            maximum_slot,
                        );
                    }
                }
                collect_expression_tree(
                    syntax,
                    dense_index,
                    pattern.pattern.guard,
                    out,
                    minimum_slot,
                    maximum_slot,
                );
            }
            if let TransitionGuardNode::When(guard) = transition.guard {
                collect_expression_tree(
                    syntax,
                    dense_index,
                    guard,
                    out,
                    minimum_slot,
                    maximum_slot,
                );
            }
            for target_handle in transition.targets() {
                if let Some(target_expression) = syntax
                    .statements
                    .transition_target(target_handle)
                    .expression()
                {
                    collect_expression_tree(
                        syntax,
                        dense_index,
                        target_expression,
                        out,
                        minimum_slot,
                        maximum_slot,
                    );
                }
            }
        }
        StatementNode::Dispatch(dispatch_handle) => {
            let dispatch = syntax.statements.dispatch(*dispatch_handle);
            if dispatch.subjects.is_empty() {
                for arm in dispatch.arms.iter() {
                    let selected = match arm.guard {
                        TransitionGuardNode::Always => Some(true),
                        TransitionGuardNode::When(guard) => {
                            collect_expression_tree(
                                syntax,
                                dense_index,
                                guard,
                                out,
                                minimum_slot,
                                maximum_slot,
                            );
                            guard_value.and_then(|eval| eval(guard))
                        }
                    };
                    if selected != Some(false)
                        && let Some(target) =
                            syntax.statements.transition_target(arm.target).expression()
                    {
                        collect_expression_tree(
                            syntax,
                            dense_index,
                            target,
                            out,
                            minimum_slot,
                            maximum_slot,
                        );
                    }
                    if selected == Some(true) {
                        break;
                    }
                }
                return;
            }
            dispatch.visit_operands(syntax, |operand| {
                collect_expression_tree(
                    syntax,
                    dense_index,
                    operand,
                    out,
                    minimum_slot,
                    maximum_slot,
                );
            });
        }
        StatementNode::Assembly(_) | StatementNode::AuthoredAssembly(_) => {}
    }
}

fn collect_expression_tree<'a>(
    syntax: &'a SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    expression: ExpressionHandle,
    out: &mut Vec<(ExpressionHandle, u32, &'a ExpressionNode)>,
    minimum_slot: &mut u32,
    maximum_slot: &mut u32,
) {
    if !expression.is_valid() {
        return;
    }
    let node = syntax.expressions.expression(expression);
    if let Some(global_slot) = dense_index.expression_slot(expression) {
        if global_slot < *minimum_slot {
            *minimum_slot = global_slot;
        }
        if global_slot > *maximum_slot {
            *maximum_slot = global_slot;
        }
        out.push((expression, global_slot, node));
    }
    match node {
        ExpressionNode::Boolean(_)
        | ExpressionNode::Integer(_)
        | ExpressionNode::Float(_)
        | ExpressionNode::UndeterminedNaN(_)
        | ExpressionNode::String(_)
        | ExpressionNode::Name { .. }
        | ExpressionNode::TypeExpression(_)
        | ExpressionNode::ZeroValue(_) => {}
        ExpressionNode::Unary(unary) => {
            collect_expression_tree(
                syntax,
                dense_index,
                unary.operand,
                out,
                minimum_slot,
                maximum_slot,
            );
        }
        ExpressionNode::Binary(binary) => {
            collect_expression_tree(
                syntax,
                dense_index,
                binary.left,
                out,
                minimum_slot,
                maximum_slot,
            );
            collect_expression_tree(
                syntax,
                dense_index,
                binary.right,
                out,
                minimum_slot,
                maximum_slot,
            );
        }
        ExpressionNode::Cast(cast_handle) => {
            let cast = syntax.expressions.cast(*cast_handle);
            collect_expression_tree(
                syntax,
                dense_index,
                cast.value,
                out,
                minimum_slot,
                maximum_slot,
            );
        }
        ExpressionNode::Borrow(borrow) => {
            collect_expression_tree(
                syntax,
                dense_index,
                borrow.target,
                out,
                minimum_slot,
                maximum_slot,
            );
        }
        ExpressionNode::Indexed(indexed) => {
            collect_expression_tree(
                syntax,
                dense_index,
                indexed.collection,
                out,
                minimum_slot,
                maximum_slot,
            );
            collect_expression_tree(
                syntax,
                dense_index,
                indexed.index,
                out,
                minimum_slot,
                maximum_slot,
            );
        }
        ExpressionNode::Range(range) => {
            collect_expression_tree(
                syntax,
                dense_index,
                range.start,
                out,
                minimum_slot,
                maximum_slot,
            );
            collect_expression_tree(
                syntax,
                dense_index,
                range.end,
                out,
                minimum_slot,
                maximum_slot,
            );
        }
        ExpressionNode::Membership(membership_handle) => {
            let membership = syntax.expressions.membership(*membership_handle);
            collect_expression_tree(
                syntax,
                dense_index,
                membership.value,
                out,
                minimum_slot,
                maximum_slot,
            );
        }
        ExpressionNode::Member(member_handle) => {
            let member = syntax.expressions.member(*member_handle);
            collect_expression_tree(
                syntax,
                dense_index,
                member.receiver,
                out,
                minimum_slot,
                maximum_slot,
            );
        }
        ExpressionNode::Atomic(atomic) => {
            collect_expression_tree(
                syntax,
                dense_index,
                atomic.value,
                out,
                minimum_slot,
                maximum_slot,
            );
            collect_expression_tree(
                syntax,
                dense_index,
                atomic.result,
                out,
                minimum_slot,
                maximum_slot,
            );
        }
        ExpressionNode::RequirementBinding(binding) => {
            collect_expression_tree(
                syntax,
                dense_index,
                binding.machine,
                out,
                minimum_slot,
                maximum_slot,
            );
        }
        ExpressionNode::SavedSubject(saved) => {
            collect_expression_tree(
                syntax,
                dense_index,
                saved.pattern_head,
                out,
                minimum_slot,
                maximum_slot,
            );
        }
        ExpressionNode::ArrayLiteral(elements) => {
            for &element in syntax.expressions.expression_handles(*elements) {
                collect_expression_tree(
                    syntax,
                    dense_index,
                    element,
                    out,
                    minimum_slot,
                    maximum_slot,
                );
            }
        }
        ExpressionNode::StructLiteral(literal_handle) => {
            let literal = syntax.expressions.struct_literal(*literal_handle);
            for field in syntax.expressions.struct_fields(literal.fields) {
                collect_expression_tree(
                    syntax,
                    dense_index,
                    field.value,
                    out,
                    minimum_slot,
                    maximum_slot,
                );
            }
        }
        ExpressionNode::Call(call) => {
            if call.callee.is_valid()
                && !matches!(
                    syntax.expressions.expression(call.callee),
                    ExpressionNode::Name {
                        application: None,
                        ..
                    }
                )
            {
                collect_expression_tree(
                    syntax,
                    dense_index,
                    call.callee,
                    out,
                    minimum_slot,
                    maximum_slot,
                );
            }
            collect_expression_tree(
                syntax,
                dense_index,
                call.receiver,
                out,
                minimum_slot,
                maximum_slot,
            );
            for &argument in syntax.expressions.expression_handles(call.arguments) {
                collect_expression_tree(
                    syntax,
                    dense_index,
                    argument,
                    out,
                    minimum_slot,
                    maximum_slot,
                );
            }
        }
        ExpressionNode::Block(block) => {
            // Block statements do not inherit outer dispatch-guard pruning.
            for &statement in syntax.statements.block_statements(block.statements) {
                collect_statement_expressions(
                    syntax,
                    dense_index,
                    statement,
                    None::<&fn(ExpressionHandle) -> Option<bool>>,
                    out,
                    minimum_slot,
                    maximum_slot,
                );
            }
            collect_expression_tree(
                syntax,
                dense_index,
                block.tail,
                out,
                minimum_slot,
                maximum_slot,
            );
        }
        ExpressionNode::Match(dispatch) => {
            for &capture_handle in syntax.expressions.match_captures(*dispatch) {
                let subject = syntax.expressions.match_subject(capture_handle).subject;
                collect_expression_tree(
                    syntax,
                    dense_index,
                    subject,
                    out,
                    minimum_slot,
                    maximum_slot,
                );
            }
            for arm in syntax.expressions.match_arms(dispatch.arms) {
                for pattern in syntax.expressions.match_patterns(arm.patterns) {
                    match pattern {
                        MatchPattern::Wildcard => {}
                        MatchPattern::Value(value) => {
                            collect_expression_tree(
                                syntax,
                                dense_index,
                                *value,
                                out,
                                minimum_slot,
                                maximum_slot,
                            );
                        }
                        MatchPattern::Destructure(destructure) => {
                            collect_expression_tree(
                                syntax,
                                dense_index,
                                destructure.head,
                                out,
                                minimum_slot,
                                maximum_slot,
                            );
                            for field in syntax.expressions.match_fields(destructure.fields) {
                                if let MatchFieldAction::Equal(value) = field.action {
                                    collect_expression_tree(
                                        syntax,
                                        dense_index,
                                        value,
                                        out,
                                        minimum_slot,
                                        maximum_slot,
                                    );
                                }
                            }
                            collect_expression_tree(
                                syntax,
                                dense_index,
                                destructure.guard,
                                out,
                                minimum_slot,
                                maximum_slot,
                            );
                        }
                    }
                }
                collect_expression_tree(
                    syntax,
                    dense_index,
                    arm.guard,
                    out,
                    minimum_slot,
                    maximum_slot,
                );
                collect_expression_tree(
                    syntax,
                    dense_index,
                    arm.value,
                    out,
                    minimum_slot,
                    maximum_slot,
                );
            }
        }
    }
}

pub(super) const TILE_ROWS: usize =
    (128 * 1024) / std::mem::size_of::<(ExpressionHandle, u32, &ExpressionNode)>();

#[derive(Default)]
struct CloseScratch {
    constants: Vec<(SymbolId, ConstValueId)>,
    overlay_constants: Vec<(SymbolId, u32)>,
    const_remap: Vec<u32>,
    arguments: Vec<u32>,
    call_types: Vec<u32>,
    parameters: Vec<TypeParameter>,
    effective_arguments: Vec<u32>,
    argument_references: Vec<u64>,
    compound_types: CompoundTypeIndex,

    folded_consts: Vec<u32>,
    visitors: Vec<SpecId>,
    equations: Vec<ExpressionHandle>,
}

pub(super) fn caller_conformance_owner_for(
    prepared: &PreparedSideTable,
    spec_header: &prepared_source::side_table::SpecializationEntry,
) -> u32 {
    prepared_source::side_table::decode_conformance_method_symbol(spec_header.declaration_symbol_id)
        .or_else(|| {
            spec_header
                .enclosing_method
                .and_then(|method| prepared.specialization(method))
                .and_then(|enclosing| {
                    prepared_source::side_table::decode_conformance_method_symbol(
                        enclosing.declaration_symbol_id,
                    )
                })
        })
        .map_or(0, |(conf_sym, _)| conf_sym)
}

pub(super) fn enclosing_conf_params_for<'a>(
    syntax: &'a SyntaxTrees,
    index: &'a DeclarationIndex,
    template_record: MachineTemplateRecord,
) -> &'a [TypeParameter] {
    if template_record.enclosing_generic_param_count > 0 {
        let start = template_record.enclosing_type_params_start as usize;
        let end = start + template_record.enclosing_generic_param_count;
        &index.catalog().enclosing_type_params[start..end]
    } else {
        match template_record.body_source {
            MachineBodySource::ConformanceMember {
                conformance_item, ..
            } => match syntax.items.item(conformance_item) {
                Item::Conformance(conformance) => {
                    syntax.items.type_parameters(conformance.type_parameters)
                }
                Item::Const(_)
                | Item::Data(_)
                | Item::Domain(_)
                | Item::Measure(_)
                | Item::Package(_)
                | Item::Use(_)
                | Item::Machine(_)
                | Item::Trait(_)
                | Item::TypeAlias(_) => &[],
            },
            MachineBodySource::TraitDefault { trait_item, .. } => {
                match syntax.items.item(trait_item) {
                    Item::Trait(definition) => {
                        syntax.items.type_parameters(definition.type_parameters)
                    }
                    Item::Conformance(_)
                    | Item::Const(_)
                    | Item::Data(_)
                    | Item::Domain(_)
                    | Item::Measure(_)
                    | Item::Package(_)
                    | Item::Use(_)
                    | Item::Machine(_)
                    | Item::TypeAlias(_) => &[],
                }
            }
            MachineBodySource::RootItem(_) | MachineBodySource::MathematicalEquation { .. } => &[],
        }
    }
}

pub(super) fn close_specializations(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    rows: &mut TypeRows<'_>,
    index: &mut DeclarationIndex,
    prepared: &mut PreparedSideTable,
    worklist: &mut SpecializationWorklist,
) {
    worklist.extend_types = matches!(rows, TypeRows::Product(_));
    let typed = rows.table();
    let mut scratch: CloseScratch = Default::default();
    let has_trait_defaults =
        !typed.trait_default_calls.is_empty() || !typed.inherited_conformance_defaults.is_empty();
    use worker_budget::prelude::*;
    let mut keys = FrozenKeys::default();
    let mut templates = arena::FlatFnvMap::new();
    while !worklist.pending.is_empty() {
        let inputs = PreparationInputs {
            syntax,
            dense_index,
            resolved,
            typed: rows.table(),
        };
        // Capture each parent's depth before any child is admitted.
        let mut wave = Vec::with_capacity(worklist.pending.len());
        while let Some(next) = worklist.pop() {
            match next {
                Ok(id) => wave.push((id, worklist.child_depth)),
                Err(refusal) => {
                    prepared.record_refusal(refusal);
                    return;
                }
            }
        }
        wave.reverse();
        let mut missing = Vec::new();
        for &(id, _) in &wave {
            if !prepared.specialization_type_args(id).is_empty()
                && let Some(header) = prepared.specialization(id)
                && !templates.contains_key(header.declaration_symbol_id)
            {
                templates.insert(header.declaration_symbol_id, None);
                missing.push(header.declaration_symbol_id);
            }
        }
        keys.extend(prepared);
        let worker_count = worker_budget::current_workers().max(1);
        let walk = |&symbol: &u32| {
            let guarded = std::cell::Cell::new(false);
            let body = walk_template((syntax, dense_index), index, symbol, &|_| {
                guarded.set(true);
                None
            });
            (!guarded.get()).then_some(body)
        };
        if worker_count > 1 && missing.len() > 1 {
            let bodies: Vec<_> = missing.par_iter().map(walk).collect();
            for (symbol, body) in missing.into_iter().zip(bodies) {
                templates.insert(symbol, body);
            }
        } else {
            for symbol in missing {
                templates.insert(symbol, walk(&symbol));
            }
        }
        let chunk_size = if wave.len() <= 16 || worker_count <= 1 {
            wave.len().max(1)
        } else {
            wave.len().div_ceil(worker_count * 4).max(8)
        };
        let chunk_plans: Vec<ChunkPlan<'_>> = if wave.len() <= chunk_size || worker_count <= 1 {
            vec![plan_chunk(
                inputs,
                index,
                prepared,
                &wave,
                has_trait_defaults,
                &templates,
                &keys,
            )]
        } else {
            wave.par_chunks(chunk_size)
                .map(|chunk| {
                    plan_chunk(
                        inputs,
                        index,
                        prepared,
                        chunk,
                        has_trait_defaults,
                        &templates,
                        &keys,
                    )
                })
                .collect()
        };
        // Readers index a dense slice, including holes. Allocate the final
        // column once for the wave. Workers already counted its spans.
        let mut commit = WaveCommit {
            has_trait_defaults,
            next_const: prepared.spec_expr_consts.len(),
        };
        let additional: usize = chunk_plans.iter().map(|plan| plan.const_span).sum();
        if commit.next_const == 0 && additional > prepared.spec_expr_consts.capacity() {
            prepared.spec_expr_consts = vec![NONE_SENTINEL; additional];
        } else {
            prepared
                .spec_expr_consts
                .resize(commit.next_const + additional, NONE_SENTINEL);
        }
        for chunk_plan in chunk_plans {
            commit_chunk(
                inputs,
                index,
                prepared,
                worklist,
                &mut commit,
                &mut scratch,
                &chunk_plan,
            );
            drop(chunk_plan);
        }
        // Repeated declarations may have shared an already committed ID.
        prepared.spec_expr_consts.truncate(commit.next_const);
        rows.publish(worklist);
    }
}

type TemplateBody<'a> = (Vec<(ExpressionHandle, u32, &'a ExpressionNode)>, u32, u32);

struct BodyChunkHeader {
    caller_spec: SpecId,
    depth: u16,
    body_expression_base: u32,
    body_expression_count: u32,
    is_generic: bool,
    needs_serial_fold: bool,
    local_consts_start: u32,
    local_consts_end: u32,
    folded_slots_start: u32,
    folded_slots_end: u32,
    spec_types_start: u32,
    spec_types_end: u32,
    calls_start: u32,
    calls_end: u32,
    deferred_rows_start: u32,
    deferred_rows_end: u32,
    const_folded_delta: u32,
    projection_folded_delta: u32,
    conformance_checks_delta: u32,
}

#[derive(Clone, Copy)]
enum CallKind<'a> {
    Invoke(&'a syntax_trees::expression::TableCallExpression),
    Name {
        members: arena::HandleSpan<syntax_trees::identifier::Identifier>,
        application: &'a syntax_trees::expression::StaticSymbolApplication,
    },
    BareEquation,
}

enum PlannedCall<'a> {
    PreResolved {
        local_index: u32,
        target: PreparedCallTarget,
    },
    SerialCall {
        site: CallExpressionSite,
        kind: CallKind<'a>,
    },
}

/// Flat per-chunk output buffer eliminating per-body heap allocations across
/// parallel Stage 04 waves while preserving exact deterministic commit order.
struct ChunkPlan<'a> {
    const_span: usize,
    bodies: Vec<BodyChunkHeader>,
    local_consts: Vec<PreparedConstValue>,
    folded_slots: Vec<(u32, u32)>,
    spec_types: Vec<(u32, u32)>,
    planned_calls: Vec<PlannedCall<'a>>,
    deferred_rows: Vec<(ExpressionHandle, u32, &'a ExpressionNode)>,
}

fn walk_template<'a>(
    source: (&'a SyntaxTrees, &DenseSyntaxIndex),
    index: &DeclarationIndex,
    symbol: u32,
    guard: &impl Fn(ExpressionHandle) -> Option<bool>,
) -> TemplateBody<'a> {
    let mut result = (Vec::new(), u32::MAX, 0);
    walk_template_into(
        source,
        index,
        symbol,
        guard,
        &mut result.0,
        &mut result.1,
        &mut result.2,
    );
    result
}

fn walk_template_into<'a>(
    source: (&'a SyntaxTrees, &DenseSyntaxIndex),
    index: &DeclarationIndex,
    symbol: u32,
    guard: &impl Fn(ExpressionHandle) -> Option<bool>,
    out: &mut Vec<(ExpressionHandle, u32, &'a ExpressionNode)>,
    minimum: &mut u32,
    maximum: &mut u32,
) {
    out.clear();
    *minimum = u32::MAX;
    *maximum = 0;
    let (syntax, dense_index) = source;
    if let Some(template) = index.machine_by_symbol(symbol)
        && let Some(machine) = index.machine_syntax(syntax, template)
    {
        if let MachineBodySource::MathematicalEquation { definition, .. } = template.body_source {
            if let syntax_trees::item::MathematicalDefinitionBody::Definition(body_expr) =
                syntax.root_mathematical_definition(definition).body
            {
                collect_expression_tree(syntax, dense_index, body_expr, out, minimum, maximum);
            }
            return;
        }
        let default_body = match template.body_source {
            MachineBodySource::TraitDefault { signature, .. } => {
                syntax.items.state_signature(signature).default_body
            }
            MachineBodySource::RootItem(_)
            | MachineBodySource::ConformanceMember { .. }
            | MachineBodySource::MathematicalEquation { .. } => None,
        };
        collect_machine_expressions(
            syntax,
            dense_index,
            machine,
            default_body,
            Some(guard),
            out,
            minimum,
            maximum,
        );
    }
}

enum ReadonlyCallResolution {
    Resolved {
        target: PreparedCallTarget,
        conformance_check: bool,
    },
    NoBinding,
    NeedsSerial,
}

// The public table probes ordinary type keys directly. Index only the
// additional keys (method owners, constrained references, scalar and
// syntax arguments) once, as specializations become visible at wave boundaries.
#[derive(Default)]
pub(super) struct FrozenKeys {
    indexed: usize,
    methods: arena::FlatFnvMap<(u32, u64), SpecId>,
    scalars: arena::FlatFnvMap<(u32, u64), ConstValueId>,
    syntax: arena::FlatFnvMap<(u64, u64), u32>,
}

fn syntax_key(argument: StaticSyntaxArgument) -> (u64, u64) {
    match argument {
        StaticSyntaxArgument::TypeReference(slot) => (0, u64::from(slot)),
        StaticSyntaxArgument::Projection { call_slot, ordinal } => {
            (1, u64::from(call_slot) << 32 | u64::from(ordinal))
        }
        StaticSyntaxArgument::FixedWidthInt { signed, bits } => {
            (2, u64::from(signed) << 16 | u64::from(bits))
        }
        StaticSyntaxArgument::RequirementBinding {
            machine_symbol,
            trait_symbol,
            requirement_ordinal,
        } => (
            3 + (u64::from(machine_symbol) << 32),
            u64::from(trait_symbol) << 32 | u64::from(requirement_ordinal),
        ),
    }
}

fn scalar_key(value: PreparedConstValue) -> Option<(u32, u64)> {
    match value {
        PreparedConstValue::Uint(bits) => Some((0, bits)),
        PreparedConstValue::Int(bits) => Some((1, bits as u64)),
        PreparedConstValue::Bool(flag) => Some((2, u64::from(flag))),
        PreparedConstValue::NullaryCase { symbol_id } => Some((3, u64::from(symbol_id))),
        PreparedConstValue::FloatBits(_) | PreparedConstValue::EvaluatedRef { .. } => None,
    }
}

impl FrozenKeys {
    fn extend(&mut self, table: &PreparedSideTable) {
        for position in self.indexed..table.specs.len() {
            let entry = &table.specs[position];
            let id = SpecId::from_zero_based(position);
            if entry.enclosing_method.is_some() || !entry.type_arg_refs.is_empty() {
                self.methods.insert(
                    (
                        entry.enclosing_method.map_or(0, SpecId::raw),
                        entry.key_hash,
                    ),
                    id,
                );
            }
            if entry.type_args.is_empty() {
                continue;
            }
            for &argument in table.specialization_type_args(id) {
                if let Some(value) = decode_spec_const_value(argument)
                    && let Some(key) = table.const_value(value).and_then(scalar_key)
                {
                    self.scalars.insert(key, value);
                } else if let Some(key) = table.decode_syntax_argument(argument) {
                    self.syntax.insert(syntax_key(key), argument);
                }
            }
        }
        self.indexed = table.specs.len();
    }
}

// A failed write can occur inside an optional inference branch. Remember
// it even if another branch subsequently finds a target.
pub(super) enum CallTable<'a> {
    Frozen {
        table: &'a PreparedSideTable,
        keys: &'a FrozenKeys,
        blocked: bool,
        target: Option<PreparedCallTarget>,
        conformance_check: bool,
    },
    Commit(&'a mut PreparedSideTable, &'a mut SpecializationWorklist),
}

impl std::ops::Deref for CallTable<'_> {
    type Target = PreparedSideTable;
    fn deref(&self) -> &Self::Target {
        match self {
            Self::Frozen { table, .. } => table,
            Self::Commit(table, _) => table,
        }
    }
}

impl CallTable<'_> {
    pub(super) fn write(&mut self) -> Option<&mut PreparedSideTable> {
        match self {
            Self::Commit(table, _) => Some(table),
            Self::Frozen { blocked, .. } => {
                *blocked = true;
                None
            }
        }
    }

    pub(super) fn syntax_argument(&mut self, argument: StaticSyntaxArgument) -> Option<u32> {
        if let Self::Frozen { keys, .. } = self
            && let Some(&raw) = keys.syntax.get(syntax_key(argument))
        {
            return Some(raw);
        }
        self.write()?.syntax_argument(argument)
    }

    pub(super) fn scalar(&mut self, value: PreparedConstValue) -> Option<ConstValueId> {
        if let Self::Frozen { keys, .. } = self
            && let Some(key) = scalar_key(value)
            && let Some(&id) = keys.scalars.get(key)
        {
            return Some(id);
        }
        Some(self.write()?.push_const_value(value))
    }

    pub(super) fn specialize(
        &mut self,
        template: MachineTemplateRecord,
        owner: Option<SpecId>,
        arguments: &[u32],
        references: &[u64],
    ) -> Option<SpecId> {
        let symbol = template.symbol_id;
        match self {
            Self::Frozen {
                table,
                keys,
                blocked,
                ..
            } => {
                let found = if owner.is_none() && references.is_empty() {
                    table.find_specialization(symbol, arguments)
                } else {
                    let hash = prepared_source::side_table::hash_specialization_key_with_refs(
                        symbol, arguments, references,
                    );
                    keys.methods
                        .get((owner.map_or(0, SpecId::raw), hash))
                        .copied()
                        .filter(|&id| {
                            let entry = &table.specs[id.zero_based_index()];
                            entry.enclosing_method == owner
                                && entry.declaration_symbol_id == symbol
                                && table.specialization_type_args(id) == arguments
                                && table.specialization_type_arg_refs(id) == references
                        })
                };
                *blocked |= found.is_none();
                found
            }
            Self::Commit(table, worklist) => {
                let before = table.specialization_count();
                let id = table.register_method_specialization(
                    owner,
                    symbol,
                    template.declaration_index,
                    template.is_nested,
                    arguments,
                    references,
                    0,
                    0,
                )?;
                if table.specialization_count() > before {
                    worklist.push(id);
                }
                Some(id)
            }
        }
    }

    fn record_closed_call(&mut self, caller: SpecId, local: u32, result: PreparedCallTarget) {
        match self {
            Self::Frozen { target, .. } => *target = Some(result),
            Self::Commit(table, _) => {
                table.record_closed_call(caller, local, result);
            }
        }
    }

    fn check_conformance(&mut self) {
        match self {
            Self::Frozen {
                conformance_check, ..
            } => *conformance_check = true,
            Self::Commit(table, _) => {
                table.metrics.conformance_checks_count =
                    table.metrics.conformance_checks_count.saturating_add(1)
            }
        }
    }
}

fn try_resolve_call_site_readonly(
    inputs: IndexedPreparationInputs<'_>,
    table: &PreparedSideTable,
    keys: &FrozenKeys,
    caller: CallerSpecializationContext<'_>,
    site: CallExpressionSite,
    kind: CallKind<'_>,
    scratch: &mut CloseScratch,
) -> ReadonlyCallResolution {
    let mut frozen = CallTable::Frozen {
        table,
        keys,
        blocked: false,
        target: None,
        conformance_check: false,
    };
    if close_call_site(inputs, &mut frozen, caller, site, kind, scratch).is_some()
        && let CallTable::Frozen {
            target,
            blocked: false,
            conformance_check,
            ..
        } = frozen
    {
        return match target {
            Some(target) => ReadonlyCallResolution::Resolved {
                target,
                conformance_check,
            },
            None if matches!(kind, CallKind::Name { .. }) => ReadonlyCallResolution::NoBinding,
            None => ReadonlyCallResolution::NeedsSerial,
        };
    }
    ReadonlyCallResolution::NeedsSerial
}

fn plan_chunk<'a>(
    inputs: PreparationInputs<'a>,
    index: &DeclarationIndex,
    prepared: &PreparedSideTable,
    chunk: &[(SpecId, u16)],
    has_trait_defaults: bool,
    templates: &arena::FlatFnvMap<u32, Option<TemplateBody<'a>>>,
    keys: &FrozenKeys,
) -> ChunkPlan<'a> {
    let PreparationInputs {
        syntax,
        resolved,
        typed,
        ..
    } = inputs;
    let indexed_inputs = inputs.with_index(index);
    let mut plan = ChunkPlan {
        const_span: 0,
        bodies: Vec::with_capacity(chunk.len()),
        local_consts: Vec::new(),
        folded_slots: Vec::new(),
        spec_types: Vec::new(),
        planned_calls: Vec::new(),
        deferred_rows: Vec::new(),
    };
    let mut scratch = CloseScratch::default();
    let mut walked_expressions: Vec<(ExpressionHandle, u32, &'a ExpressionNode)> = Vec::new();
    let mut reverse_calls = Vec::new();

    for &(caller_spec, depth) in chunk {
        let Some(spec_header) = prepared.specialization(caller_spec) else {
            continue;
        };
        let symbol = spec_header.declaration_symbol_id;
        let Some(template_record) = index.machine_by_symbol(symbol) else {
            continue;
        };
        let Some(machine) = index.machine_syntax(syntax, template_record) else {
            continue;
        };
        let arguments = prepared.specialization_type_args(caller_spec);
        let enclosing_conf_parameters = enclosing_conf_params_for(syntax, index, template_record);
        let machine_type_parameters = syntax.items.type_parameters(machine.type_parameters);
        scratch.parameters.clear();
        scratch
            .parameters
            .extend_from_slice(enclosing_conf_parameters);
        scratch
            .parameters
            .extend_from_slice(machine_type_parameters);

        let (expressions, spec_base, maximum): (
            &[(ExpressionHandle, u32, &'a ExpressionNode)],
            u32,
            u32,
        ) = if let Some(Some(cached)) = templates.get(symbol) {
            (&cached.0, cached.1, cached.2)
        } else {
            let mut min_slot = u32::MAX;
            let mut max_slot = 0;
            walk_template_into(
                (inputs.syntax, inputs.dense_index),
                index,
                symbol,
                &|guard| {
                    if arguments.is_empty() {
                        None
                    } else {
                        specialized_type_guard(inputs, guard, &scratch.parameters, arguments)
                    }
                },
                &mut walked_expressions,
                &mut min_slot,
                &mut max_slot,
            );
            (&walked_expressions, min_slot, max_slot)
        };
        if expressions.is_empty() {
            continue;
        }
        let spec_count = maximum - spec_base + 1;
        let is_generic = !arguments.is_empty();

        let local_consts_start = plan.local_consts.len();
        let folded_slots_start = plan.folded_slots.len();
        let spec_types_start = plan.spec_types.len();
        let calls_start = plan.planned_calls.len();
        let deferred_rows_start = plan.deferred_rows.len();

        let mut needs_serial_fold = !build_spec_const_env_overlay(
            &mut scratch.overlay_constants,
            resolved,
            typed,
            enclosing_conf_parameters,
            machine_type_parameters,
            arguments,
            &mut plan.local_consts,
            local_consts_start,
        );

        scratch.folded_consts.clear();
        scratch
            .folded_consts
            .resize(spec_count as usize, NONE_SENTINEL);
        reverse_calls.clear();
        let mut const_folded_delta = 0u32;
        let mut projection_folded_delta = 0u32;
        let mut conformance_checks_delta = 0u32;

        // Reverse preorder folds children before parents in 128 KiB L2 tiles.
        let mut end = expressions.len();
        while end != 0 {
            let start = end.saturating_sub(TILE_ROWS);
            for position in (start..end).rev() {
                let (expression, global_slot, expr_node) = expressions[position];
                let Some(local_index) = global_slot
                    .checked_sub(spec_base)
                    .filter(|&local| local < spec_count)
                else {
                    continue;
                };
                let expression_type = typed.expression_type(global_slot);
                if !needs_serial_fold {
                    let expression_symbol =
                        resolved_expression_symbol_by_slot(resolved, global_slot);
                    match fold_body_expression_const_overlay(
                        indexed_inputs,
                        prepared,
                        expression,
                        global_slot,
                        expr_node,
                        OverlayBodyConstEvalScope {
                            expression_type,
                            expression_symbol,
                            spec_base,
                            spec_count,
                            folded_consts: &scratch.folded_consts,
                            owner_symbol_id: spec_header.declaration_symbol_id,
                            spec_const_env: &scratch.overlay_constants,
                            local_const_base: local_consts_start,
                        },
                        &mut plan.local_consts,
                    ) {
                        OverlayFoldOutcome::None => {}
                        OverlayFoldOutcome::Folded {
                            raw_id,
                            const_folded_delta: folded_add,
                            projection_folded_delta: proj_add,
                        } => {
                            scratch.folded_consts[local_index as usize] = raw_id;
                            plan.folded_slots.push((local_index, raw_id));
                            const_folded_delta = const_folded_delta.saturating_add(folded_add);
                            projection_folded_delta =
                                projection_folded_delta.saturating_add(proj_add);
                        }
                        OverlayFoldOutcome::NeedsSerial => {
                            needs_serial_fold = true;
                        }
                    }
                }
                if is_generic && let Some(raw) = expression_type {
                    let specialized = substitute_type_id_with_params(
                        raw,
                        Some(resolved),
                        typed,
                        &scratch.parameters,
                        arguments,
                        Some(&mut scratch.compound_types),
                    );
                    if specialized != NONE_SENTINEL {
                        plan.spec_types.push((local_index, specialized));
                    }
                }
                let (kind, symbol) = if let ExpressionNode::Call(call) = expr_node {
                    let target_symbol = typed
                        .call_target_for_expression(global_slot)
                        .or_else(|| resolved_expression_symbol_by_slot(resolved, global_slot));
                    if let Some(sym) = target_symbol
                        && let Some(template) = index.machine_by_symbol(sym)
                        && let MachineBodySource::MathematicalEquation { definition, .. } =
                            template.body_source
                    {
                        let param_count = syntax
                            .items
                            .mathematical_parameters(
                                syntax.root_mathematical_definition(definition).parameters,
                            )
                            .len();
                        let arg_count = syntax.expressions.expression_handles(call.arguments).len();
                        if arg_count != param_count {
                            continue;
                        }
                    }
                    (CallKind::Invoke(call), target_symbol)
                } else if let ExpressionNode::Name {
                    members,
                    application: Some(application),
                } = expr_node
                    && !application.arguments.is_empty()
                {
                    (
                        CallKind::Name {
                            members: *members,
                            application,
                        },
                        resolved_expression_symbol_by_slot(resolved, global_slot),
                    )
                } else if let ExpressionNode::Name {
                    application: None, ..
                } = expr_node
                    && let Some(symbol) = resolved_expression_symbol_by_slot(resolved, global_slot)
                    && let Some(template) = index.machine_by_symbol(symbol)
                    && matches!(
                        template.body_source,
                        MachineBodySource::MathematicalEquation { .. }
                    )
                    && template.generic_param_count == 0
                {
                    (CallKind::BareEquation, Some(symbol))
                } else {
                    continue;
                };
                reverse_calls.push((
                    CallExpressionSite {
                        expression,
                        global_slot,
                        local_index,
                        specialized_symbol: symbol.unwrap_or(NONE_SENTINEL),
                    },
                    kind,
                ));
            }
            end = start;
        }

        let caller_conformance_owner = caller_conformance_owner_for(prepared, spec_header);
        let call_env_ready = !reverse_calls.is_empty() && {
            scratch.arguments.clear();
            scratch.arguments.extend_from_slice(arguments);
            scratch.constants.clear();
            scratch.overlay_constants.iter().all(|&(symbol, raw)| {
                let id = if raw & LOCAL_CONST_TAG == 0 {
                    ConstValueId::new(raw)
                } else {
                    let value =
                        plan.local_consts[local_consts_start + (raw & !LOCAL_CONST_TAG) as usize];
                    scalar_key(value).and_then(|key| keys.scalars.get(key).copied())
                };
                let Some(id) = id else {
                    return false;
                };
                scratch.constants.push((symbol, id));
                true
            })
        };

        if needs_serial_fold {
            // Discard partial local consts / folded slots for this rare body and
            // defer its full fold pass to serial `commit_chunk` using the exact
            // mutating `fold_body_expression_const`.
            plan.local_consts.truncate(local_consts_start);
            plan.folded_slots.truncate(folded_slots_start);
            const_folded_delta = 0;
            projection_folded_delta = 0;
            plan.deferred_rows.extend_from_slice(expressions);
        } else if plan.folded_slots.len() != folded_slots_start {
            plan.const_span += spec_count as usize;
        }

        // Resolve calls in forward discovery order.
        for &(site, kind) in reverse_calls.iter().rev() {
            let local_index = site.local_index;
            // A direct call with no static operands never reads the caller's
            // constant environment, even if a local scalar still needs an ID.
            let resolution = if call_env_ready
                || matches!(kind,CallKind::Invoke(call)
                if call.machine_arguments.is_empty() && !call.callee.is_valid() && !call.receiver.is_valid())
            {
                try_resolve_call_site_readonly(
                    indexed_inputs,
                    prepared,
                    keys,
                    CallerSpecializationContext {
                        has_trait_defaults,
                        caller_spec,
                        spec_header,
                        caller_conformance_owner,
                        template_record,
                        machine,
                    },
                    site,
                    kind,
                    &mut scratch,
                )
            } else {
                ReadonlyCallResolution::NeedsSerial
            };
            match resolution {
                ReadonlyCallResolution::Resolved {
                    target,
                    conformance_check,
                } => {
                    if conformance_check {
                        conformance_checks_delta = conformance_checks_delta.saturating_add(1);
                    }
                    plan.planned_calls.push(PlannedCall::PreResolved {
                        local_index,
                        target,
                    });
                }
                ReadonlyCallResolution::NoBinding => {}
                ReadonlyCallResolution::NeedsSerial => plan
                    .planned_calls
                    .push(PlannedCall::SerialCall { site, kind }),
            }
        }

        plan.bodies.push(BodyChunkHeader {
            caller_spec,
            depth,
            body_expression_base: spec_base,
            body_expression_count: spec_count,
            is_generic,
            needs_serial_fold,
            local_consts_start: local_consts_start as u32,
            local_consts_end: plan.local_consts.len() as u32,
            folded_slots_start: folded_slots_start as u32,
            folded_slots_end: plan.folded_slots.len() as u32,
            spec_types_start: spec_types_start as u32,
            spec_types_end: plan.spec_types.len() as u32,
            calls_start: calls_start as u32,
            calls_end: plan.planned_calls.len() as u32,
            deferred_rows_start: deferred_rows_start as u32,
            deferred_rows_end: plan.deferred_rows.len() as u32,
            const_folded_delta,
            projection_folded_delta,
            conformance_checks_delta,
        });
    }
    plan
}

struct WaveCommit {
    has_trait_defaults: bool,
    next_const: usize,
}

impl WaveCommit {
    fn claim_constants(
        &mut self,
        prepared: &mut PreparedSideTable,
        caller: SpecId,
    ) -> std::ops::Range<usize> {
        let entry = &mut prepared.specs[caller.zero_based_index()];
        assert!(entry.specialized_consts.is_empty());
        let range = prepared_source::side_table::DenseSliceRange::new(
            u32::try_from(self.next_const).expect("specialized constant offset exceeds u32"),
            entry.body_expression_count,
        );
        entry.specialized_consts = range;
        self.next_const += entry.body_expression_count as usize;
        range.as_usize_range()
    }
}

struct CallerSpecializationContext<'a> {
    has_trait_defaults: bool,
    caller_spec: SpecId,
    spec_header: &'a prepared_source::side_table::SpecializationEntry,
    caller_conformance_owner: u32,
    template_record: MachineTemplateRecord,
    machine: &'a Machine,
}

#[derive(Clone, Copy)]
struct CallExpressionSite {
    expression: ExpressionHandle,
    global_slot: u32,
    local_index: u32,
    specialized_symbol: u32,
}

fn commit_chunk<'a>(
    inputs: PreparationInputs<'a>,
    index: &'a DeclarationIndex,
    prepared: &mut PreparedSideTable,
    worklist: &mut SpecializationWorklist,
    commit: &mut WaveCommit,
    scratch: &mut CloseScratch,
    chunk_plan: &ChunkPlan<'a>,
) {
    let has_trait_defaults = commit.has_trait_defaults;
    let PreparationInputs {
        syntax,
        resolved,
        typed,
        ..
    } = inputs;
    let indexed_inputs = inputs.with_index(index);

    for body in &chunk_plan.bodies {
        worklist.child_depth = body.depth;
        let caller_spec = body.caller_spec;
        let Some(spec_header) = prepared.initialize_specialization_body_span_selective(
            caller_spec,
            body.body_expression_base,
            body.body_expression_count,
            body.is_generic,
        ) else {
            continue;
        };
        let spec_base = spec_header.body_expression_base;
        let spec_count = spec_header.body_expression_count;
        let types_offset = spec_header.specialized_types.offset as usize;
        let has_types_slice = spec_header.specialized_types.length == spec_count;

        if has_types_slice {
            for &(local_index, specialized_type) in
                &chunk_plan.spec_types[body.spec_types_start as usize..body.spec_types_end as usize]
            {
                prepared.spec_expr_types[types_offset + local_index as usize] = specialized_type;
            }
        }

        let mut env_prepared = false;
        let mut caller_context_cache: Option<(u32, MachineTemplateRecord, &'a Machine)> = None;
        let prepare_caller_env =
            |prepared: &mut PreparedSideTable,
             scratch: &mut CloseScratch,
             env_prepared: &mut bool,
             caller_context_cache: &mut Option<(u32, MachineTemplateRecord, &'a Machine)>|
             -> Option<(u32, MachineTemplateRecord, &'a Machine)> {
                if let Some(cached) = *caller_context_cache {
                    return Some(cached);
                }
                let caller_conformance_owner = caller_conformance_owner_for(prepared, &spec_header);
                let template_record = index.machine_by_symbol(spec_header.declaration_symbol_id)?;
                let machine = index.machine_syntax(syntax, template_record)?;
                if !*env_prepared {
                    scratch.arguments.clear();
                    scratch
                        .arguments
                        .extend_from_slice(prepared.specialization_type_args(caller_spec));
                    let enclosing_conf_parameters =
                        enclosing_conf_params_for(syntax, index, template_record);
                    let machine_type_parameters =
                        syntax.items.type_parameters(machine.type_parameters);
                    scratch.parameters.clear();
                    scratch
                        .parameters
                        .extend_from_slice(enclosing_conf_parameters);
                    scratch
                        .parameters
                        .extend_from_slice(machine_type_parameters);
                    build_spec_const_env(
                        &mut scratch.constants,
                        resolved,
                        typed,
                        prepared,
                        enclosing_conf_parameters,
                        machine_type_parameters,
                        &scratch.arguments,
                    );
                    *env_prepared = true;
                }
                let cached = (caller_conformance_owner, template_record, machine);
                *caller_context_cache = Some(cached);
                Some(cached)
            };

        if body.needs_serial_fold {
            if prepare_caller_env(
                prepared,
                scratch,
                &mut env_prepared,
                &mut caller_context_cache,
            )
            .is_none()
            {
                continue;
            }
            // Deferred evaluation also writes directly to the final column.
            // Its first fold determines whether this body needs a slice.
            let mut column = std::mem::take(&mut prepared.spec_expr_consts);
            let mut range = 0..0;
            let deferred_rows = &chunk_plan.deferred_rows
                [body.deferred_rows_start as usize..body.deferred_rows_end as usize];
            let mut end = deferred_rows.len();
            while end != 0 {
                let start = end.saturating_sub(TILE_ROWS);
                for position in (start..end).rev() {
                    let (expression, global_slot, expr_node) = deferred_rows[position];
                    let Some(local_index) = global_slot
                        .checked_sub(spec_base)
                        .filter(|&local| local < spec_count)
                    else {
                        continue;
                    };
                    let expression_type = typed.expression_type(global_slot);
                    let expression_symbol =
                        resolved_expression_symbol_by_slot(resolved, global_slot);
                    if let Some(const_id) = fold_body_expression_const(
                        indexed_inputs,
                        prepared,
                        expression,
                        global_slot,
                        expr_node,
                        BodyConstEvalScope {
                            expression_type,
                            expression_symbol,
                            spec_base,
                            spec_count,
                            folded_consts: &column[range.clone()],
                            owner_symbol_id: spec_header.declaration_symbol_id,
                            spec_const_env: &scratch.constants,
                        },
                    ) {
                        if range.is_empty() {
                            column.resize(column.len() + spec_count as usize, NONE_SENTINEL);
                            range = if spec_header.specialized_consts.is_empty() {
                                commit.claim_constants(prepared, caller_spec)
                            } else {
                                column.len() - spec_count as usize..column.len()
                            };
                        }
                        column[range.start + local_index as usize] = const_id.raw();
                    }
                }
                end = start;
            }
            if !spec_header.specialized_consts.is_empty() && !range.is_empty() {
                column.truncate(range.start);
            }
            prepared.spec_expr_consts = column;
        } else {
            let local_consts = &chunk_plan.local_consts
                [body.local_consts_start as usize..body.local_consts_end as usize];
            scratch.const_remap.clear();
            scratch.const_remap.reserve(local_consts.len());
            for &value in local_consts {
                scratch
                    .const_remap
                    .push(prepared.push_const_value(value).raw());
            }
            let folded_slots = &chunk_plan.folded_slots
                [body.folded_slots_start as usize..body.folded_slots_end as usize];
            if !folded_slots.is_empty() && spec_header.specialized_consts.is_empty() {
                let range = commit.claim_constants(prepared, caller_spec);
                let destination = &mut prepared.spec_expr_consts[range];
                for &(local_index, raw_id) in folded_slots {
                    let committed = if (raw_id & LOCAL_CONST_TAG) != 0 {
                        scratch.const_remap[(raw_id & !LOCAL_CONST_TAG) as usize]
                    } else {
                        raw_id
                    };
                    destination[local_index as usize] = committed;
                }
            }
            if body.const_folded_delta != 0 {
                prepared.metrics.const_folded_count = prepared
                    .metrics
                    .const_folded_count
                    .saturating_add(body.const_folded_delta);
            }
            if body.projection_folded_delta != 0 {
                prepared.metrics.projection_folded_count = prepared
                    .metrics
                    .projection_folded_count
                    .saturating_add(body.projection_folded_delta);
            }
        }

        if body.conformance_checks_delta != 0 {
            prepared.metrics.conformance_checks_count = prepared
                .metrics
                .conformance_checks_count
                .saturating_add(body.conformance_checks_delta);
        }

        let planned_calls =
            &chunk_plan.planned_calls[body.calls_start as usize..body.calls_end as usize];
        for planned in planned_calls {
            match *planned {
                PlannedCall::PreResolved {
                    local_index,
                    target,
                } => {
                    prepared.record_closed_call(caller_spec, local_index, target);
                }
                PlannedCall::SerialCall { site, kind } => {
                    let Some((caller_conformance_owner, template_record, machine)) =
                        prepare_caller_env(
                            prepared,
                            scratch,
                            &mut env_prepared,
                            &mut caller_context_cache,
                        )
                    else {
                        break;
                    };
                    close_call_site(
                        indexed_inputs,
                        &mut CallTable::Commit(prepared, worklist),
                        CallerSpecializationContext {
                            has_trait_defaults,
                            caller_spec,
                            spec_header: &spec_header,
                            caller_conformance_owner,
                            template_record,
                            machine,
                        },
                        site,
                        kind,
                        scratch,
                    )
                    .expect("committing calls permits writes");
                }
            }
        }
    }
}

fn close_call_site(
    indexed: IndexedPreparationInputs<'_>,
    prepared: &mut CallTable<'_>,
    caller: CallerSpecializationContext<'_>,
    site: CallExpressionSite,
    kind: CallKind<'_>,
    scratch: &mut CloseScratch,
) -> Option<()> {
    let call = match kind {
        CallKind::Invoke(call) => call,
        CallKind::Name {
            members,
            application,
        } => {
            return close_name_application(
                indexed,
                prepared,
                caller,
                site,
                members,
                application,
                scratch,
            );
        }
        CallKind::BareEquation => {
            if let Some(template) = indexed.index.machine_by_symbol(site.specialized_symbol)
                && matches!(
                    template.body_source,
                    MachineBodySource::MathematicalEquation { .. }
                )
                && template.generic_param_count == 0
                && let Some(target_spec_id) = prepared.specialize(template, None, &[], &[])
            {
                prepared.record_closed_call(
                    caller.caller_spec,
                    site.local_index,
                    PreparedCallTarget::Machine {
                        spec_id: target_spec_id,
                    },
                );
            }
            return Some(());
        }
    };
    let CallerSpecializationContext {
        has_trait_defaults,
        caller_spec,
        spec_header,
        caller_conformance_owner,
        template_record,
        machine,
    } = caller;
    let CallExpressionSite {
        expression,
        global_slot,
        local_index,
        specialized_symbol,
    } = site;
    let IndexedPreparationInputs {
        index,
        syntax,
        dense_index,
        resolved,
        typed,
    } = indexed;
    let spec_const_env = &mut scratch.constants;
    let active_spec_args = &mut scratch.arguments;
    let call_type_arguments = &mut scratch.call_types;
    let effective_caller_type_parameters = &mut scratch.parameters;
    let effective_arguments = &mut scratch.effective_arguments;
    let call_arg_refs = &mut scratch.argument_references;
    if let Some(route) = resolved.call_route_for_slot(global_slot)
        && route.is_selection()
    {
        prepared.record_closed_call(
            caller_spec,
            local_index,
            PreparedCallTarget::Selection {
                request_id: u32::from(route.operation),
            },
        );
        return Some(());
    }

    let mut pre_resolved_direct: Option<MachineTemplateRecord> = None;
    let inherited = if has_trait_defaults {
        typed.trait_default_call(global_slot).or_else(|| {
            // A bare requirement inside a default's lexical subtree uses
            // the selected conformance, including inherited defaults.
            if call.receiver.is_valid()
                || !call.callee.is_valid()
                || typed.inherited_conformance_defaults.is_empty()
            {
                return None;
            }
            if specialized_symbol != NONE_SENTINEL {
                pre_resolved_direct = index.machine_by_symbol(specialized_symbol);
                if pre_resolved_direct.is_some() {
                    return None;
                }
            }
            let ExpressionNode::Name { members, .. } = syntax.expressions.expression(call.callee)
            else {
                return None;
            };
            let [name] = syntax.expressions.identifier_path_members(*members) else {
                return None;
            };
            let owner = spec_header.enclosing_method.unwrap_or(caller_spec);
            let (conformance, _) = prepared_source::side_table::decode_conformance_method_symbol(
                prepared.specialization(owner)?.declaration_symbol_id,
            )?;
            let mut candidates = typed
                .inherited_conformance_defaults
                .iter()
                .filter(|default| {
                    if default.conformance_symbol != conformance {
                        return false;
                    }
                    let symbol = synthesized_conformance_method_symbol(
                        conformance,
                        default.member_index as usize,
                    );
                    index
                        .machine_by_symbol(symbol)
                        .and_then(|method| index.machine_syntax(syntax, method))
                        .is_some_and(|candidate| {
                            candidate.name.as_str(syntax) == name.as_str(syntax)
                        })
                });
            let selected = candidates.next()?;
            candidates.next().is_none().then_some(selected)
        })
    } else {
        None
    };
    let mut callee_symbol_id = inherited
        .map(|call| {
            synthesized_conformance_method_symbol(
                call.conformance_symbol,
                call.member_index as usize,
            )
        })
        .or_else(|| (specialized_symbol != NONE_SENTINEL).then_some(specialized_symbol))
        .or_else(|| {
            call.callee
                .is_valid()
                .then(|| resolved.expression_symbol(dense_index, call.callee))
                .flatten()
                .map(|symbol| symbol.raw())
        })
        .unwrap_or(NONE_SENTINEL);

    if !active_spec_args.is_empty()
        && !call.receiver.is_valid()
        && call.callee.is_valid()
        && let ExpressionNode::Name { members, .. } = syntax.expressions.expression(call.callee)
        && let [ident] = syntax.expressions.identifier_path_members(*members)
        && let Some(param_idx) = effective_caller_type_parameters
            .iter()
            .position(|tp| tp.name.as_str(syntax) == ident.as_str(syntax))
        && let Some(&raw_bound) = active_spec_args.get(param_idx)
    {
        if let Some(target_spec) = prepared_source::side_table::decode_spec_callable(raw_bound) {
            prepared.record_closed_call(
                caller_spec,
                local_index,
                PreparedCallTarget::Machine {
                    spec_id: target_spec,
                },
            );
            return Some(());
        }
        if let Some(poly_sym) =
            prepared_source::side_table::decode_spec_symbol(raw_bound).or_else(|| {
                if let Some(
                    prepared_source::side_table::StaticSyntaxArgument::RequirementBinding {
                        machine_symbol,
                        ..
                    },
                ) = prepared.decode_syntax_argument(raw_bound)
                {
                    Some(machine_symbol)
                } else {
                    None
                }
            })
            && let Some(poly_template) = index.machine_by_symbol(poly_sym)
        {
            callee_symbol_id = poly_sym;
            pre_resolved_direct = Some(poly_template);
        }
    }

    if callee_symbol_id == NONE_SENTINEL
        && call.receiver.is_valid()
        && call.target_is_static
        && let Some(receiver_symbol) = resolved.expression_symbol(dense_index, call.receiver)
        && let Some((template, _)) = index.find_conformance_method_by_symbol(
            syntax,
            receiver_symbol.raw(),
            call.target.as_str(syntax),
        )
    {
        callee_symbol_id = template.symbol_id;
        pre_resolved_direct = Some(template);
    }

    if callee_symbol_id == NONE_SENTINEL {
        if call.callee.is_valid()
            && let Some(callee_slot) = dense_index.expression_slot(call.callee)
            && let Some(callee_type) = typed.expression_type(callee_slot)
        {
            let specialized_callee = substitute_type_id(callee_type, typed, active_spec_args);
            if is_callable_type(specialized_callee, typed) {
                prepared.record_closed_call(
                    caller_spec,
                    local_index,
                    PreparedCallTarget::Boundary { application_id: 0 },
                );
                return Some(());
            }
        }
        if call.receiver.is_valid() {
            if call.target_is_static {
                // Applied trait requirement call (e.g. `Identity::<Value>::identity(v)`):
                // dispatched at the trait boundary rather than as a direct machine symbol.
                prepared.record_closed_call(
                    caller_spec,
                    local_index,
                    PreparedCallTarget::Boundary { application_id: 0 },
                );
                return Some(());
            }
            let method_name = call.target.as_str(syntax);
            let receiver_type = dense_index
                .expression_slot(call.receiver)
                .and_then(|slot| typed.expression_type(slot))
                .map(|raw_type| substitute_type_id(raw_type, typed, active_spec_args))
                .and_then(|ty| unwrap_reference_carrier(ty, typed));
            if let Some(carrier_type) = receiver_type
                && let Some(carrier_row) = typed.type_pool.row(carrier_type)
            {
                let is_data_carrier =
                    matches!(carrier_row.kind, TypeKind::Data | TypeKind::GenericInstance);
                if is_data_carrier
                    && ((index.is_atomic_type_symbol(carrier_row.data_first)
                        && is_builtin_atomic_method(method_name))
                        || typed.build_method(global_slot).is_some()
                        || data_symbol_has_callable_field(
                            syntax,
                            dense_index,
                            typed,
                            index,
                            carrier_row.data_first,
                            method_name,
                        )
                        || trait_symbol_has_method(
                            syntax,
                            dense_index,
                            resolved,
                            index,
                            carrier_row.data_first,
                            method_name,
                        ))
                {
                    prepared.record_closed_call(
                        caller_spec,
                        local_index,
                        PreparedCallTarget::Boundary { application_id: 0 },
                    );
                    return Some(());
                }
            }
        }
        let (span_start, span_end) = expression_span_bounds(syntax, expression);
        prepared.write()?.record_refusal(PrepareRefusal {
            kind: PrepareRefusalKind::UnresolvedCallTarget,
            span_start,
            span_end,
            related_symbol_id: spec_header.declaration_symbol_id,
            specialization: Some(caller_spec),
        });
        return Some(());
    }

    // Collect explicit static type/const arguments from `call.machine_arguments`
    // and (if present) from an applied `call.callee` name.
    let caller_type_params: &[TypeParameter] = effective_caller_type_parameters;
    let explicit_static_arguments: &[StaticMachineArgument] = if !call.machine_arguments.is_empty()
    {
        &call.machine_arguments
    } else if call.callee.is_valid()
        && let ExpressionNode::Name {
            application: Some(application),
            ..
        } = syntax.expressions.expression(call.callee)
    {
        &application.arguments
    } else {
        &[]
    };
    let direct_template = if let Some(found) = pre_resolved_direct
        && found.symbol_id == callee_symbol_id
    {
        Some(found)
    } else {
        index.machine_by_symbol(callee_symbol_id)
    };

    // Fast path: monomorphic direct call with no explicit static arguments,
    // no inherited trait default, and an already-registered monomorphic SpecId.
    if explicit_static_arguments.is_empty()
        && inherited.is_none()
        && let Some(callee_template) = direct_template
        && !callee_template.is_bodyless
        && callee_template.generic_param_count == 0
        && callee_template.enclosing_generic_param_count == 0
        && let Some(callee_spec_id) = callee_template.monomorphic_spec_id
        && !(callee_template.is_nested
            && matches!(callee_template.body_source, MachineBodySource::RootItem(_))
            && (matches!(
                template_record.body_source,
                MachineBodySource::TraitDefault { .. }
                    | MachineBodySource::ConformanceMember { .. }
            ) || spec_header.enclosing_method.is_some()))
    {
        if matches!(
            callee_template.body_source,
            MachineBodySource::ConformanceMember { .. }
        ) {
            prepared.check_conformance();
        }
        prepared.record_closed_call(
            caller_spec,
            local_index,
            PreparedCallTarget::Machine {
                spec_id: callee_spec_id,
            },
        );
        return Some(());
    }

    let specialization_scope = ActiveSpecializationScope {
        caller_type_params,
        active_spec_args,
        spec_const_env,
        owner_symbol_id: spec_header.declaration_symbol_id,
    };
    call_type_arguments.clear();
    if !explicit_static_arguments.is_empty() {
        collect_static_call_args(
            indexed,
            prepared,
            StaticCallArguments {
                arguments: explicit_static_arguments,
                call_slot: Some(global_slot),
            },
            specialization_scope,
            call_type_arguments,
        )?;
    }
    if !explicit_static_arguments.is_empty()
        && let Some(callee_template) = direct_template
        && let Some(callee_decl) = index.machine_syntax(syntax, callee_template)
    {
        let callee_tparams = syntax.items.type_parameters(callee_decl.type_parameters);
        for ((argument, encoded), callee_tp) in explicit_static_arguments
            .iter()
            .zip(call_type_arguments.iter_mut())
            .zip(callee_tparams.iter())
        {
            if matches!(callee_tp.kind, TypeParameterKind::Const { .. })
                && prepared_source::side_table::decode_spec_symbol(*encoded).is_none()
                && decode_spec_const_value(*encoded).is_none()
                && prepared.decode_syntax_argument(*encoded).is_none()
                && let Some(symbol) = resolved.static_argument_symbol(dense_index, argument)
                && index.machine_by_symbol(symbol.raw()).is_some()
                && let Some(spec_sym) =
                    prepared_source::side_table::encode_spec_symbol(symbol.raw())
            {
                *encoded = spec_sym;
            }
        }
    }

    // An applied machine argument must carry its own specialization.
    // Its enclosing call can have no type arguments at all, or a
    // different ordering, so reconstructing the target there loses information.
    for (argument, encoded) in explicit_static_arguments
        .iter()
        .zip(call_type_arguments.iter_mut())
    {
        let Some(template) = resolved
            .static_argument_symbol(dense_index, argument)
            .and_then(|symbol| index.machine_by_symbol(symbol.raw()))
        else {
            continue;
        };
        if template.is_bodyless {
            continue;
        }
        let enclosing_count = template.enclosing_generic_param_count;
        let has_enclosing = enclosing_count > 0 && active_spec_args.len() >= enclosing_count;
        if let Some(application) = argument.application.as_ref() {
            if application.arguments.is_empty()
                || template.generic_param_count != application.arguments.len()
            {
                continue;
            }
            effective_arguments.clear();
            if has_enclosing {
                effective_arguments.extend_from_slice(&active_spec_args[..enclosing_count]);
            }
            collect_static_call_args(
                indexed,
                prepared,
                StaticCallArguments {
                    arguments: &application.arguments,
                    call_slot: None,
                },
                specialization_scope,
                effective_arguments,
            )?;
            let expected_len =
                template.generic_param_count + if has_enclosing { enclosing_count } else { 0 };
            if effective_arguments.len() != expected_len {
                continue;
            }
        } else if has_enclosing && template.generic_param_count == 0 {
            effective_arguments.clear();
            effective_arguments.extend_from_slice(&active_spec_args[..enclosing_count]);
        } else {
            continue;
        }
        if let Some(target) = prepared.specialize(template, None, effective_arguments, &[]) {
            *encoded = prepared_source::side_table::encode_spec_callable(target);
        }
    }

    if matches!(
        resolved.intrinsic(callee_symbol_id),
        Some(
            symbol_resolved_trees::side_table::IntrinsicDeclaration::CodeLayout
                | symbol_resolved_trees::side_table::IntrinsicDeclaration::Address
        )
    ) && call_type_arguments.len() == 1
    {
        let target_spec = prepared_source::side_table::decode_spec_callable(call_type_arguments[0])
            .or_else(|| {
                let symbol =
                    prepared_source::side_table::decode_spec_symbol(call_type_arguments[0])?;
                let template = index.machine_by_symbol(symbol)?;
                if template.is_bodyless || template.generic_param_count != 0 {
                    return None;
                }
                prepared.specialize(template, None, &[], &[])
            });
        if let Some(target_spec) = target_spec {
            prepared.record_closed_call(
                caller_spec,
                local_index,
                PreparedCallTarget::Machine {
                    spec_id: target_spec,
                },
            );
            return Some(());
        }
    }

    if let Some(default) = inherited {
        let template = direct_template;
        let application = typed.type_pool.row(default.trait_application);
        if let (Some(template), Some(application)) = (template, application)
            && matches!(template.body_source, MachineBodySource::TraitDefault { .. })
            && prepared_source::side_table::decode_conformance_method_symbol(callee_symbol_id)
                == Some((default.conformance_symbol, default.member_index as usize))
            && template.generic_param_count
                == application.data_third as usize + call_type_arguments.len()
        {
            let captured = typed
                .type_pool
                .arguments_slice(application.data_second, application.data_third);
            call_type_arguments.splice(
                0..0,
                captured.iter().map(|&raw| {
                    TypeId::new(raw).map_or(NONE_SENTINEL, |ty| {
                        substitute_type_id(ty, typed, active_spec_args)
                    })
                }),
            );
        } else {
            let (span_start, span_end) = expression_span_bounds(syntax, expression);
            prepared.write()?.record_refusal(PrepareRefusal {
                kind: PrepareRefusalKind::ConformanceMismatch,
                span_start,
                span_end,
                related_symbol_id: default.conformance_symbol,
                specialization: Some(caller_spec),
            });
            return Some(());
        }
    }
    // A trait call with an explicit witness (Trait::method::<I>)
    // selects a member of I. The witness is consumed by dispatch,
    // before applying the remaining arguments to the member itself.
    let traits = ResolvedTraits {
        syntax,
        dense_index,
        resolved,
        declarations: index,
    };
    let witness = if inherited.is_none()
        && !explicit_static_arguments.is_empty()
        && explicit_static_arguments.len() == call_type_arguments.len()
    {
        typed.trait_method(global_slot).and_then(|method| {
            let argument = *call_type_arguments.first()?;
            let implementation = prepared_source::side_table::decode_spec_symbol(argument)
                .or_else(|| {
                    let descriptor = typed.type_pool.row(TypeId::new(argument)?)?;
                    (descriptor.kind == TypeKind::Data).then_some(descriptor.data_first)
                })?;
            let symbol = symbol_resolved_trees::side_table::SymbolId::new(implementation)?;
            let implemented = resolved.conformance_trait(symbol)?;
            if !traits.satisfies(implemented.raw(), method.trait_symbol) {
                return None;
            }
            let definition = traits.definition(method.trait_symbol)?;
            let signature = *syntax
                .items
                .state_signatures(definition.machines)
                .get(method.signature_index as usize)?;
            let member_name = syntax.items.state_signature(signature).name.as_str(syntax);
            let (template, _) =
                index.find_conformance_method_for_argument(syntax, typed, argument, member_name)?;
            Some(template)
        })
    } else {
        None
    };
    let explicit_static_arguments = if witness.is_some() {
        call_type_arguments.remove(0);
        &explicit_static_arguments[1..]
    } else {
        explicit_static_arguments
    };

    let mut direct_or_conformance_template = witness.or(direct_template).or_else(|| {
        if !call.receiver.is_valid() {
            return None;
        }
        let receiver_specialized_type = dense_index
            .expression_slot(call.receiver)
            .and_then(|slot| typed.expression_type(slot))
            .map(|raw_type| substitute_type_id(raw_type, typed, active_spec_args))
            .unwrap_or(NONE_SENTINEL);
        let method_name = call.target.as_str(syntax);
        index.find_conformance_method(syntax, receiver_specialized_type, method_name)
    });

    // Inside a copied trait default or its nested helper, a bare call to a sibling
    // trait requirement (e.g. `next(7u64)`) dispatches to the owning conformance.
    if direct_or_conformance_template.is_none()
        && caller_conformance_owner != 0
        && !call.receiver.is_valid()
    {
        let bare_name = if !call.target.as_str(syntax).is_empty() {
            Some(call.target.as_str(syntax))
        } else if call.callee.is_valid()
            && let ExpressionNode::Name { members, .. } = syntax.expressions.expression(call.callee)
            && let [single] = syntax.expressions.identifier_path_members(*members)
        {
            Some(single.as_str(syntax))
        } else {
            None
        };
        if let Some(method_name) = bare_name
            && let Some(encoded_owner) =
                prepared_source::side_table::encode_spec_symbol(caller_conformance_owner)
            && let Some((sibling_tmpl, _)) = index.find_conformance_method_for_argument(
                syntax,
                typed,
                encoded_owner,
                method_name,
            )
        {
            if sibling_tmpl.generic_param_count > 0
                && call_type_arguments.is_empty()
                && active_spec_args.len() >= sibling_tmpl.generic_param_count
            {
                call_type_arguments
                    .extend_from_slice(&active_spec_args[..sibling_tmpl.generic_param_count]);
            }
            direct_or_conformance_template = Some(sibling_tmpl);
        }
    }

    // Resolve static calls on a named conformance (`TraversalCode::traverse::<quiet>`)
    // or on a `const` generic trait parameter (`Implementation::read()`,
    // `Implementation::value::<7>(7)`) to their concrete conformance member template.
    if direct_or_conformance_template.is_none() {
        let static_qualifier: Option<(&str, &str)> = if call.receiver.is_valid()
            && call.target_is_static
            && let ExpressionNode::Name { members, .. } =
                syntax.expressions.expression(call.receiver)
            && let Some(recv_ident) = syntax.expressions.identifier_path_members(*members).last()
        {
            Some((recv_ident.as_str(syntax), call.target.as_str(syntax)))
        } else if call.callee.is_valid()
            && let ExpressionNode::Name { members, .. } = syntax.expressions.expression(call.callee)
        {
            let idents = syntax.expressions.identifier_path_members(*members);
            if idents.len() >= 2 {
                Some((
                    idents[idents.len() - 2].as_str(syntax),
                    idents[idents.len() - 1].as_str(syntax),
                ))
            } else {
                None
            }
        } else {
            None
        };
        if let Some((qualifier, method_name)) = static_qualifier {
            let binder = caller_type_params
                .iter()
                .enumerate()
                .find(|(_, parameter)| parameter.name.as_str(syntax) == qualifier);
            if let Some((param_idx, caller_param)) = binder
                && let Some(&raw_tag) = active_spec_args.get(param_idx)
                && let Some((template, conf_item)) =
                    index.find_conformance_method_for_argument(syntax, typed, raw_tag, method_name)
            {
                // Match conformance header type/const parameters from the caller's
                // `const Implementation: Trait<Args...>` constraint against
                // `Conformance<Params...> satisfies Trait<TraitArgs...>`.
                effective_arguments.clear();
                if let Item::Conformance(conformance) = syntax.items.item(conf_item) {
                    let conf_tparams = syntax.items.type_parameters(conformance.type_parameters);
                    if !conf_tparams.is_empty()
                        && let Some(tag_ty) = TypeId::new(raw_tag)
                        && let Some(tag_row) = typed.type_pool.row(tag_ty)
                        && tag_row.kind == TypeKind::GenericInstance
                    {
                        let applied = typed
                            .type_pool
                            .arguments_slice(tag_row.data_second, tag_row.data_third);
                        if applied.len() == conf_tparams.len() {
                            // Only accept pre-applied conformance arguments when every
                            // parameter is already closed. When an outer generic
                            // forwards an open expression such as `Selected<Base + 4>`
                            // or `Selected<([Base, Base + 4])>`, Stage 03 leaves the
                            // operand's raw `TypeId` on the `GenericInstance`; copying
                            // it here leaks a type index as a constant value instead of
                            // matching against the specialized trait arguments below.
                            let all_closed =
                                conf_tparams
                                    .iter()
                                    .zip(applied.iter())
                                    .all(|(conf_tp, &arg)| match conf_tp.kind {
                                        TypeParameterKind::Const { .. }
                                        | TypeParameterKind::Value { .. } => {
                                            prepared_source::side_table::decode_spec_const_value(
                                                arg,
                                            )
                                            .is_some()
                                                || TypeId::new(arg)
                                                    .and_then(|ty| typed.type_pool.row(ty))
                                                    .is_some_and(|row| {
                                                        row.kind == TypeKind::ConstInteger
                                                            || closed_implementation_argument(
                                                                indexed,
                                                                conf_tparams,
                                                                applied,
                                                                conf_tp,
                                                                arg,
                                                            )
                                                            .is_some()
                                                    })
                                        }
                                        TypeParameterKind::Type => TypeId::new(arg)
                                            .and_then(|ty| typed.type_pool.row(ty))
                                            .is_some_and(|row| row.kind != TypeKind::GenericParam),
                                        TypeParameterKind::Implementation
                                        | TypeParameterKind::Proof { .. }
                                        | TypeParameterKind::Machine { .. }
                                        | TypeParameterKind::Proposition { .. }
                                        | TypeParameterKind::SomeType => true,
                                    });
                            if all_closed {
                                effective_arguments.extend_from_slice(applied);
                            }
                        }
                    }
                    if !conf_tparams.is_empty() && effective_arguments.is_empty() {
                        let conf_trait_arguments = syntax
                            .type_references
                            .type_reference_handles(conformance.trait_arguments);
                        let parameter_trait_arguments: &[TypeReferenceHandle] =
                            match caller_param.kind {
                                TypeParameterKind::Const { type_reference }
                                    if type_reference.is_valid() =>
                                {
                                    match syntax.type_references.type_reference(type_reference) {
                                        TypeReferenceNode::Generic { arguments, .. } => syntax
                                            .type_references
                                            .type_reference_handles(*arguments),
                                        TypeReferenceNode::Reference { .. }
                                        | TypeReferenceNode::Constrained { .. }
                                        | TypeReferenceNode::FixedArray { .. }
                                        | TypeReferenceNode::Slice { .. }
                                        | TypeReferenceNode::StaticSelection(_)
                                        | TypeReferenceNode::ConstructorCarrier(_)
                                        | TypeReferenceNode::Callable { .. }
                                        | TypeReferenceNode::ConstExpression(_)
                                        | TypeReferenceNode::Named(_)
                                        | TypeReferenceNode::SomeOpening(_)
                                        | TypeReferenceNode::Unit => &[],
                                    }
                                }
                                TypeParameterKind::Type
                                | TypeParameterKind::Implementation
                                | TypeParameterKind::Const { .. }
                                | TypeParameterKind::Value { .. }
                                | TypeParameterKind::Proof { .. }
                                | TypeParameterKind::Machine { .. }
                                | TypeParameterKind::Proposition { .. }
                                | TypeParameterKind::SomeType => &[],
                            };
                        for conf_tp in conf_tparams {
                            let conf_tp_name = conf_tp.name.as_str(syntax);
                            let matched_argument = conf_trait_arguments
                                            .iter()
                                            .zip(parameter_trait_arguments.iter())
                                            .find_map(|(&c_arg, &p_arg)| {
                                                let concrete_parameter_argument = match syntax
                                                    .type_references
                                                    .type_reference(p_arg)
                                                {
                                                    TypeReferenceNode::Named(ident) => {
                                                        let p_name = ident.as_str(syntax);
                                                        caller_type_params
                                                            .iter()
                                                            .position(|tp| {
                                                                tp.name.as_str(syntax) == p_name
                                                            })
                                                            .and_then(|param_index| {
                                                                active_spec_args.get(param_index)
                                                            })
                                                            .copied()
                                                            .or_else(|| {
                                                                let const_val = index
                                                                    .catalog()
                                                                    .consts
                                                                    .iter()
                                                                    .find_map(|record| {
                                                                        let Item::Const(constant_item) =
                                                                            syntax.items.item(record.item)
                                                                        else {
                                                                            return None;
                                                                        };
                                                                        if constant_item.name.as_str(syntax)
                                                                            != p_name
                                                                        {
                                                                            return None;
                                                                        }
                                                                        prepared.symbol_const_value(
                                                                            record.symbol_id,
                                                                        )
                                                                    })?;
                                                                let cid = prepared.scalar(const_val)?;
                                                                Some(
                                                                    prepared_source::side_table::encode_spec_const_value(
                                                                        cid,
                                                                    ),
                                                                )
                                                            })
                                                    }
                                                    TypeReferenceNode::Reference { .. } | TypeReferenceNode::Constrained { .. } | TypeReferenceNode::FixedArray { .. } | TypeReferenceNode::Slice { .. } | TypeReferenceNode::Generic { .. } | TypeReferenceNode::StaticSelection(_) | TypeReferenceNode::ConstructorCarrier(_) | TypeReferenceNode::Callable { .. } | TypeReferenceNode::ConstExpression(_) | TypeReferenceNode::SomeOpening(_) | TypeReferenceNode::Unit => None,
                                                }
                                                .or_else(|| {
                                                    dense_index
                                                        .type_reference_slot(p_arg)
                                                        .and_then(|slot| {
                                                            typed.type_reference_type(slot)
                                                        })
                                                        .map(|raw_ty| {
                                                            substitute_type_id(
                                                                raw_ty,
                                                                typed,
                                                                active_spec_args,
                                                            )
                                                        })
                                                        .filter(|&ty| ty != NONE_SENTINEL)
                                                })?;
                                                match_conformance_trait_arg_pattern(
                                                    syntax,
                                                    typed,
                                                    c_arg,
                                                    concrete_parameter_argument,
                                                    conf_tp_name,
                                                )
                                            });
                            if let Some(arg_val) = matched_argument {
                                effective_arguments.push(arg_val);
                            }
                        }
                    }
                }
                if !effective_arguments.is_empty() {
                    effective_arguments.extend_from_slice(call_type_arguments);
                    std::mem::swap(call_type_arguments, effective_arguments);
                }
                direct_or_conformance_template = Some(template);
            } else if binder.is_none()
                && let Some((template, _)) =
                    index.find_conformance_method_by_name(syntax, qualifier, method_name)
            {
                direct_or_conformance_template = Some(template);
            }
        }
    }

    let mut receiver_type_arg_refs: &[TypeReferenceHandle] = &[];
    let receiver_static_arguments: &[StaticMachineArgument] = if call.receiver.is_valid()
        && call.target_is_static
        && direct_or_conformance_template.is_some_and(|template| {
            matches!(
                template.body_source,
                MachineBodySource::ConformanceMember { .. }
            )
        }) {
        match syntax.expressions.expression(call.receiver) {
            ExpressionNode::Name {
                application: Some(application),
                ..
            } => &application.arguments,
            ExpressionNode::TypeExpression(type_ref) => {
                match syntax.type_references.type_reference(*type_ref) {
                    TypeReferenceNode::Generic { arguments, .. } => {
                        receiver_type_arg_refs =
                            syntax.type_references.type_reference_handles(*arguments);
                        &[]
                    }
                    TypeReferenceNode::StaticSelection(selection) => selection
                        .application
                        .as_ref()
                        .map_or(&[], |application| &application.arguments),
                    TypeReferenceNode::Reference { .. }
                    | TypeReferenceNode::Constrained { .. }
                    | TypeReferenceNode::FixedArray { .. }
                    | TypeReferenceNode::Slice { .. }
                    | TypeReferenceNode::ConstructorCarrier(_)
                    | TypeReferenceNode::Callable { .. }
                    | TypeReferenceNode::ConstExpression(_)
                    | TypeReferenceNode::Named(_)
                    | TypeReferenceNode::SomeOpening(_)
                    | TypeReferenceNode::Unit => &[],
                }
            }
            ExpressionNode::Match(_)
            | ExpressionNode::Block(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Binary(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Cast(_)
            | ExpressionNode::Call(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Indexed(_)
            | ExpressionNode::Integer(_)
            | ExpressionNode::Membership(_)
            | ExpressionNode::Member(_)
            | ExpressionNode::Borrow(_)
            | ExpressionNode::Name { .. }
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::ZeroValue(_) => &[],
        }
    } else {
        &[]
    };
    if !receiver_static_arguments.is_empty() || !receiver_type_arg_refs.is_empty() {
        effective_arguments.clear();
        if !receiver_static_arguments.is_empty() {
            collect_static_call_args(
                indexed,
                prepared,
                StaticCallArguments {
                    arguments: receiver_static_arguments,
                    call_slot: None,
                },
                specialization_scope,
                effective_arguments,
            )?;
        } else {
            for &arg_ref in receiver_type_arg_refs {
                let encoded = if let TypeReferenceNode::Named(ident) =
                    syntax.type_references.type_reference(arg_ref)
                {
                    caller_type_params
                        .iter()
                        .position(|tp| tp.name.as_str(syntax) == ident.as_str(syntax))
                        .and_then(|param_idx| active_spec_args.get(param_idx).copied())
                } else {
                    None
                }
                .or_else(|| {
                    let slot = dense_index.type_reference_slot(arg_ref)?;
                    let raw_ty = typed.type_reference_type(slot)?;
                    let substituted = substitute_type_id(raw_ty, typed, active_spec_args);
                    if substituted == NONE_SENTINEL {
                        return None;
                    }
                    if let Some(ty) = TypeId::new(substituted)
                        && let Some(const_u64) = typed.type_pool.const_u64_value(ty)
                    {
                        let cid = prepared.scalar(PreparedConstValue::Uint(const_u64))?;
                        return Some(encode_spec_const_value(cid));
                    }
                    Some(substituted)
                });
                if let Some(encoded) = encoded {
                    effective_arguments.push(encoded);
                }
            }
        }
        if !effective_arguments.is_empty() {
            effective_arguments.extend_from_slice(call_type_arguments);
            std::mem::swap(call_type_arguments, effective_arguments);
        }
    }

    if let Some(callee_template) = direct_or_conformance_template {
        let callee_machine = index.machine_syntax(syntax, callee_template);
        let enclosing_method = if callee_template.is_nested
            && matches!(callee_template.body_source, MachineBodySource::RootItem(_))
        {
            match template_record.body_source {
                MachineBodySource::TraitDefault { .. }
                | MachineBodySource::ConformanceMember { .. } => Some(caller_spec),
                MachineBodySource::RootItem(_) | MachineBodySource::MathematicalEquation { .. } => {
                    spec_header.enclosing_method
                }
            }
        } else {
            None
        };
        if let Some(callee_machine) = callee_machine
            && let Some((refusal_kind, detail)) = validate_call_static_binder_contracts(
                indexed,
                prepared,
                caller_type_params,
                active_spec_args,
                callee_machine,
                callee_symbol_id,
                explicit_static_arguments,
            )
            .map(|kind| (kind, None))
            .or_else(|| {
                let detail = validate_applied_conformance_const_arguments(
                    indexed,
                    prepared,
                    callee_machine,
                    explicit_static_arguments,
                    call_type_arguments,
                    spec_const_env,
                    spec_header.declaration_symbol_id,
                )?;
                Some((PrepareRefusalKind::ConformanceMismatch, Some(detail)))
            })
        {
            let (span_start, span_end) = expression_span_bounds(syntax, expression);
            let refusal = PrepareRefusal {
                kind: refusal_kind,
                span_start,
                span_end,
                related_symbol_id: callee_symbol_id,
                specialization: Some(caller_spec),
            };
            if let Some(detail) = detail {
                prepared.write()?.record_detailed_refusal(refusal, detail);
            } else {
                prepared.write()?.record_refusal(refusal);
            }
            return Some(());
        }
        let visitors = &mut scratch.visitors;
        visitors.clear();
        if callee_machine.is_some()
            && !seed_reflection_visitor_specializations(
                indexed,
                callee_symbol_id,
                global_slot,
                call_type_arguments.first().copied(),
                explicit_static_arguments,
                prepared,
                visitors,
            )
        {
            visitors.clear();
        }
        if matches!(
            callee_template.body_source,
            MachineBodySource::ConformanceMember { .. }
        ) {
            prepared.check_conformance();
        }
        let is_layout_private_field_slot_intrinsic = callee_template.generic_param_count == 0
            && explicit_static_arguments.len() == 1
            && callee_machine.is_some_and(|machine| {
                machine.name.as_str(syntax) == "layout_plan_place_private_field"
            });
        if callee_template.is_bodyless {
            prepared.record_closed_call(
                caller_spec,
                local_index,
                PreparedCallTarget::Boundary {
                    application_id: callee_symbol_id,
                },
            );
        } else if is_layout_private_field_slot_intrinsic {
            if let Some(callee_spec_id) = prepared.specialize(callee_template, None, &[], &[]) {
                prepared.record_closed_call(
                    caller_spec,
                    local_index,
                    PreparedCallTarget::Machine {
                        spec_id: callee_spec_id,
                    },
                );
            }
        } else if callee_template.generic_param_count != call_type_arguments.len() {
            let argument_handles = syntax.expressions.expression_handles(call.arguments);
            let can_infer_all =
                explicit_static_arguments.is_empty() && call_type_arguments.is_empty();
            let can_infer_trailing = call_type_arguments.len()
                < callee_template.generic_param_count
                && call_type_arguments.len() == explicit_static_arguments.len()
                && (!argument_handles.is_empty()
                    || (call_type_arguments.len()..callee_template.generic_param_count).all(
                        |param_index| {
                            typed
                                .applied_call_argument(global_slot, param_index as u32)
                                .is_some()
                        },
                    ));
            let requires_inferred_trailing = if !can_infer_all
                && !can_infer_trailing
                && call_type_arguments.len() < callee_template.generic_param_count
                && call_type_arguments.len() == explicit_static_arguments.len()
                && let Some(callee) = callee_machine
            {
                let explicit_count = call_type_arguments.len();
                let callee_parameters = syntax.items.type_parameters(callee.type_parameters);
                let mut all_ok = true;
                for param_index in call_type_arguments.len()..callee_template.generic_param_count {
                    let Some(param_name) = callee_parameters
                        .get(param_index)
                        .map(|param| param.name.as_str(syntax))
                    else {
                        all_ok = false;
                        break;
                    };
                    if let Some(inferred) = infer_generic_argument_from_requires_equations(
                        syntax,
                        typed,
                        prepared,
                        callee,
                        param_name,
                        call_type_arguments,
                        &mut scratch.equations,
                    ) {
                        let inferred = named_const_index(typed, prepared, inferred)
                            .map(encode_spec_const_value)
                            .unwrap_or(inferred);
                        call_type_arguments.push(inferred);
                    } else {
                        all_ok = false;
                        break;
                    }
                }
                if !all_ok {
                    call_type_arguments.truncate(explicit_count);
                }
                all_ok
            } else {
                false
            };
            if requires_inferred_trailing {
                effective_arguments.clear();
                if callee_template.enclosing_generic_param_count > 0
                    && active_spec_args.len() >= callee_template.enclosing_generic_param_count
                {
                    effective_arguments.extend_from_slice(
                        &active_spec_args[..callee_template.enclosing_generic_param_count],
                    );
                }
                effective_arguments.extend_from_slice(call_type_arguments);
                if let Some(callee_spec_id) =
                    prepared.specialize(callee_template, enclosing_method, effective_arguments, &[])
                {
                    prepared.record_closed_call(
                        caller_spec,
                        local_index,
                        PreparedCallTarget::Machine {
                            spec_id: callee_spec_id,
                        },
                    );
                }
            } else if can_infer_all || can_infer_trailing {
                // Generic call with inferred static arguments (all omitted, or trailing
                // type parameters inferred from value operands such as
                // `inspect_record_fields::<Subject, describe>(once(@mutable counts))` or
                // `visit_runtime_fields::<T, Visitor>(@value, @mutable ctx)`).
                let start_parameter = call_type_arguments.len();
                call_arg_refs.clear();
                call_arg_refs.resize(
                    callee_template.enclosing_generic_param_count + start_parameter,
                    0,
                );
                let mut has_inferred_ref = false;
                for param_index in start_parameter..callee_template.generic_param_count {
                    let stage3_secrecy_arg = typed
                        .applied_call_argument(global_slot, param_index as u32)
                        .and_then(|applied_ty| {
                            let row = typed.type_pool.row(applied_ty)?;
                            if row.kind == TypeKind::Data
                                && let Some((owner, _)) = SymbolId::new(row.data_first)
                                    .and_then(|sym| resolved.variant_owner(sym))
                                && resolved.intrinsic(owner.raw())
                                    == Some(
                                        symbol_resolved_trees::side_table::IntrinsicDeclaration::Secrecy,
                                    )
                            {
                                return prepared_source::side_table::encode_spec_symbol(
                                    row.data_first,
                                );
                            }
                            if row.kind == TypeKind::GenericParam
                                && let Some(pos) = caller_type_params.iter().position(|param| {
                                    resolved
                                        .parameter_symbol(param.name.source_span())
                                        .is_some_and(|sym| sym.raw() == row.data_first)
                                })
                                && let Some(&mapped) = active_spec_args.get(pos)
                            {
                                if let Some(sym_id) =
                                    prepared_source::side_table::decode_spec_symbol(mapped)
                                    && let Some((owner, _)) = SymbolId::new(sym_id)
                                        .and_then(|sym| resolved.variant_owner(sym))
                                    && resolved.intrinsic(owner.raw())
                                        == Some(
                                            symbol_resolved_trees::side_table::IntrinsicDeclaration::Secrecy,
                                        )
                                {
                                    return Some(mapped);
                                }
                                if let Some(mapped_row) =
                                    TypeId::new(mapped).and_then(|ty| typed.type_pool.row(ty))
                                    && mapped_row.kind == TypeKind::Data
                                    && let Some((owner, _)) = SymbolId::new(mapped_row.data_first)
                                        .and_then(|sym| resolved.variant_owner(sym))
                                    && resolved.intrinsic(owner.raw())
                                        == Some(
                                            symbol_resolved_trees::side_table::IntrinsicDeclaration::Secrecy,
                                        )
                                {
                                    return prepared_source::side_table::encode_spec_symbol(
                                        mapped_row.data_first,
                                    );
                                }
                            }
                            None
                        });
                    let inferred = stage3_secrecy_arg
                        .or_else(|| {
                            callee_machine.and_then(|callee| {
                                infer_domain_const_index_from_call(
                                    syntax,
                                    dense_index,
                                    resolved,
                                    typed,
                                    index,
                                    prepared,
                                    machine,
                                    callee,
                                    param_index,
                                    argument_handles,
                                )
                            })
                        })
                        .or_else(|| {
                            callee_machine.and_then(|callee| {
                                infer_generic_argument_from_call(
                                    syntax,
                                    dense_index,
                                    typed,
                                    prepared,
                                    callee,
                                    param_index,
                                    argument_handles,
                                    active_spec_args,
                                    call_type_arguments,
                                    &mut scratch.equations,
                                )
                            })
                        })
                        .or_else(|| {
                            typed
                                .applied_call_argument(global_slot, param_index as u32)
                                .map(|applied_ty| {
                                    substitute_type_id_with_params(
                                        applied_ty,
                                        Some(resolved),
                                        typed,
                                        caller_type_params,
                                        active_spec_args,
                                        Some(&mut scratch.compound_types),
                                    )
                                })
                                .filter(|&ty| ty != NONE_SENTINEL)
                        })
                        .or_else(|| {
                            argument_handles
                                .get(param_index)
                                .or_else(|| argument_handles.last())
                                .and_then(|&arg_expr| dense_index.expression_slot(arg_expr))
                                .and_then(|slot| typed.expression_type(slot))
                                .map(|raw_ty| substitute_type_id(raw_ty, typed, active_spec_args))
                                .filter(|&ty| ty != NONE_SENTINEL)
                        })
                        .unwrap_or(1);
                    let inferred = named_const_index(typed, prepared, inferred)
                        .map(encode_spec_const_value)
                        .unwrap_or(inferred);
                    call_type_arguments.push(inferred);
                    let packed_ref = callee_machine
                        .and_then(|callee| {
                            let tparam = syntax
                                .items
                                .type_parameters(callee.type_parameters)
                                .get(param_index)?;
                            if !matches!(tparam.kind, TypeParameterKind::Type) {
                                return None;
                            }
                            let tp_name = tparam.name.as_str(syntax);
                            let first_state = *syntax.items.state_handles(callee.states).first()?;
                            let formals = syntax
                                .items
                                .state_parameters(syntax.items.state(first_state).parameters);
                            for (&formal_h, &arg_expr) in
                                formals.iter().zip(argument_handles.iter())
                            {
                                let formal = syntax.items.state_parameter(formal_h);
                                if formal.type_reference.is_valid()
                                    && matches!(
                                        syntax
                                            .type_references
                                            .type_reference(formal.type_reference),
                                        TypeReferenceNode::Named(id)
                                            if id.as_str(syntax) == tp_name
                                    )
                                    && let Some(arg_ref) = expression_declared_type_ref(
                                        syntax,
                                        dense_index,
                                        resolved,
                                        typed,
                                        index,
                                        machine,
                                        arg_expr,
                                    )
                                    && prep_type_reference_has_constrained_descendant_indexed(
                                        syntax,
                                        Some(index),
                                        arg_ref,
                                    )
                                {
                                    return Some(pack_type_reference_handle(arg_ref));
                                }
                            }
                            None
                        })
                        .unwrap_or(0);
                    if packed_ref != 0 {
                        has_inferred_ref = true;
                    }
                    call_arg_refs.push(packed_ref);
                }
                effective_arguments.clear();
                if callee_template.enclosing_generic_param_count > 0
                    && active_spec_args.len() >= callee_template.enclosing_generic_param_count
                {
                    effective_arguments.extend_from_slice(
                        &active_spec_args[..callee_template.enclosing_generic_param_count],
                    );
                }
                effective_arguments.extend_from_slice(call_type_arguments);
                let argument_refs_slice =
                    if has_inferred_ref && call_arg_refs.len() == effective_arguments.len() {
                        call_arg_refs.as_slice()
                    } else {
                        &[]
                    };
                if let Some(callee_spec_id) = prepared.specialize(
                    callee_template,
                    None,
                    effective_arguments,
                    argument_refs_slice,
                ) {
                    prepared.record_closed_call(
                        caller_spec,
                        local_index,
                        PreparedCallTarget::Machine {
                            spec_id: callee_spec_id,
                        },
                    );
                }
            } else if !call_type_arguments.is_empty()
                && let Some(callee_m) = callee_machine
                && {
                    let callee_tparams = syntax.items.type_parameters(callee_m.type_parameters);
                    call_type_arguments.len() < callee_tparams.len()
                        && callee_tparams[call_type_arguments.len()..]
                            .iter()
                            .all(|param| matches!(param.kind, TypeParameterKind::Const { .. }))
                        && !callee_m.contracts.is_empty()
                }
            {
                // A call like `size::<bool>()` omitted a trailing const index whose
                // `requires` type-equation (`T == First::<N> || T == Second::<N>`)
                // did not match `T`. Supply a sentinel `0u64` so Stage 05/06 lowers
                // the `requires` predicate and emits the exact contract refusal.
                let callee_tparams_len =
                    syntax.items.type_parameters(callee_m.type_parameters).len();
                let zero_id = prepared.scalar(PreparedConstValue::Uint(0))?;
                let zero_argument = encode_spec_const_value(zero_id);
                while call_type_arguments.len() < callee_tparams_len {
                    call_type_arguments.push(zero_argument);
                }
                effective_arguments.clear();
                if callee_template.enclosing_generic_param_count > 0
                    && active_spec_args.len() >= callee_template.enclosing_generic_param_count
                {
                    effective_arguments.extend_from_slice(
                        &active_spec_args[..callee_template.enclosing_generic_param_count],
                    );
                }
                effective_arguments.extend_from_slice(call_type_arguments);
                if let Some(callee_spec_id) =
                    prepared.specialize(callee_template, None, effective_arguments, &[])
                {
                    prepared.record_closed_call(
                        caller_spec,
                        local_index,
                        PreparedCallTarget::Machine {
                            spec_id: callee_spec_id,
                        },
                    );
                }
            } else {
                let (span_start, span_end) = expression_span_bounds(syntax, expression);
                prepared.write()?.record_refusal(PrepareRefusal {
                    kind: PrepareRefusalKind::StaticArityMismatch,
                    span_start,
                    span_end,
                    related_symbol_id: callee_symbol_id,
                    specialization: Some(caller_spec),
                });
            }
        } else {
            let callee_spec_arguments: &[u32] = if callee_template.enclosing_generic_param_count > 0
                && active_spec_args.len() >= callee_template.enclosing_generic_param_count
            {
                effective_arguments.clear();
                effective_arguments.extend_from_slice(
                    &active_spec_args[..callee_template.enclosing_generic_param_count],
                );
                effective_arguments.extend_from_slice(call_type_arguments);
                effective_arguments
            } else {
                call_type_arguments
            };
            call_arg_refs.clear();
            if !receiver_static_arguments.is_empty()
                || !receiver_type_arg_refs.is_empty()
                || !explicit_static_arguments.is_empty()
            {
                let caller_arg_refs = prepared.specialization_type_arg_refs(caller_spec);
                call_arg_refs.resize(callee_template.enclosing_generic_param_count, 0);
                let mut has_any_ref = false;
                for &arg_ref in receiver_type_arg_refs {
                    let packed = if arg_ref.is_valid()
                        && prep_type_reference_has_constrained_descendant_indexed(
                            syntax,
                            Some(index),
                            arg_ref,
                        ) {
                        pack_type_reference_handle(arg_ref)
                    } else if let TypeReferenceNode::Named(single) =
                        syntax.type_references.type_reference(arg_ref)
                        && let Some(param_position) = effective_caller_type_parameters
                            .iter()
                            .position(|tp| tp.name.as_str(syntax) == single.as_str(syntax))
                        && let Some(&forwarded) = caller_arg_refs.get(param_position)
                        && forwarded != 0
                    {
                        forwarded
                    } else {
                        0
                    };
                    if packed != 0 {
                        has_any_ref = true;
                    }
                    call_arg_refs.push(packed);
                }
                for arg in receiver_static_arguments
                    .iter()
                    .chain(explicit_static_arguments.iter())
                {
                    let packed = if arg.type_reference.is_valid()
                        && prep_type_reference_has_constrained_descendant_indexed(
                            syntax,
                            Some(index),
                            arg.type_reference,
                        ) {
                        pack_type_reference_handle(arg.type_reference)
                    } else if let [single] = arg.path.as_ref()
                        && arg.application.is_none()
                        && let Some(param_position) = effective_caller_type_parameters
                            .iter()
                            .position(|tp| tp.name.as_str(syntax) == single.as_str(syntax))
                        && let Some(&forwarded) = caller_arg_refs.get(param_position)
                        && forwarded != 0
                    {
                        forwarded
                    } else if !arg.type_reference.is_valid()
                        && let [single] = arg.path.as_ref()
                        && arg.application.is_none()
                        && let Some(alias_target) =
                            index.local_alias_targets(syntax, single).find(|&target| {
                                target.is_valid()
                                    && prep_type_reference_has_constrained_descendant_indexed(
                                        syntax,
                                        Some(index),
                                        target,
                                    )
                            })
                    {
                        pack_type_reference_handle(alias_target)
                    } else {
                        0
                    };
                    if packed != 0 {
                        has_any_ref = true;
                    }
                    call_arg_refs.push(packed);
                }
                if !has_any_ref {
                    call_arg_refs.clear();
                }
            }
            let argument_refs_slice = if call_arg_refs.len() == callee_spec_arguments.len() {
                call_arg_refs.as_slice()
            } else {
                &[]
            };
            if let Some(callee_spec_id) = prepared.specialize(
                callee_template,
                enclosing_method,
                callee_spec_arguments,
                argument_refs_slice,
            ) {
                prepared.record_closed_call(
                    caller_spec,
                    local_index,
                    PreparedCallTarget::Machine {
                        spec_id: callee_spec_id,
                    },
                );
            }
        }
        if !visitors.is_empty() {
            let table = prepared.write()?;
            if let Some(PreparedCallTarget::Machine { spec_id }) =
                table.closed_call_target(caller_spec, local_index)
            {
                table
                    .record_visitors
                    .extend(visitors.iter().copied().map(|visitor| (spec_id, visitor)));
            }
        }
    } else if let Some(binding) = prepared
        .provider_binding(callee_symbol_id, Some(caller_spec))
        .or_else(|| prepared.provider_binding(callee_symbol_id, None))
    {
        // If the bound provider resolves to a concrete machine template, ensure
        // its specialization is closed on the worklist as well.
        if binding.provider_symbol_id != callee_symbol_id
            && let Some(provider_template) = index.machine_by_symbol(binding.provider_symbol_id)
            && !provider_template.is_bodyless
        {
            let provider_conf_param_count = match provider_template.body_source {
                MachineBodySource::ConformanceMember {
                    conformance_item, ..
                } => match syntax.items.item(conformance_item) {
                    Item::Conformance(conformance) => syntax
                        .items
                        .type_parameters(conformance.type_parameters)
                        .len(),
                    Item::Const(_)
                    | Item::Data(_)
                    | Item::Domain(_)
                    | Item::Measure(_)
                    | Item::Package(_)
                    | Item::Use(_)
                    | Item::Machine(_)
                    | Item::Trait(_)
                    | Item::TypeAlias(_) => 0,
                },
                MachineBodySource::RootItem(_)
                | MachineBodySource::TraitDefault { .. }
                | MachineBodySource::MathematicalEquation { .. } => 0,
            };
            let provider_spec_arguments: Option<&[u32]> =
                if provider_template.generic_param_count == call_type_arguments.len() {
                    Some(call_type_arguments)
                } else if provider_template.generic_param_count == 0 {
                    Some(&[])
                } else if provider_conf_param_count > 0
                    && provider_template.generic_param_count
                        == provider_conf_param_count + call_type_arguments.len()
                    && active_spec_args.len() >= provider_conf_param_count
                {
                    effective_arguments.clear();
                    effective_arguments
                        .extend_from_slice(&active_spec_args[..provider_conf_param_count]);
                    effective_arguments.extend_from_slice(call_type_arguments);
                    Some(effective_arguments)
                } else {
                    None
                };
            if let Some(provider_spec_arguments) = provider_spec_arguments {
                prepared.specialize(provider_template, None, provider_spec_arguments, &[]);
            }
        }
        prepared.record_closed_call(
            caller_spec,
            local_index,
            PreparedCallTarget::Provider {
                binding_index: binding.binding_slot,
            },
        );
    } else {
        prepared.record_closed_call(
            caller_spec,
            local_index,
            PreparedCallTarget::Boundary {
                application_id: callee_symbol_id,
            },
        );
    }
    Some(())
}

fn close_name_application(
    inputs: IndexedPreparationInputs<'_>,
    prepared: &mut CallTable<'_>,
    caller: CallerSpecializationContext<'_>,
    site: CallExpressionSite,
    members: arena::HandleSpan<syntax_trees::identifier::Identifier>,
    app: &syntax_trees::expression::StaticSymbolApplication,
    scratch: &mut CloseScratch,
) -> Option<()> {
    let index = inputs.index;
    let caller_spec = caller.caller_spec;
    let spec_header = caller.spec_header;
    let CallExpressionSite {
        expression: _,
        global_slot,
        local_index,
        specialized_symbol,
    } = site;
    let syntax = inputs.syntax;
    let spec_const_env = &scratch.constants;
    let active_spec_args = &scratch.arguments;
    let call_type_arguments = &mut scratch.call_types;
    let effective_caller_type_parameters = &scratch.parameters;
    let template = if app.member.is_valid() {
        syntax
            .expressions
            .static_member(app.member)
            .and_then(|member| member.selected_members(syntax).last())
            .and_then(|member_ident| {
                let method_name = member_ident.as_str(syntax);
                let qualifier = syntax
                    .expressions
                    .identifier_path_members(members)
                    .last()?
                    .as_str(syntax);
                index
                    .find_conformance_method_by_name(syntax, qualifier, method_name)
                    .map(|(template, _)| template)
            })
    } else if specialized_symbol != NONE_SENTINEL {
        index.machine_by_symbol(specialized_symbol)
    } else {
        None
    };
    if let Some(template) = template
        && !template.is_bodyless
        && template.generic_param_count > 0
    {
        let specialization_scope = ActiveSpecializationScope {
            caller_type_params: effective_caller_type_parameters,
            active_spec_args,
            spec_const_env,
            owner_symbol_id: spec_header.declaration_symbol_id,
        };
        call_type_arguments.clear();
        collect_static_call_args(
            inputs,
            prepared,
            StaticCallArguments {
                arguments: &app.arguments,
                call_slot: Some(global_slot),
            },
            specialization_scope,
            call_type_arguments,
        )?;
        if call_type_arguments.len() == template.generic_param_count
            && let Some(target_spec_id) =
                prepared.specialize(template, None, call_type_arguments, &[])
        {
            prepared.record_closed_call(
                caller_spec,
                local_index,
                PreparedCallTarget::Machine {
                    spec_id: target_spec_id,
                },
            );
        }
    }
    Some(())
}

// A const binder may carry a named implementation, not a number.
// Preserve only an explicit, closed selection of the exact required schema.
// In particular, a different trait with an identically named method cannot
// supply the binder. Open expressions still need ordinary substitution.
fn closed_implementation_argument(
    inputs: IndexedPreparationInputs<'_>,
    parameters: &[TypeParameter],
    applied: &[u32],
    binder: &TypeParameter,
    argument: u32,
) -> Option<()> {
    let IndexedPreparationInputs {
        syntax,
        dense_index,
        typed,
        resolved,
        index,
    } = inputs;
    let TypeParameterKind::Const { type_reference } = binder.kind else {
        return None;
    };
    let row = typed.type_pool.row(TypeId::new(argument)?)?;
    if row.kind != TypeKind::Data {
        return None;
    }
    let selected = SymbolId::new(row.data_first)?;
    let implemented = resolved.conformance_trait(selected)?;
    let traits = ResolvedTraits {
        syntax,
        dense_index,
        resolved,
        declarations: index,
    };
    if traits.bound(binder)? != implemented.raw() || !traits.accepts(binder, implemented) {
        return None;
    }
    let item = index.roots_for_symbol(syntax, selected.raw()).next()?;
    let Item::Conformance(selection) = syntax.items.item(item) else {
        return None;
    };
    if !syntax
        .items
        .type_parameters(selection.type_parameters)
        .is_empty()
    {
        return None;
    }
    let required = match syntax.type_references.type_reference(type_reference) {
        TypeReferenceNode::Generic { arguments, .. } => {
            syntax.type_references.type_reference_handles(*arguments)
        }
        TypeReferenceNode::Named(_) => &[],
        TypeReferenceNode::Reference { .. }
        | TypeReferenceNode::Constrained { .. }
        | TypeReferenceNode::FixedArray { .. }
        | TypeReferenceNode::Slice { .. }
        | TypeReferenceNode::StaticSelection(_)
        | TypeReferenceNode::ConstructorCarrier(_)
        | TypeReferenceNode::Callable { .. }
        | TypeReferenceNode::ConstExpression(_)
        | TypeReferenceNode::SomeOpening(_)
        | TypeReferenceNode::Unit => return None,
    };
    let actual = syntax
        .type_references
        .type_reference_handles(selection.trait_arguments);
    if required.len() != actual.len() {
        return None;
    }
    for (&expected, &given) in required.iter().zip(actual) {
        let expected_ty = typed.type_reference_type(dense_index.type_reference_slot(expected)?)?;
        let given_ty = typed.type_reference_type(dense_index.type_reference_slot(given)?)?;
        let concrete = if typed.type_pool.kind(expected_ty)? == TypeKind::GenericParam {
            let formal = resolved.type_symbol(dense_index, expected)?;
            let ordinal = parameters
                .iter()
                .position(|p| resolved.parameter_symbol(p.name.source_span()) == Some(formal))?;
            *applied.get(ordinal)?
        } else {
            expected_ty.raw()
        };
        if concrete != given_ty.raw() {
            return None;
        }
    }
    Some(())
}

fn match_conformance_trait_arg_pattern(
    syntax: &SyntaxTrees,
    typed: &TypedSideTable,
    pattern: TypeReferenceHandle,
    concrete_raw: u32,
    target_param_name: &str,
) -> Option<u32> {
    match syntax.type_references.type_reference(pattern) {
        TypeReferenceNode::Named(ident) if ident.as_str(syntax) == target_param_name => {
            Some(concrete_raw)
        }
        TypeReferenceNode::Generic { arguments, .. } => {
            let concrete_type = TypeId::new(concrete_raw)?;
            let concrete_row = typed.type_pool.row(concrete_type)?;
            if concrete_row.kind != TypeKind::GenericInstance {
                return None;
            }
            let pattern_arguments = syntax.type_references.type_reference_handles(*arguments);
            let concrete_arguments = typed
                .type_pool
                .arguments_slice(concrete_row.data_second, concrete_row.data_third);
            for (&p_arg, &c_arg) in pattern_arguments.iter().zip(concrete_arguments.iter()) {
                if let Some(matched) = match_conformance_trait_arg_pattern(
                    syntax,
                    typed,
                    p_arg,
                    c_arg,
                    target_param_name,
                ) {
                    return Some(matched);
                }
            }
            None
        }
        TypeReferenceNode::Reference { referee, .. } => {
            let concrete_type = TypeId::new(concrete_raw)?;
            let concrete_row = typed.type_pool.row(concrete_type)?;
            if concrete_row.kind != TypeKind::Reference {
                return None;
            }
            match_conformance_trait_arg_pattern(
                syntax,
                typed,
                *referee,
                concrete_row.data_first,
                target_param_name,
            )
        }
        TypeReferenceNode::Slice { element_type }
        | TypeReferenceNode::FixedArray { element_type, .. } => {
            let concrete_type = TypeId::new(concrete_raw)?;
            let concrete_row = typed.type_pool.row(concrete_type)?;
            if !matches!(concrete_row.kind, TypeKind::Slice | TypeKind::Array) {
                return None;
            }
            match_conformance_trait_arg_pattern(
                syntax,
                typed,
                *element_type,
                concrete_row.data_first,
                target_param_name,
            )
        }
        TypeReferenceNode::Constrained { .. }
        | TypeReferenceNode::StaticSelection(_)
        | TypeReferenceNode::ConstructorCarrier(_)
        | TypeReferenceNode::Callable { .. }
        | TypeReferenceNode::ConstExpression(_)
        | TypeReferenceNode::Named(_)
        | TypeReferenceNode::SomeOpening(_)
        | TypeReferenceNode::Unit => None,
    }
}

fn pack_type_reference_handle(handle: TypeReferenceHandle) -> u64 {
    if !handle.is_valid() {
        return 0;
    }
    u64::from(handle.arena_index()) | (u64::from(handle.generation()) << 32)
}

fn prep_static_argument_has_constrained_descendant(
    syntax: &SyntaxTrees,
    index: Option<&DeclarationIndex>,
    argument: &syntax_trees::expression::StaticMachineArgument,
) -> bool {
    if argument.type_reference.is_valid()
        && prep_type_reference_has_constrained_descendant_indexed(
            syntax,
            index,
            argument.type_reference,
        )
    {
        return true;
    }
    let Some(application) = argument.application.as_deref() else {
        return false;
    };
    if application
        .arguments
        .iter()
        .any(|sub_arg| prep_static_argument_has_constrained_descendant(syntax, index, sub_arg))
    {
        return true;
    }
    application.member.is_valid()
        && syntax
            .expressions
            .static_member(application.member)
            .is_some_and(|member| {
                prep_static_argument_has_constrained_descendant(syntax, index, member)
            })
}

#[cfg(test)]
fn prep_type_reference_has_constrained_descendant(
    syntax: &SyntaxTrees,
    handle: TypeReferenceHandle,
) -> bool {
    prep_type_reference_has_constrained_descendant_depth(syntax, None, handle, 0)
}

fn prep_type_reference_has_constrained_descendant_indexed(
    syntax: &SyntaxTrees,
    index: Option<&DeclarationIndex>,
    handle: TypeReferenceHandle,
) -> bool {
    prep_type_reference_has_constrained_descendant_depth(syntax, index, handle, 0)
}

fn prep_type_reference_has_constrained_descendant_depth(
    syntax: &SyntaxTrees,
    index: Option<&DeclarationIndex>,
    handle: TypeReferenceHandle,
    depth: usize,
) -> bool {
    if !handle.is_valid() || depth >= 16 {
        return false;
    }
    match syntax.type_references.type_reference(handle) {
        TypeReferenceNode::Constrained { .. } => true,
        TypeReferenceNode::Named(ident) => {
            if let Some(index) = index {
                return index.local_alias_targets(syntax, ident).any(|target| {
                    target.is_valid()
                        && target != handle
                        && prep_type_reference_has_constrained_descendant_depth(
                            syntax,
                            Some(index),
                            target,
                            depth + 1,
                        )
                });
            }
            let source_id = ident.source_span().source_id;
            let name = ident.as_str(syntax);
            syntax.root_items().any(|item| {
                let syntax_trees::item::Item::TypeAlias(alias) = item else {
                    return false;
                };
                if !alias.type_parameters.is_empty()
                    || alias.name.source_span().source_id != source_id
                    || alias.name.as_str(syntax) != name
                {
                    return false;
                }
                let target = if alias.expansion.is_valid() {
                    alias.expansion
                } else {
                    alias.authored_expansion
                };
                target.is_valid()
                    && target != handle
                    && prep_type_reference_has_constrained_descendant_depth(
                        syntax,
                        None,
                        target,
                        depth + 1,
                    )
            })
        }
        TypeReferenceNode::Generic { arguments, .. } => syntax
            .type_references
            .type_reference_handles(*arguments)
            .iter()
            .any(|&arg| {
                prep_type_reference_has_constrained_descendant_depth(syntax, index, arg, depth + 1)
            }),
        TypeReferenceNode::Reference { referee, .. } => {
            prep_type_reference_has_constrained_descendant_depth(syntax, index, *referee, depth + 1)
        }
        TypeReferenceNode::Slice { element_type }
        | TypeReferenceNode::FixedArray { element_type, .. } => {
            prep_type_reference_has_constrained_descendant_depth(
                syntax,
                index,
                *element_type,
                depth + 1,
            )
        }
        TypeReferenceNode::StaticSelection(argument)
        | TypeReferenceNode::ConstructorCarrier(argument) => {
            prep_static_argument_has_constrained_descendant(syntax, index, argument)
        }
        TypeReferenceNode::Callable { signature } => {
            let signature = syntax.items.state_signature(*signature);
            syntax
                .items
                .state_parameters(signature.parameters)
                .iter()
                .any(|&param_handle| {
                    prep_type_reference_has_constrained_descendant_depth(
                        syntax,
                        index,
                        syntax.items.state_parameter(param_handle).type_reference,
                        depth + 1,
                    )
                })
                || prep_type_reference_has_constrained_descendant_depth(
                    syntax,
                    index,
                    signature.return_type,
                    depth + 1,
                )
        }
        TypeReferenceNode::ConstExpression(_)
        | TypeReferenceNode::SomeOpening(_)
        | TypeReferenceNode::Unit => false,
    }
}

#[test]
fn frozen_calls_require_exact_method_keys_and_defer_new_ids() {
    let mut table = PreparedSideTable::new();
    let owner = table
        .register_monomorphic_specialization(1, 0, false, 0, 0)
        .unwrap();
    let template = MachineTemplateRecord {
        symbol_id: 2,
        declaration_index: 1,
        is_nested: true,
        is_bodyless: false,
        generic_param_count: 2,
        enclosing_generic_param_count: 0,
        enclosing_type_params_start: 0,
        monomorphic_spec_id: None,
        body_source: MachineBodySource::RootItem(ItemHandle::default()),
    };
    let scalar = PreparedConstValue::Uint(7);
    let constant = table.push_const_value(scalar);
    let syntax = StaticSyntaxArgument::TypeReference(9);
    let encoded = table.syntax_argument(syntax).unwrap();
    let arguments = [encode_spec_const_value(constant), encoded];
    let references = [0, 11];
    let target = table
        .register_method_specialization(
            Some(owner),
            template.symbol_id,
            1,
            true,
            &arguments,
            &references,
            0,
            0,
        )
        .unwrap();
    let mut keys = FrozenKeys::default();
    keys.extend(&table);
    let mut frozen = CallTable::Frozen {
        table: &table,
        keys: &keys,
        blocked: false,
        target: None,
        conformance_check: false,
    };
    assert_eq!(frozen.scalar(scalar), Some(constant));
    assert_eq!(frozen.syntax_argument(syntax), Some(encoded));
    assert_eq!(
        frozen.specialize(template, Some(owner), &arguments, &references),
        Some(target)
    );
    assert!(matches!(frozen, CallTable::Frozen { blocked: false, .. }));
    assert_eq!(
        frozen.specialize(template, None, &arguments, &references),
        None
    );
    assert_eq!(
        frozen.specialize(template, Some(owner), &arguments, &[0, 12]),
        None
    );
    assert!(matches!(frozen, CallTable::Frozen { blocked: true, .. }));
    assert_eq!(table.specialization_count(), 2);
}

#[cfg(test)]
mod constrained_descendant_tests {
    use super::prep_type_reference_has_constrained_descendant;
    use arena::{Handle, HandleSpan};
    use syntax_trees::{
        SyntaxTrees,
        expression::{StaticMachineArgument, StaticSymbolApplication},
        identifier::Identifier,
        item::{StateParameterNode, StateSignature},
        types::TypeReferenceNode,
    };

    #[test]
    fn detects_constrained_descendants_inside_static_selections_and_callables() {
        let mut syntax = SyntaxTrees::default();
        let plain_u64 = syntax
            .type_references
            .insert_named(Identifier::generated("u64"));
        let constrained_u64 = syntax
            .type_references
            .insert_constrained(plain_u64, HandleSpan::default());

        let qualified_constrained = syntax.type_references.insert_unit();
        syntax.type_references.replace_type_reference(
            qualified_constrained,
            TypeReferenceNode::StaticSelection(std::sync::Arc::new(StaticMachineArgument {
                application: Some(std::sync::Arc::new(StaticSymbolApplication {
                    member: Handle::invalid(),
                    lifetime_arguments: std::sync::Arc::from([]),
                    arguments: std::sync::Arc::from([StaticMachineArgument {
                        type_reference: constrained_u64,
                        ..StaticMachineArgument::default()
                    }]),
                })),
                ..StaticMachineArgument::default()
            })),
        );
        let qualified_plain = syntax.type_references.insert_unit();
        syntax.type_references.replace_type_reference(
            qualified_plain,
            TypeReferenceNode::StaticSelection(std::sync::Arc::new(StaticMachineArgument {
                application: Some(std::sync::Arc::new(StaticSymbolApplication {
                    member: Handle::invalid(),
                    lifetime_arguments: std::sync::Arc::from([]),
                    arguments: std::sync::Arc::from([StaticMachineArgument {
                        type_reference: plain_u64,
                        ..StaticMachineArgument::default()
                    }]),
                })),
                ..StaticMachineArgument::default()
            })),
        );
        assert!(prep_type_reference_has_constrained_descendant(
            &syntax,
            qualified_constrained
        ));
        assert!(!prep_type_reference_has_constrained_descendant(
            &syntax,
            qualified_plain
        ));

        let parameter_handle = syntax
            .items
            .insert_state_parameter_node(StateParameterNode {
                name: Identifier::generated("value"),
                type_reference: constrained_u64,
                is_const: false,
                is_mutable: false,
                relevance: Default::default(),
            });
        let parameter_list = syntax.items.append_state_parameter_handle(parameter_handle);
        let callable_signature = syntax.items.insert_state_signature(&StateSignature {
            parameters: HandleSpan::from_parts(parameter_list, 1),
            return_type: plain_u64,
            ..StateSignature::default()
        });
        let callable_constrained = syntax.type_references.insert_unit();
        syntax.type_references.replace_type_reference(
            callable_constrained,
            TypeReferenceNode::Callable {
                signature: callable_signature,
            },
        );
        assert!(prep_type_reference_has_constrained_descendant(
            &syntax,
            callable_constrained
        ));
    }
}
