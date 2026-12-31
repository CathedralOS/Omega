// Lowers every planned machine, state, and specialization body directly from
// frozen `SyntaxTrees` and Stage 02â€“04 additive side-tables into `Body`
// without cloning the AST. We reuse one `BodyLoweringScratch` across all
// machines so slot tables and temporary handle buffers stay allocated across
// the pass, then post-process `qualified_arguments` (updating in place when
// every call shares one domain qualification, or cloning per distinct
// qualification tuple and retargeting matching call sites) and insert
// `Statement::Decompose` before common field moves.
//
// Scope boundary: this module translates syntax and side-table facts into
// Stage 05 `Body` IR; it does not optimize away runtime expressions or runtime
// boolean guards. Only semantically required constant sites and compile-time
// type-equality guards fold here so Stage 06 checks the unoptimized program.

#[path = "control/active_visitation.rs"]
mod active_visitation;
#[path = "control/binding_spans.rs"]
mod binding_spans;
mod body_context;
#[path = "control/borrowed_names.rs"]
mod borrowed_names;
#[path = "invocations/calls.rs"]
mod calls;
#[path = "values/casts.rs"]
mod casts;
#[path = "values/coercion.rs"]
mod coercion;
#[path = "values/collections.rs"]
mod collections;
#[path = "control/coverage.rs"]
mod coverage;
#[path = "values/domain_indices.rs"]
mod domain_indices;
#[path = "control/expressions.rs"]
mod expressions;
#[path = "generics_and_consts/generics_and_consts.rs"]
mod generics_and_consts;
#[path = "invocations/intrinsics.rs"]
mod intrinsics;
#[path = "values/literals.rs"]
mod literals;
#[path = "control/matching.rs"]
mod matching;
#[path = "invocations/observations.rs"]
mod observations;
#[path = "invocations/packages.rs"]
mod packages;
#[path = "control/rankings.rs"]
mod rankings;
#[path = "values/recasts.rs"]
mod recasts;
#[path = "control/statements.rs"]
mod statements;

use binding_spans::{record_statement_bindings, record_value_exits};
use body_context::BodyContext;
use borrowed_names::collect_borrowed_local_names;
use coercion::reference_lifetime_name;
use collections::{default_index_contract, element_value_type_for_record};
pub(super) use expressions::lower_binary_operator;
use expressions::{is_addressable_place_expression, is_place_expression};
use literals::{
    builtin_integer_bound_expression, float_value_from_integer_literal, integer_value_from_literal,
};
use matching::conjoin_optional_conditions;
use rankings::{lower_user_measure_ranking, ranking_distance};

use arena::{Handle, IdTable};
use language_core::sealed_intrinsics::CollectionPrimitive;
use prepared_source::side_table::{PreparedConstValue, SpecId};
use semantic_vocabulary::{
    CrashCause, IeeeFloatFormat, IeeeFloatValue, IntegerSign, IntegerType, IntegerValue, MachineId,
    PlaceId, Proposition, ScalarTerm, ScalarType, ValueId,
};
use syntax_trees::expression::{
    BinaryOperator, ExpressionHandle, ExpressionNode, MatchFieldAction, MatchPattern,
    MatchSubjectCapture, TableDestructurePattern, UnaryOperator,
};
use syntax_trees::item::CrashCause as SyntaxCrashCause;
use syntax_trees::statement::{
    StatementHandle, StatementNode, TransitionExit, TransitionGuardNode, TransitionTargetNode,
};
use terminal_check_tables::Checked;
use typed_trees::side_table::TypeId;

use super::context::{LoweredMachinePlan, MachineSource, ResolvedSideTableCall, SideTableContext};
use super::declarations::substitute_generic_param_type;
use crate::body::{
    ArmGuard, AssemblyGraphBlock, AssemblyGraphExit, AtomicAccess, AtomicOperation, Body,
    CallTarget, CaseSelector, CollectionContract, Expression, ExpressionKind, MatchOperand, Policy,
    RankRange, Ranking, Selector, Signature, Statement, StorageShape, Strict, Target, ValueType,
};
use crate::{SourceOrigin, Unserved};

use std::sync::Arc;

/// Source call-site `(machine, path, span)` captured during side-table body lowering.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableCallSite {
    pub machine: MachineId,
    pub path: Arc<str>,
    pub span: source_text::SourceSpan,
}

pub(super) fn constant_boolean_arm(
    syntax: &syntax_trees::SyntaxTrees,
    arms: &[syntax_trees::statement::DispatchArm],
    value: bool,
) -> Option<usize> {
    for (index, arm) in arms.iter().enumerate() {
        if arm.patterns.len() > 1 || !matches!(arm.guard, TransitionGuardNode::Always) {
            return None;
        }
        match arm.patterns.first().map(|pattern| pattern.pattern) {
            None | Some(MatchPattern::Wildcard) => return Some(index),
            Some(MatchPattern::Value(handle)) => {
                let ExpressionNode::Boolean(expected) = syntax.expressions.expression(handle)
                else {
                    return None;
                };
                if *expected == value {
                    return Some(index);
                }
            }
            _ => return None,
        }
    }
    None
}

pub(super) struct QualifiedCarrier {
    pub(super) base: semantic_vocabulary::StructuralTypeId,
    pub(super) scalar: ScalarType,
    pub(super) qualification: crate::body::Qualification,
    pub(super) id: semantic_vocabulary::StructuralTypeId,
}

impl QualifiedCarrier {
    pub(super) fn hash(&self) -> u64 {
        use std::hash::BuildHasher;
        arena::BuildIndexHasher.hash_one((self.base, self.scalar, self.qualification))
    }

    fn lookup_qualified_scalar_carrier_record(
        entries: &[Self],
        base: semantic_vocabulary::StructuralTypeId,
        scalar: ScalarType,
        qualification: crate::body::Qualification,
    ) -> Option<semantic_vocabulary::StructuralTypeId> {
        if qualification.is_none() {
            return Some(base);
        }
        let hash = Self {
            base,
            scalar,
            qualification,
            id: base,
        }
        .hash();
        let start = entries.partition_point(|entry| entry.hash() < hash);
        entries[start..]
            .iter()
            .take_while(|entry| entry.hash() == hash)
            .find(|entry| {
                entry.base == base && entry.scalar == scalar && entry.qualification == qualification
            })
            .map(|entry| entry.id)
    }
}

/// Telemetry from Stage 05's reset-and-reuse per-machine body lowering scratch buffers.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct SideTableScratchStats {
    pub machines_lowered: usize,
    pub read_only_completed: usize,
    pub deferred_count: usize,
    pub scratch_resets: usize,
    pub peak_slot_capacity: usize,
    pub peak_symbol_slot_capacity: usize,
    pub peak_name_slot_capacity: usize,
    pub peak_saved_subjects_capacity: usize,
    pub peak_statement_scratch_capacity: usize,
}

/// Reusable per-machine lowering scratch buffers kept hot in L1/L2 across machines
/// (`clear()` resets length to 0 while preserving allocated capacities).
#[derive(Default)]
pub(crate) struct BodyLoweringScratch {
    names: crate::MachineNames,
    pub(crate) scope: SlotScope,
    pub(crate) spec_type_args: Vec<u32>,
    pub(crate) saved_subjects: Vec<(Handle<MatchSubjectCapture>, Expression)>,
    pub(crate) ranking_subject_handles: Vec<ExpressionHandle>,
    pub(crate) ranking_view_arg_handles: Vec<ExpressionHandle>,
    pub(crate) statement_handles: Vec<StatementHandle>,
    pub(crate) stats: SideTableScratchStats,
}

impl BodyLoweringScratch {
    /// Resets every scratch vector's length to 0 while preserving heap capacities.
    pub(crate) fn reset_for_machine(&mut self, signature: &Signature) {
        self.scope.reset_for_formals(signature);
        self.spec_type_args.clear();
        self.saved_subjects.clear();
        self.ranking_subject_handles.clear();
        self.ranking_view_arg_handles.clear();
        self.statement_handles.clear();
        self.stats.scratch_resets += 1;
    }

    pub(crate) fn record_machine_watermarks(&mut self) {
        self.stats.machines_lowered += 1;
        self.stats.peak_slot_capacity = self
            .stats
            .peak_slot_capacity
            .max(self.scope.slots.capacity());
        self.stats.peak_symbol_slot_capacity = self
            .stats
            .peak_symbol_slot_capacity
            .max(self.scope.symbol_slots.capacity());
        self.stats.peak_name_slot_capacity = self
            .stats
            .peak_name_slot_capacity
            .max(self.scope.name_slots.capacity());
        self.stats.peak_saved_subjects_capacity = self
            .stats
            .peak_saved_subjects_capacity
            .max(self.saved_subjects.capacity());
        self.stats.peak_statement_scratch_capacity = self
            .stats
            .peak_statement_scratch_capacity
            .max(self.statement_handles.capacity());
    }
}

/// Lowers every planned machine/state/specialization body into `IdTable<MachineId, Body>`,
/// reusing a single [`BodyLoweringScratch`] across all machines, populating ranking clauses
/// on `signatures`, and recording emitted call metadata.
/// Lowers a single `Item::Const` initializer expression into a standalone checking
/// `Body` (`return <initializer>`) without top-level constant folding so Stage 06
/// verifies standing `data requires` clauses on constant record/array constructions.
pub(crate) fn lower_const_initializer_body(
    context: &mut SideTableContext<'_>,
    signatures: &IdTable<MachineId, Signature>,
    machine_id: MachineId,
    item_handle: syntax_trees::item::ItemHandle,
    initializer: ExpressionHandle,
    expected_type: ValueType,
) -> Checked<Body> {
    let mut scratch = BodyLoweringScratch::default();
    let Some(signature) = signatures.get(machine_id) else {
        return Err(
            Unserved::Machine("missing signature for const initializer check")
                .at_machine(machine_id),
        );
    };
    scratch.reset_for_machine(signature);
    let mut collected_calls = Vec::new();
    let mut lowerer = BodyLowerer {
        context: BodyContext::Mutable(context),
        evidence: Default::default(),
        signatures,
        source: MachineSource::Item(item_handle),
        state_index: 0,
        machine_id,
        active_spec: None,
        active_synthetic_spec: None,
        spec_type_args: &scratch.spec_type_args,
        scope: &mut scratch.scope,
        has_result: true,
        result_type: Some(expected_type),
        return_type: Default::default(),
        return_reference_access: None,
        saved_subjects: &mut scratch.saved_subjects,
        collected_calls: &mut collected_calls,
        names: &mut crate::MachineNames::default(),
        self_substitution: None,
        active_domains: Vec::new(),
        statement_handles: &[],
        borrowed_local_names: Some(Vec::new()),
        active_dispatch_case: None,
        active_pattern_case: None,
        assembly_target_requirement: Default::default(),
        assembly_verbatim: false,
        skip_top_level_const_fold: true,
        erased_context: false,
        allow_mutable_omission: false,
        data_access_mode: super::access::DataAccessMode::Read,
        block_floor: None,
        open_generic_layout_slots: Vec::new(),
        has_selected_call: false,
    };
    let expression = lowerer.lower_expression(initializer)?;
    let source = expression.source;
    let body_slots = lowerer.scope.slot_types();
    Ok(Body {
        assembly_target_requirement: Default::default(),
        assembly_verbatim: false,
        slots: std::sync::Arc::from(body_slots),
        statements: std::sync::Arc::from([Statement::Arm {
            guard: ArmGuard::Always,
            target: Target::Value(expression),
            source,
        }]),
        has_selected_call: lowerer.has_selected_call,
    })
}

pub(crate) fn lower_open_generic_callback_body(
    context: &mut SideTableContext<'_>,
    signatures: &IdTable<MachineId, Signature>,
    machine_id: MachineId,
    item_handle: syntax_trees::item::ItemHandle,
    state: &syntax_trees::item::State,
    names: &mut crate::MachineNames,
) -> Checked<Body> {
    let mut scratch = BodyLoweringScratch::default();
    let Some(signature) = signatures.get(machine_id) else {
        return Err(
            Unserved::Machine("missing signature for open-generic callback check")
                .at_machine(machine_id),
        );
    };
    scratch.reset_for_machine(signature);
    let parameter_handles: Vec<_> = context
        .syntax
        .items
        .state_parameters(state.parameters)
        .to_vec();
    for (position, &param_handle) in parameter_handles.iter().enumerate() {
        let parameter = context.syntax.items.state_parameter(param_handle);
        let symbol = context
            .resolved
            .parameter_symbol(parameter.name.source_span());
        let name = parameter.name.as_str(context.syntax).to_owned();
        scratch.scope.bind_formal(
            position,
            symbol.map(symbol_resolved_trees::side_table::SymbolId::raw),
            name,
        );
        if parameter.is_mutable {
            scratch.scope.mark_mutable(position);
        }
    }
    scratch
        .statement_handles
        .extend_from_slice(context.syntax.items.statements(state.statements));
    let mut collected_calls = Vec::new();
    let mut lowerer = BodyLowerer {
        context: BodyContext::Mutable(context),
        evidence: Default::default(),
        signatures,
        source: MachineSource::Item(item_handle),
        state_index: 0,
        machine_id,
        active_spec: None,
        active_synthetic_spec: None,
        spec_type_args: &scratch.spec_type_args,
        scope: &mut scratch.scope,
        has_result: signature.result.is_some(),
        result_type: signature.result,
        return_type: state.return_type,
        return_reference_access: None,
        saved_subjects: &mut scratch.saved_subjects,
        collected_calls: &mut collected_calls,
        names,
        self_substitution: None,
        active_domains: Vec::new(),
        statement_handles: &scratch.statement_handles,
        borrowed_local_names: None,
        active_dispatch_case: None,
        active_pattern_case: None,
        assembly_target_requirement: state.assembly_target_requirement,
        assembly_verbatim: state.assembly_verbatim,
        skip_top_level_const_fold: false,
        erased_context: false,
        allow_mutable_omission: false,
        data_access_mode: super::access::DataAccessMode::Read,
        block_floor: None,
        open_generic_layout_slots: Vec::new(),
        has_selected_call: false,
    };
    let statement_count = scratch.statement_handles.len();
    let mut lowered_statements = Vec::with_capacity(statement_count);
    for (index, &statement_handle) in scratch.statement_handles.iter().enumerate() {
        if lowerer.context.needs_serial_intern() {
            return Err(lowerer.context.defer_to_serial(lowerer.machine_id));
        }
        let is_tail = index + 1 == statement_count;
        let first = lowered_statements.len();
        lowerer.lower_statement(statement_handle, is_tail, &mut lowered_statements)?;
        let is_dispatch = matches!(
            lowerer
                .context
                .syntax
                .statements
                .statement(statement_handle),
            StatementNode::Dispatch(_)
        );
        let mut dispatch_arm_index = 0usize;
        for statement in &lowered_statements[first..] {
            if let Statement::Dispatch { arms, default, .. } = statement {
                for (arm_index, (target, source)) in arms
                    .iter()
                    .map(|(_, target, source)| (target, source))
                    .chain(default.iter().map(|(target, source)| (target, source)))
                    .enumerate()
                {
                    if !matches!(target, Target::Crash(_))
                        && let Some(span) = source.span()
                    {
                        lowerer.names.exits.push((span, index + 1 + arm_index));
                    }
                }
            }
            if let Statement::Arm { source, target, .. } = statement {
                let statement_index = if is_dispatch {
                    let position = index + 1 + dispatch_arm_index;
                    dispatch_arm_index += 1;
                    position
                } else {
                    index
                };
                if !matches!(target, Target::Crash(_))
                    && let Some(span) = source.span()
                {
                    lowerer.names.exits.push((span, statement_index));
                }
            }
        }
    }
    let body_slots = lowerer.scope.slot_types();
    Ok(Body {
        assembly_target_requirement: state.assembly_target_requirement,
        assembly_verbatim: state.assembly_verbatim,
        slots: std::sync::Arc::from(body_slots),
        statements: std::sync::Arc::from(lowered_statements),
        has_selected_call: lowerer.has_selected_call,
    })
}

#[derive(Clone, Copy)]
pub(crate) struct OpenGenericLayoutTarget<'a> {
    pub machine_id: MachineId,
    pub source: MachineSource,
    pub state: &'a syntax_trees::item::State,
    pub spec_type_args: &'a [u32],
}

pub(crate) fn lower_open_generic_layout_body(
    context: &mut SideTableContext<'_>,
    signatures: &IdTable<MachineId, Signature>,
    target: OpenGenericLayoutTarget<'_>,
    extra_formals: &[(Option<u32>, String)],
    open_generic_layout_slots: Vec<(
        symbol_resolved_trees::side_table::SymbolId,
        terminal_psi::LayoutMeasurement,
        usize,
    )>,
) -> Checked<Body> {
    let OpenGenericLayoutTarget {
        machine_id,
        source,
        state,
        spec_type_args,
    } = target;
    let mut scratch = BodyLoweringScratch::default();
    let Some(signature) = signatures.get(machine_id) else {
        return Err(
            Unserved::Machine("missing signature for open-generic layout check")
                .at_machine(machine_id),
        );
    };
    scratch.reset_for_machine(signature);
    scratch.spec_type_args.extend_from_slice(spec_type_args);
    let parameter_handles: Vec<_> = context
        .syntax
        .items
        .state_parameters(state.parameters)
        .to_vec();
    for (position, &param_handle) in parameter_handles.iter().enumerate() {
        let parameter = context.syntax.items.state_parameter(param_handle);
        let symbol = context
            .resolved
            .parameter_symbol(parameter.name.source_span());
        let name = parameter.name.as_str(context.syntax).to_owned();
        scratch.scope.bind_formal(
            position,
            symbol.map(symbol_resolved_trees::side_table::SymbolId::raw),
            name,
        );
    }
    for (offset, (symbol, name)) in extra_formals.iter().enumerate() {
        scratch
            .scope
            .bind_formal(parameter_handles.len() + offset, *symbol, name.clone());
    }
    scratch
        .statement_handles
        .extend_from_slice(context.syntax.items.statements(state.statements));
    let mut collected_calls = Vec::new();
    let mut lowerer = BodyLowerer {
        context: BodyContext::Mutable(context),
        evidence: Default::default(),
        signatures,
        source,
        state_index: 0,
        machine_id,
        active_spec: None,
        active_synthetic_spec: None,
        spec_type_args: &scratch.spec_type_args,
        scope: &mut scratch.scope,
        has_result: signature.result.is_some(),
        result_type: signature.result,
        return_type: state.return_type,
        return_reference_access: None,
        saved_subjects: &mut scratch.saved_subjects,
        collected_calls: &mut collected_calls,
        names: &mut scratch.names,
        self_substitution: None,
        active_domains: Vec::new(),
        statement_handles: &scratch.statement_handles,
        borrowed_local_names: None,
        active_dispatch_case: None,
        active_pattern_case: None,
        assembly_target_requirement: state.assembly_target_requirement,
        assembly_verbatim: state.assembly_verbatim,
        skip_top_level_const_fold: false,
        erased_context: false,
        allow_mutable_omission: false,
        data_access_mode: super::access::DataAccessMode::Read,
        block_floor: None,
        open_generic_layout_slots,
        has_selected_call: false,
    };
    let statement_count = scratch.statement_handles.len();
    let mut lowered_statements = Vec::with_capacity(statement_count);
    for (index, &statement_handle) in scratch.statement_handles.iter().enumerate() {
        if lowerer.context.needs_serial_intern() {
            return Err(lowerer.context.defer_to_serial(lowerer.machine_id));
        }
        let is_tail = index + 1 == statement_count;
        let first = lowered_statements.len();
        lowerer.lower_statement(statement_handle, is_tail, &mut lowered_statements)?;
        let is_dispatch = matches!(
            lowerer
                .context
                .syntax
                .statements
                .statement(statement_handle),
            StatementNode::Dispatch(_)
        );
        let mut dispatch_arm_index = 0usize;
        for statement in &lowered_statements[first..] {
            if let Statement::Dispatch { arms, default, .. } = statement {
                for (arm_index, (target, source)) in arms
                    .iter()
                    .map(|(_, target, source)| (target, source))
                    .chain(default.iter().map(|(target, source)| (target, source)))
                    .enumerate()
                {
                    if !matches!(target, Target::Crash(_))
                        && let Some(span) = source.span()
                    {
                        lowerer.names.exits.push((span, index + 1 + arm_index));
                    }
                }
            }
            if let Statement::Arm { source, target, .. } = statement {
                let statement_index = if is_dispatch {
                    let position = index + 1 + dispatch_arm_index;
                    dispatch_arm_index += 1;
                    position
                } else {
                    index
                };
                if !matches!(target, Target::Crash(_))
                    && let Some(span) = source.span()
                {
                    lowerer.names.exits.push((span, statement_index));
                }
            }
        }
    }
    let body_slots = lowerer.scope.slot_types();
    Ok(Body {
        assembly_target_requirement: state.assembly_target_requirement,
        assembly_verbatim: state.assembly_verbatim,
        slots: std::sync::Arc::from(body_slots),
        statements: std::sync::Arc::from(lowered_statements),
        has_selected_call: lowerer.has_selected_call,
    })
}

fn warm_body_types(
    context: &mut SideTableContext<'_>,
    plan_count: usize,
    frozen_tail: Option<&super::prelude_declarations::FrozenPreludeTail>,
    witnesses: &[bool],
) -> Checked<()> {
    // Assign each specialization span to its first eligible state before
    // partitioning. Local statements still belong to their individual plans.
    let mut visited = vec![false; context.prepared.specialization_count() + 1];
    let mut slots = Vec::with_capacity(plan_count);
    for (slot, &witness) in witnesses.iter().enumerate().take(plan_count) {
        let plan = context.machine_plans[slot];
        if witness
            || frozen_tail.is_some_and(|tail| {
                (tail.first_machine_id..=tail.last_machine_id).contains(&plan.machine_id)
            })
        {
            continue;
        }
        let scan_span = plan
            .spec_id
            .is_some_and(|spec| !std::mem::replace(&mut visited[spec.raw() as usize], true));
        slots.push((slot, scan_span));
    }
    let workers = worker_budget::current_workers();
    let chunks = if workers > 1 && slots.len() >= 32 {
        use worker_budget::prelude::*;
        slots
            .par_chunks(slots.len().div_ceil(workers))
            .map(|chunk| discover_body_types(context, chunk))
            .collect::<Vec<_>>()
    } else {
        vec![discover_body_types(context, &slots)]
    };

    // Indexed chunks preserve plan order. Install mutable specialization
    // bindings only for plans with misses, then recheck after earlier interns.
    let mut arguments = Vec::new();
    for misses in chunks {
        for group in misses.chunk_by(|left, right| left.0 == right.0) {
            let plan = context.machine_plans[group[0].0];
            let machine = context.machine_decl(plan.source).expect("scanned machine");
            arguments.clear();
            arguments.extend_from_slice(context.plan_type_args(&plan));
            let parameters =
                Some(context.effective_machine_type_parameters(Some(plan.source), machine));
            let previous_parameters =
                std::mem::replace(&mut context.active_type_parameters, parameters);
            let previous_machine =
                std::mem::replace(&mut context.active_machine_type_parameters, parameters);
            let overrides = context.plan_const_overrides(&plan).to_vec();
            let previous_overrides =
                std::mem::replace(&mut context.active_const_overrides, overrides);
            let references = context.plan_type_arg_refs(Some(plan));
            let previous_refs =
                std::mem::replace(&mut context.active_spec_type_arg_refs, references);
            let result = group.iter().try_for_each(|&(_, ty)| -> Checked<()> {
                if context
                    .lookup_type_read_only(plan.machine_id, ty, &arguments, parameters)?
                    .is_none()
                {
                    context.lower_type(plan.machine_id, ty, &arguments)?;
                }
                Ok(())
            });
            context.active_spec_type_arg_refs = previous_refs;
            context.active_const_overrides = previous_overrides;
            context.active_machine_type_parameters = previous_machine;
            context.active_type_parameters = previous_parameters;
            result?;
        }
    }
    Ok(())
}

fn discover_body_types(
    context: &SideTableContext<'_>,
    slots: &[(usize, bool)],
) -> Vec<(usize, TypeId)> {
    use typed_trees::side_table::{FixedArrayExtent, TypeKind};
    let mut misses = Vec::new();
    let mut seen = vec![usize::MAX; context.typed.type_pool.len() + 1];
    for &(slot, scan_span) in slots {
        let plan = context.machine_plans[slot];
        let Some(state) = context.machine_state(plan.source, plan.state_index) else {
            continue;
        };
        let Some(machine) = context.machine_decl(plan.source) else {
            continue;
        };
        let arguments = context.plan_type_args(&plan);
        let parameters =
            Some(context.effective_machine_type_parameters(Some(plan.source), machine));
        let mut warm = |raw: TypeId| {
            let ty = super::declarations::substitute_generic_param_in_scope(
                context, raw, arguments, parameters,
            );
            let Some(epoch) = seen.get_mut(ty.raw() as usize) else {
                return;
            };
            if std::mem::replace(epoch, slot) == slot {
                return;
            }
            let Some(row) = context.typed.type_pool.row(ty) else {
                return;
            };
            // Leave open applications and symbolic extents to the actual use.
            let candidate = match row.kind {
                TypeKind::Data | TypeKind::GenericInstance => {
                    (row.kind != TypeKind::Data
                        || context.record_for_symbol(row.data_first).is_none())
                        && context.item_for_symbol(row.data_first).is_some_and(|item| {
                            let syntax_trees::item::Item::Data(data) =
                                context.syntax.items.item(item)
                            else {
                                return false;
                            };
                            (row.kind == TypeKind::GenericInstance
                                || data.type_parameters.is_empty())
                                && !super::declarations::is_directly_recursive_proof_data(
                                    context,
                                    row.data_first,
                                    data,
                                )
                        })
                }
                TypeKind::Array => matches!(
                    context.typed.type_pool.array_extent(ty),
                    FixedArrayExtent::Literal(_)
                ),
                TypeKind::Machine => context.callable_signature_for_type(ty).is_some(),
                TypeKind::Reference | TypeKind::Slice | TypeKind::Str => true,
                TypeKind::Unit
                | TypeKind::Bool
                | TypeKind::Never
                | TypeKind::Int
                | TypeKind::Float
                | TypeKind::UntypedInt
                | TypeKind::UntypedFloat
                | TypeKind::GenericParam
                | TypeKind::Tuple
                | TypeKind::MathematicalSort
                | TypeKind::MathematicalInteger
                | TypeKind::PolicyInteger
                | TypeKind::ConstInteger
                | TypeKind::ClassifiedScalar => false,
            };
            if candidate
                && (!arguments.is_empty() || !context.type_contains_generic_param(ty))
                // Recheck errors in order too, so an earlier refusal takes precedence.
                && !matches!(context.lookup_type_read_only(plan.machine_id, ty, arguments, parameters), Ok(Some(_)))
            {
                misses.push((slot, ty));
            }
        };
        for &handle in context.syntax.items.statements(state.statements) {
            if let StatementNode::LocalData(local) = context.syntax.statements.statement(handle) {
                let local = context.syntax.statements.local_data(*local);
                if local.relevance == language_core::BindingRelevance::Erased {
                    continue;
                }
                if let Some(ty) = context
                    .local_statement_type(handle, local.type_reference)
                    .or_else(|| {
                        context.effective_expression_type(plan.spec_id, local.initial_value)
                    })
                {
                    warm(ty);
                }
            }
        }
        if let Some(spec) = plan.spec_id
            && let Some(entry) = context.prepared.specialization(spec)
            && scan_span
        {
            for offset in 0..entry.body_expression_count {
                if let Some(ty) = context
                    .prepared
                    .specialized_type(spec, offset)
                    .and_then(TypeId::new)
                    .or_else(|| {
                        context
                            .typed
                            .expression_type(entry.body_expression_base + offset)
                    })
                {
                    warm(ty);
                }
            }
        } else if plan.spec_id.is_none() && plan.state_index == 0 {
            syntax_trees::visit::visit_machine_expressions(
                context.syntax,
                machine,
                None,
                &|_| None,
                &mut |expression| {
                    if let Some(ty) = context.effective_expression_type(None, expression) {
                        warm(ty);
                    }
                },
            );
        }
    }
    misses
}

pub(super) fn lower_machine_bodies_with_tail(
    context: &mut SideTableContext<'_>,
    signatures: &mut IdTable<MachineId, Signature>,
    collected_calls: &mut Vec<SideTableCallSite>,
    names: &mut terminal_check_tables::CheckingRows<MachineId, crate::MachineNames>,
    frozen_tail: Option<&super::prelude_declarations::FrozenPreludeTail>,
    mut capture_tail: Option<(
        MachineId,
        MachineId,
        &mut Vec<crate::MachineNames>,
        &mut Vec<SideTableCallSite>,
    )>,
) -> Checked<(IdTable<MachineId, Body>, SideTableScratchStats)> {
    let mut bodies: IdTable<MachineId, Body> = IdTable::default();
    let mut scratch = BodyLoweringScratch::default();
    // Indexed preparation and lowering borrow the same plan prefix. Qualified
    // specializations append their additional plans only after both passes.
    let plan_count = context.machine_plans.len();
    if !context.resolved.deferred_body_symbols.is_empty() {
        let mut deferred_symbols: Vec<u32> = context
            .resolved
            .deferred_body_symbols
            .iter()
            .map(|symbol| symbol.raw())
            .collect();
        deferred_symbols.sort_unstable();
        for slot in 0..plan_count {
            let plan = context.machine_plans[slot];
            let plan_symbol = match plan.source {
                MachineSource::Item(handle) => {
                    context.resolved.item_symbol(context.dense_index, handle)
                }
                MachineSource::ConformanceMember {
                    conformance_item,
                    member_index,
                }
                | MachineSource::TraitDefault {
                    conformance_item,
                    index: member_index,
                } => context
                    .resolved
                    .item_symbol(context.dense_index, conformance_item)
                    .and_then(|conf_sym| {
                        context
                            .resolved
                            .conformance_member_symbol(conf_sym.raw(), member_index)
                    }),
            };
            if let Some(symbol) = plan_symbol
                && deferred_symbols.binary_search(&symbol.raw()).is_ok()
            {
                return Err(Unserved::Machine(
                    "attempted to lower a machine whose body remained deferred",
                )
                .at_machine(plan.machine_id));
            }
        }
    }
    if !context.indexed.records.is_empty() {
        for slot in 0..plan_count {
            let plan = context.machine_plans[slot];
            if let Some(tail) = frozen_tail
                && plan.machine_id >= tail.first_machine_id
                && plan.machine_id <= tail.last_machine_id
            {
                continue;
            }
            if let Some(signature) = signatures.get(plan.machine_id) {
                super::indexed::prepare(context, plan, signature)?;
            }
        }
    }
    // Two-phase deterministic body lowering:
    // Phase 1 runs eligible machines in parallel over `&SideTableContext`
    // (`BodyContext::ReadOnly`) across load-balanced lanes, deferring any slot
    // that requires a new type/record/boundary interning to `DeferredIntern`.
    // Phase 2 walks `0..plan_count` in exact deterministic slot order, committing
    // parallel deltas and running deferred/ineligible slots serially with
    // `BodyContext::Mutable` so every minted ID and output is bit-identical to
    // single-worker lowering.
    enum ParallelSlotResult {
        Lowered {
            body: Body,
            ranking: Option<Ranking>,
            names: crate::MachineNames,
            calls: Vec<SideTableCallSite>,
            qualified_arguments: Vec<(MachineId, usize, ValueType)>,
            issued_domains: Box<[(crate::body::DomainInstance, Option<ValueType>)]>,
        },
        DeferredIntern,
        Refused(terminal_check_tables::Refusal),
    }

    let workers = worker_budget::current_workers();
    let mut parallel_results: Vec<Option<ParallelSlotResult>> = Vec::new();
    let mut slot_witness_present = vec![false; plan_count];
    {
        let mut ws = 0usize;
        for (slot, plan) in context.machine_plans.iter().enumerate().take(plan_count) {
            while let Some(&(owner, _, _)) = context.template_witness_params.get(ws) {
                if owner < plan.machine_id {
                    ws += 1;
                    continue;
                }
                if owner == plan.machine_id {
                    slot_witness_present[slot] = true;
                    ws += 1;
                } else {
                    break;
                }
            }
        }
    }

    if plan_count >= 32 {
        warm_body_types(context, plan_count, frozen_tail, &slot_witness_present)?;
    }
    if workers > 1 && plan_count >= 32 {
        use worker_budget::prelude::*;
        let weighted_slots: Vec<_> = (0..plan_count)
            .into_par_iter()
            .filter_map(|slot| {
                let plan = context.machine_plans[slot];
                if frozen_tail.is_some_and(|tail| {
                    plan.machine_id >= tail.first_machine_id
                        && plan.machine_id <= tail.last_machine_id
                }) || slot_witness_present[slot]
                {
                    return None;
                }
                signatures.get(plan.machine_id)?;
                context.machine_decl(plan.source)?;
                let weight = context
                    .machine_state(plan.source, plan.state_index)
                    .map_or(0, |state| {
                        context.syntax.items.statements(state.statements).len()
                    });
                Some((slot, weight))
            })
            .collect();
        let mut tasks = weighted_slots;
        if tasks.len() >= 32 {
            // Balance heavy bodies across worker lanes by descending statement
            // count (snake-ordered LPT) so stragglers never cluster in one lane.
            tasks.sort_unstable_by_key(|&(slot, weight)| (std::cmp::Reverse(weight), slot));
            let lane_count = workers.min(tasks.len());
            let mut lanes: Vec<Vec<usize>> = (0..lane_count).map(|_| Vec::new()).collect();
            for (rank, (slot, _)) in tasks.into_iter().enumerate() {
                let round = rank / lane_count;
                let offset = rank % lane_count;
                let lane = if round % 2 == 0 {
                    offset
                } else {
                    lane_count - 1 - offset
                };
                lanes[lane].push(slot);
            }
            let context_ref: &SideTableContext<'_> = &*context;
            let carriers = context_ref.qualified_scalar_carriers();
            let lane_outputs: Vec<(SideTableScratchStats, Vec<(usize, ParallelSlotResult)>)> = {
                lanes
                    .into_par_iter()
                    .map(|lane_slots| {
                        let mut lane_scratch = BodyLoweringScratch::default();
                        let mut lane_issued_domains = Vec::new();
                        let mut out = Vec::with_capacity(lane_slots.len());
                        for slot in lane_slots {
                            let plan = context_ref.machine_plans[slot];
                            let signature = signatures
                                .get(plan.machine_id)
                                .expect("validated signature for parallel task");
                            let declaration = context_ref
                                .machine_decl(plan.source)
                                .expect("validated declaration for parallel task");
                            let body_ctx = BodyContext::read_only(
                                context_ref,
                                Some(context_ref.effective_machine_type_parameters(
                                    Some(plan.source),
                                    declaration,
                                )),
                                context_ref.plan_type_arg_refs(Some(plan)),
                                context_ref.plan_const_overrides(&plan),
                                &carriers,
                                &mut lane_issued_domains,
                            );
                            let mut slot_calls = Vec::new();
                            let (needs_serial_intern, qualified_arguments, result) =
                                lower_single_machine(
                                    body_ctx,
                                    signatures,
                                    plan,
                                    signature,
                                    &mut lane_scratch,
                                    &mut slot_calls,
                                );
                            if needs_serial_intern {
                                lane_scratch.names = crate::MachineNames::default();
                                lane_issued_domains.clear();
                                out.push((slot, ParallelSlotResult::DeferredIntern));
                            } else {
                                match result {
                                    Ok((body, ranking)) => {
                                        let machine_names = std::mem::take(&mut lane_scratch.names);
                                        let issued_domains: Box<[_]> =
                                            if lane_issued_domains.is_empty() {
                                                Box::default()
                                            } else {
                                                std::mem::take(&mut lane_issued_domains)
                                                    .into_boxed_slice()
                                            };
                                        out.push((
                                            slot,
                                            ParallelSlotResult::Lowered {
                                                body,
                                                ranking,
                                                names: machine_names,
                                                calls: slot_calls,
                                                qualified_arguments,
                                                issued_domains,
                                            },
                                        ));
                                    }
                                    Err(refusal) => {
                                        lane_scratch.names = crate::MachineNames::default();
                                        lane_issued_domains.clear();
                                        out.push((slot, ParallelSlotResult::Refused(refusal)));
                                    }
                                }
                            }
                        }
                        (lane_scratch.stats, out)
                    })
                    .collect()
            };
            parallel_results.resize_with(plan_count, || None);
            for (lane_stats, entries) in lane_outputs {
                scratch.stats.machines_lowered += lane_stats.machines_lowered;
                scratch.stats.scratch_resets += lane_stats.scratch_resets;
                scratch.stats.peak_slot_capacity = scratch
                    .stats
                    .peak_slot_capacity
                    .max(lane_stats.peak_slot_capacity);
                scratch.stats.peak_symbol_slot_capacity = scratch
                    .stats
                    .peak_symbol_slot_capacity
                    .max(lane_stats.peak_symbol_slot_capacity);
                scratch.stats.peak_name_slot_capacity = scratch
                    .stats
                    .peak_name_slot_capacity
                    .max(lane_stats.peak_name_slot_capacity);
                scratch.stats.peak_saved_subjects_capacity = scratch
                    .stats
                    .peak_saved_subjects_capacity
                    .max(lane_stats.peak_saved_subjects_capacity);
                scratch.stats.peak_statement_scratch_capacity = scratch
                    .stats
                    .peak_statement_scratch_capacity
                    .max(lane_stats.peak_statement_scratch_capacity);
                for (slot, entry) in entries {
                    match &entry {
                        ParallelSlotResult::Lowered { .. } => {
                            scratch.stats.read_only_completed += 1
                        }
                        ParallelSlotResult::DeferredIntern => scratch.stats.deferred_count += 1,
                        ParallelSlotResult::Refused(_) => {}
                    }
                    parallel_results[slot] = Some(entry);
                }
            }
        }
    }

    // Both lists follow signature order. Consume the sparse witness rows once.
    let mut witness_slot = 0;
    let mut appended_frozen_calls = false;
    for slot in 0..plan_count {
        let plan = context.machine_plans[slot];
        if let Some(tail) = frozen_tail
            && plan.machine_id >= tail.first_machine_id
            && plan.machine_id <= tail.last_machine_id
        {
            let offset = (plan.machine_id.get() - tail.first_machine_id.get()) as usize;
            let pushed_id = bodies.push(Body {
                assembly_target_requirement: Default::default(),
                assembly_verbatim: false,
                slots: std::sync::Arc::from([]),
                statements: std::sync::Arc::from([]),
                has_selected_call: false,
            });
            names.push(tail.names[offset].clone());
            if !appended_frozen_calls {
                appended_frozen_calls = true;
                collected_calls.extend_from_slice(&tail.calls);
            }
            debug_assert_eq!(pushed_id, plan.machine_id);
            continue;
        }
        let pre_result = parallel_results.get_mut(slot).and_then(Option::take);
        match pre_result {
            Some(ParallelSlotResult::Lowered {
                body,
                ranking,
                names: machine_names,
                calls,
                qualified_arguments,
                issued_domains,
            }) => {
                if let (Some(ranking_clause), Some(sig_mut)) =
                    (ranking, signatures.get_mut(plan.machine_id))
                {
                    sig_mut.ranking = Some(ranking_clause);
                }
                let calls_before = collected_calls.len();
                collected_calls.extend(calls);
                context.qualified_arguments.extend(qualified_arguments);
                if !issued_domains.is_empty() {
                    context.issued_domains.extend_from_slice(&issued_domains);
                }
                let pushed_id = bodies.push(body);
                if let Some((first_id, last_id, cap_names, cap_calls)) = capture_tail.as_mut()
                    && plan.machine_id >= *first_id
                    && plan.machine_id <= *last_id
                {
                    cap_names.push(machine_names.clone());
                    cap_calls.extend_from_slice(&collected_calls[calls_before..]);
                }
                names.push(machine_names);
                debug_assert_eq!(pushed_id, plan.machine_id);
                continue;
            }
            Some(ParallelSlotResult::Refused(refusal)) => return Err(refusal),
            Some(ParallelSlotResult::DeferredIntern) | None => {}
        }
        let signature = signatures.get(plan.machine_id).ok_or_else(|| {
            Unserved::Machine("missing lowered signature for planned machine")
                .at_machine(plan.machine_id)
        })?;
        let plan_overrides = context.plan_const_overrides(&plan).to_vec();
        let prev_const_overrides =
            std::mem::replace(&mut context.active_const_overrides, plan_overrides);
        // A specialized body must resolve a type parameter against the
        // same declaration and qualified arguments as its signature.
        let prev_type_parameters = context.active_type_parameters;
        let prev_machine_type_parameters = context.active_machine_type_parameters;
        context.active_type_parameters = context
            .machine_decl(plan.source)
            .map(|decl| context.effective_machine_type_parameters(Some(plan.source), decl));
        context.active_machine_type_parameters = context.active_type_parameters;
        let plan_arg_refs = context.plan_type_arg_refs(Some(plan));
        let prev_arg_refs =
            std::mem::replace(&mut context.active_spec_type_arg_refs, plan_arg_refs);
        let prev_witnesses_len = context.active_some_witnesses.len();
        while let Some(&(owner, param_index, record_id)) =
            context.template_witness_params.get(witness_slot)
        {
            if owner != plan.machine_id {
                break;
            }
            context.active_some_witnesses.push((param_index, record_id));
            witness_slot += 1;
        }
        let calls_before = collected_calls.len();
        let (_, _, lowered_result) = lower_single_machine(
            BodyContext::Mutable(context),
            signatures,
            plan,
            signature,
            &mut scratch,
            collected_calls,
        );
        context.active_some_witnesses.truncate(prev_witnesses_len);
        context.active_type_parameters = prev_type_parameters;
        context.active_machine_type_parameters = prev_machine_type_parameters;
        context.active_spec_type_arg_refs = prev_arg_refs;
        context.active_const_overrides = prev_const_overrides;
        let (body, ranking) = lowered_result?;
        if let (Some(ranking_clause), Some(sig_mut)) =
            (ranking, signatures.get_mut(plan.machine_id))
        {
            sig_mut.ranking = Some(ranking_clause);
        }
        let pushed_id = bodies.push(body);
        let machine_names = std::mem::take(&mut scratch.names);
        if let Some((first_id, last_id, cap_names, cap_calls)) = capture_tail.as_mut()
            && plan.machine_id >= *first_id
            && plan.machine_id <= *last_id
        {
            cap_names.push(machine_names.clone());
            cap_calls.extend_from_slice(&collected_calls[calls_before..]);
        }
        names.push(machine_names);
        debug_assert_eq!(pushed_id, plan.machine_id);
    }

    // Specialization type IDs identify carriers. Restore the exact qualification
    // of an inferred bare type parameter on its declaration and storage slot.
    // When the same generic specialization is called with different domain
    // qualifications (e.g. `drop(raw: Claim)` and `drop(claim: Claim in Issued)`),
    // clone the specialization per distinct qualification set and retarget the
    // matching call sites so every call delivers its formal's exact domains.
    if !context.qualified_arguments.is_empty() {
        // A call's tuple depends only on its argument results. Specializing
        // the callee edits its formal slots but leaves those results intact.
        // Observe every target in one traversal before appending any clones.
        context
            .qualified_arguments
            .sort_by_key(|&(target, _, _)| target);
        let mut targets: Vec<_> = context
            .qualified_arguments
            .chunk_by(|left, right| left.0 == right.0)
            .map(|group| {
                let mut positions: Vec<_> =
                    group.iter().map(|&(_, position, _)| position).collect();
                positions.sort_unstable();
                positions.dedup();
                (group[0].0, positions, Vec::<ValueType>::new())
            })
            .collect();
        let mut tuple_scratch = Vec::new();
        let mut callers = observe_qualified_arguments(&bodies, &mut targets, workers);

        let mut retarget = Vec::new();
        let mut first = 0;
        for (target, positions, observed_values) in targets {
            let start = first;
            first += context.qualified_arguments[start..].partition_point(|row| row.0 == target);
            let stride = positions.len();
            if observed_values.len() <= stride {
                for &(_, position, actual) in &context.qualified_arguments[start..first] {
                    let mismatch = || {
                        Unserved::Call("generic argument has inconsistent retained domains")
                            .at_machine(target)
                    };
                    let formal = signatures
                        .get(target)
                        .and_then(|signature| signature.parameters.get(position))
                        .copied()
                        .ok_or_else(mismatch)?;
                    let slot = bodies
                        .get(target)
                        .and_then(|body| body.slots.get(position))
                        .copied()
                        .ok_or_else(mismatch)?;
                    if formal.qualified(actual.qualification()) != Some(actual)
                        || slot != formal
                        || (formal != actual
                            && formal.qualification() != crate::body::Qualification::NONE)
                    {
                        return Err(mismatch());
                    }
                    if let Some(signature) = signatures.get_mut(target) {
                        crate::body::expressions::mutate_arc_slice(
                            &mut signature.parameters,
                            |parameters| parameters[position] = actual,
                        );
                    }
                    if let Some(body) = bodies.get_mut(target) {
                        crate::body::expressions::mutate_arc_slice(&mut body.slots, |slots| {
                            slots[position] = actual;
                        });
                    }
                }
            } else {
                // Multiple distinct qualifications: keep `target` for the plain
                // carrier (or the first observed tuple) and clone `target` for
                // each additional qualification tuple.
                let base_signature = signatures.get(target).cloned().ok_or_else(|| {
                    Unserved::Call("generic argument has inconsistent retained domains")
                        .at_machine(target)
                })?;
                let base_body = bodies.get(target).cloned().ok_or_else(|| {
                    Unserved::Call("generic argument has inconsistent retained domains")
                        .at_machine(target)
                })?;
                let base_name = names.get(target).cloned().unwrap_or_default();
                let base_plan = context.machine_plan(target).cloned();
                let base_tuple: Vec<ValueType> = positions
                    .iter()
                    .filter_map(|&position| base_signature.parameters.get(position).copied())
                    .collect();

                let mut clones: Vec<(usize, MachineId)> = Vec::new();
                for (tuple_index, tuple) in observed_values.chunks_exact(stride).enumerate() {
                    if tuple == base_tuple.as_slice() {
                        continue;
                    }
                    let mut cloned_sig = base_signature.clone();
                    let mut cloned_body = base_body.clone();
                    for (&position, &actual) in positions.iter().zip(tuple.iter()) {
                        let mismatch = || {
                            Unserved::Call("generic argument has inconsistent retained domains")
                                .at_machine(target)
                        };
                        let formal = cloned_sig
                            .parameters
                            .get(position)
                            .copied()
                            .ok_or_else(mismatch)?;
                        let slot = cloned_body
                            .slots
                            .get(position)
                            .copied()
                            .ok_or_else(mismatch)?;
                        if formal.qualified(actual.qualification()) != Some(actual)
                            || slot != formal
                        {
                            return Err(mismatch());
                        }
                        crate::body::expressions::mutate_arc_slice(
                            &mut cloned_sig.parameters,
                            |parameters| parameters[position] = actual,
                        );
                        crate::body::expressions::mutate_arc_slice(
                            &mut cloned_body.slots,
                            |slots| slots[position] = actual,
                        );
                    }
                    let cloned_id = signatures.push(cloned_sig);
                    let pushed_body_id = bodies.push(cloned_body);
                    debug_assert_eq!(pushed_body_id, cloned_id);
                    names.push(base_name.clone());
                    if let Some(mut plan) = base_plan {
                        plan.machine_id = cloned_id;
                        context.push_machine_plan(plan);
                    }
                    if callers.contains(target) {
                        callers.insert(cloned_id);
                    }
                    clones.push((tuple_index, cloned_id));
                }
                retarget.push((target, positions, observed_values, clones));
            }
        }

        // A cloned caller has the same calls as its base, so resolve both
        // together in a single pass restricted to callers with affected sites.
        if !retarget.is_empty() {
            for (caller, body) in bodies.iter_mut() {
                if !callers.contains(caller) {
                    continue;
                }
                rewrite_calls::visit(body, &mut |callee, arguments| {
                    let CallTarget::Machine(target) = *callee else {
                        return;
                    };
                    let Ok(index) = retarget.binary_search_by_key(&target, |row| row.0) else {
                        return;
                    };
                    let (_, positions, observed_values, clones) = &retarget[index];
                    if !collect_argument_tuple(arguments, positions, &mut tuple_scratch) {
                        return;
                    }
                    let stride = positions.len();
                    if let Some(&(_, cloned_id)) = clones.iter().find(|&&(tuple_index, _)| {
                        let start = tuple_index * stride;
                        &observed_values[start..start + stride] == tuple_scratch.as_slice()
                    }) {
                        *callee = CallTarget::Machine(cloned_id);
                    }
                });
            }
        }
    }
    Ok((bodies, scratch.stats))
}

fn observe_qualified_arguments(
    bodies: &arena::IdTable<MachineId, Body>,
    targets: &mut [(MachineId, Vec<usize>, Vec<ValueType>)],
    workers: usize,
) -> arena::IdSet<MachineId> {
    let observe = |start: usize, chunk: &[Body]| {
        // Store tuples contiguously so a call hit needs no separate allocation.
        let mut hits = Vec::new();
        let mut values = Vec::new();
        let mut tuple = Vec::new();
        for (offset, body) in chunk.iter().enumerate() {
            let caller = MachineId::new(bodies.first_raw() + (start + offset) as u64)
                .expect("body table index");
            read_calls::visit(body, &mut |callee, arguments| {
                let CallTarget::Machine(target) = *callee else {
                    return;
                };
                let Ok(index) = targets.binary_search_by_key(&target, |row| row.0) else {
                    return;
                };
                if collect_argument_tuple(arguments, &targets[index].1, &mut tuple) {
                    hits.push((caller, index, values.len()));
                    values.extend_from_slice(&tuple);
                }
            });
        }
        (hits, values)
    };
    let chunks: Vec<_> = if workers > 1 && bodies.len() >= 256 {
        use worker_budget::prelude::*;
        let width = bodies.len().div_ceil(workers);
        bodies
            .as_slice()
            .par_chunks(width)
            .enumerate()
            .map(|(index, chunk)| observe(index * width, chunk))
            .collect()
    } else {
        vec![observe(0, bodies.as_slice())]
    };
    let mut callers = arena::IdSet::new();
    for (hits, values) in chunks {
        for (caller, index, start) in hits {
            callers.insert(caller);
            let (_, positions, observed) = &mut targets[index];
            let tuple = &values[start..start + positions.len()];
            if !observed
                .chunks_exact(positions.len())
                .any(|existing| existing == tuple)
            {
                observed.extend_from_slice(tuple);
            }
        }
    }
    callers
}

fn collect_argument_tuple(
    arguments: &[Expression],
    positions: &[usize],
    tuple: &mut Vec<ValueType>,
) -> bool {
    tuple.clear();
    for &position in positions {
        let Some(actual) = arguments.get(position).and_then(|argument| argument.result) else {
            return false;
        };
        tuple.push(actual);
    }
    true
}

// Share the exact postorder between immutable observation and retargeting.
// Only the latter needs copy-on-write access to shared expression storage.
macro_rules! call_walk {
    ($module:ident, $access:path $(, $mutable:tt)?) => {
        mod $module {
            use super::*;
            pub(super) fn visit(body: & $($mutable)? Body, visitor: &mut impl FnMut(& $($mutable)? CallTarget, &[Expression])) {
                for statement in $access(& $($mutable)? body.statements) {
                    visit_statement_calls(statement, visitor);
                }
            }

            fn visit_statement_calls(
                statement: & $($mutable)? Statement,
                visitor: &mut impl FnMut(& $($mutable)? CallTarget, &[Expression]),
            ) {
                match statement {
                    Statement::Bind { value, .. }
                    | Statement::Observe { value, .. }
                    | Statement::Witness { term: value, .. }
                    | Statement::Decompose { subject: value }
                    | Statement::ProveCase { subject: value, .. }
                    | Statement::Evaluate {
                        expression: value, ..
                    }
                    | Statement::GlobalDescriptorTable { operand: value, .. }
                    | Statement::FxState { operand: value, .. } => {
                        visit_expression_calls(value, visitor);
                    }
                    Statement::Store {
                        destination, value, ..
                    } => {
                        visit_expression_calls(destination, visitor);
                        visit_expression_calls(value, visitor);
                    }
                    Statement::RegisterAccess { inputs, .. } => {
                        for input in $access(inputs) {
                            visit_expression_calls(input, visitor);
                        }
                    }
                    Statement::Dispatch {
                        subject,
                        arms,
                        default,
                        ..
                    } => {
                        visit_expression_calls(subject, visitor);
                        for (_, target, _) in $access(arms) {
                            visit_target_calls(target, visitor);
                        }
                        if let Some((target, _)) = default {
                            visit_target_calls(target, visitor);
                        }
                    }
                    Statement::Arm { target, .. } => {
                        visit_target_calls(target, visitor);
                    }
                    Statement::AssemblyGraph { blocks, .. } => {
                        for block in $access(blocks) {
                            for statement in $access(& $($mutable)? block.statements) {
                                visit_statement_calls(statement, visitor);
                            }
                        }
                    }
                    Statement::AssemblyRegister { .. }
                    | Statement::CaptureReference { .. }
                    | Statement::Declare { .. }
                    | Statement::PrivilegeExit { .. } => {}
                }
            }

            fn visit_target_calls(
                target: & $($mutable)? Target,
                visitor: &mut impl FnMut(& $($mutable)? CallTarget, &[Expression]),
            ) {
                match target {
                    Target::Value(expr) | Target::AssemblyReturn(_, expr) => {
                        visit_expression_calls(expr, visitor)
                    }
                    Target::Unit | Target::Crash(_) => {}
                }
            }

            fn visit_expression_calls(
                expr: & $($mutable)? Expression,
                visitor: &mut impl FnMut(& $($mutable)? CallTarget, &[Expression]),
            ) {
                match & $($mutable)? expr.kind {
                    ExpressionKind::Call {
                        callee, arguments, ..
                    } => {
                        for argument in $access(arguments) {
                            visit_expression_calls(argument, visitor);
                        }
                        visitor(callee, arguments);
                    }
                    ExpressionKind::Record { fields, .. } | ExpressionKind::Case { fields, .. } => {
                        for (_, value) in $access(fields) {
                            visit_expression_calls(value, visitor);
                        }
                    }
                    ExpressionKind::Field { base, .. }
                    | ExpressionKind::Cast(base)
                    | ExpressionKind::Requalify(base)
                    | ExpressionKind::ScalarClassify(base)
                    | ExpressionKind::ScalarDeclassify { value: base, .. }
                    | ExpressionKind::ReclassifyStorage(base)
                    | ExpressionKind::Establish { operand: base, .. }
                    | ExpressionKind::RequireValueIndices { operand: base, .. }
                    | ExpressionKind::Borrow { place: base, .. }
                    | ExpressionKind::OwnedTemporary { value: base, .. }
                    | ExpressionKind::CollectionMeasure { base, .. } => {
                        visit_expression_calls($access(base), visitor);
                    }
                    ExpressionKind::ScalarSelect {
                        condition,
                        when_true,
                        when_false,
                    } => {
                        visit_expression_calls($access(condition), visitor);
                        visit_expression_calls($access(when_true), visitor);
                        visit_expression_calls($access(when_false), visitor);
                    }
                    ExpressionKind::Strict { left, right, .. } => {
                        visit_expression_calls($access(left), visitor);
                        visit_expression_calls($access(right), visitor);
                    }
                    ExpressionKind::CpuSupports(_)
                    | ExpressionKind::Atomic(_)
                    | ExpressionKind::RegisterAccess { .. }
                    | ExpressionKind::TheoremApplication { .. }
                    | ExpressionKind::SavedSubject(_)
                    | ExpressionKind::TestMembership { .. }
                    | ExpressionKind::Integer(_)
                    | ExpressionKind::WideInteger(_)
                    | ExpressionKind::Float(_)
                    | ExpressionKind::Boolean(_)
                    | ExpressionKind::Zero
                    | ExpressionKind::MachineValue { .. }
                    | ExpressionKind::ByteLiteral(_)
                    | ExpressionKind::StorageLocation { .. }
                    | ExpressionKind::PackedInteger { .. }
                    | ExpressionKind::ByteSequencePredicate { .. }
                    | ExpressionKind::ScalarApplication { .. }
                    | ExpressionKind::ByteElement { .. }
                    | ExpressionKind::ByteWordLoad { .. }
                    | ExpressionKind::CpuHint { .. }
                    | ExpressionKind::ByteWordStore { .. }
                    | ExpressionKind::CollectionSubslice { .. }
                    | ExpressionKind::CollectionFixedArray { .. }
                    | ExpressionKind::CollectionView { .. }
                    | ExpressionKind::Array { .. }
                    | ExpressionKind::Index { .. }
                    | ExpressionKind::Slot(_)
                    | ExpressionKind::Payload { .. }
                    | ExpressionKind::IsCase { .. }
                    | ExpressionKind::Match { .. }
                    | ExpressionKind::Block { .. }
                    | ExpressionKind::Not(_)
                    | ExpressionKind::BitwiseNot(_)
                    | ExpressionKind::IntegerBitOp { .. }
                    | ExpressionKind::ShortCircuit { .. }
                    | ExpressionKind::EstablishAccessReference { .. }
                    | ExpressionKind::Referent(_)
                    | ExpressionKind::NativeBorrow { .. }
                    | ExpressionKind::EstablishActivationClaim { .. }
                    | ExpressionKind::ReleaseActivationClaim { .. }
                    | ExpressionKind::NativeCodeLayout { .. }
                    | ExpressionKind::MachineAddress { .. } => {}
                }
            }


        }
    };
}
call_walk!(read_calls, Arc::as_ref);
call_walk!(rewrite_calls, Arc::make_mut, mut);

/// Per-slot metadata stored contiguously in `SlotScope::slots`.
struct SlotEntry {
    value_type: ValueType,
    /// Nullary case known at immutable bindings, including aliases.
    static_case: Option<usize>,
    borrowed: Option<language_core::ReferenceAccess>,
    /// Scalar/record locals that need addressable stack storage.
    homed: bool,
    mutable: bool,
    /// Proof/erased bindings; runtime reads outside `erased_context` are rejected.
    erased: bool,
    lifetime: Option<Arc<str>>,
    domain: Option<symbol_resolved_trees::side_table::SymbolId>,
}

impl SlotEntry {
    fn new(value_type: ValueType) -> Self {
        Self {
            value_type,
            static_case: None,
            borrowed: None,
            homed: false,
            mutable: false,
            erased: false,
            lifetime: None,
            domain: None,
        }
    }
}

/// Flat binding table mapping local/parameter `SymbolId`s and names to Stage 05 body slots
/// (zero `HashMap`/`BTreeMap`), reset-and-reused across machines.
#[derive(Default)]
pub(crate) struct SlotScope {
    slots: Vec<SlotEntry>,
    // Sparse side-lists keyed by slot index.
    markers: Vec<(usize, domain_indices::Marker)>,
    openings: Vec<(usize, crate::read::field_openings::FieldOpening)>,
    implementation_regions: Vec<(usize, Vec<Arc<str>>)>,
    // Append-only lexical lookup stacks; scanned in reverse so inner bindings shadow outer ones.
    symbol_slots: Vec<(u32, usize)>,
    name_slots: Vec<(Arc<str>, usize)>,
}

impl SlotScope {
    fn reset_for_formals(&mut self, signature: &Signature) {
        self.slots.clear();
        self.slots
            .extend(
                signature
                    .parameters
                    .iter()
                    .enumerate()
                    .map(|(position, &value_type)| {
                        let mut entry = SlotEntry::new(value_type);
                        entry.erased = signature.is_erased(position);
                        entry
                    }),
            );
        for borrowed in signature.borrowed.iter() {
            if let Some(entry) = self.slots.get_mut(borrowed.position) {
                entry.borrowed = Some(borrowed.access);
            }
        }
        self.markers.clear();
        self.openings.clear();
        self.implementation_regions.clear();
        self.symbol_slots.clear();
        self.name_slots.clear();
    }

    fn bind_formal(&mut self, slot: usize, symbol_id: Option<u32>, name: impl Into<Arc<str>>) {
        if let Some(symbol_id) = symbol_id
            && symbol_id != 0
        {
            self.symbol_slots.push((symbol_id, slot));
        }
        self.name_slots.push((name.into(), slot));
    }

    fn slot_types(&self) -> Vec<ValueType> {
        self.slots.iter().map(|entry| entry.value_type).collect()
    }

    fn slot_names(&self) -> Vec<String> {
        let mut names = vec![String::new(); self.slots.len()];
        for (name, slot) in &self.name_slots {
            if let Some(entry) = names.get_mut(*slot)
                && entry.is_empty()
            {
                *entry = name.as_ref().to_owned();
            }
        }
        names
    }

    pub(super) fn push_local(
        &mut self,
        value_type: ValueType,
        symbol_id: Option<u32>,
        name: impl Into<Arc<str>>,
    ) -> usize {
        let slot = self.slots.len();
        self.slots.push(SlotEntry::new(value_type));
        self.bind_formal(slot, symbol_id, name);
        slot
    }

    pub(super) fn is_erased(&self, slot: usize) -> bool {
        self.slots.get(slot).is_some_and(|entry| entry.erased)
    }

    fn mark_erased(&mut self, slot: usize) {
        if let Some(entry) = self.slots.get_mut(slot) {
            entry.erased = true;
        }
    }

    fn set_lifetime(&mut self, slot: usize, lifetime: Option<impl Into<Arc<str>>>) {
        if let Some(entry) = self.slots.get_mut(slot) {
            entry.lifetime = lifetime.map(Into::into);
        }
    }

    fn slot_lifetime(&self, slot: usize) -> Option<&str> {
        self.slots
            .get(slot)
            .and_then(|entry| entry.lifetime.as_deref())
    }

    pub(super) fn slot_count(&self) -> usize {
        self.slots.len()
    }

    pub(super) fn slot_type(&self, slot: usize) -> Option<ValueType> {
        self.slots.get(slot).map(|entry| entry.value_type)
    }

    pub(super) fn set_slot_type(&mut self, slot: usize, value_type: ValueType) {
        self.slots[slot].value_type = value_type;
    }

    pub(super) fn static_case(&self, slot: usize) -> Option<usize> {
        self.slots.get(slot).and_then(|entry| entry.static_case)
    }

    pub(super) fn set_static_case(&mut self, slot: usize, case: Option<usize>) {
        self.slots[slot].static_case = case;
    }

    pub(super) fn name_for_slot(&self, slot: usize) -> Option<&str> {
        self.name_slots
            .iter()
            .find_map(|(name, bound)| (*bound == slot).then_some(name.as_ref()))
    }

    fn set_domain(
        &mut self,
        slot: usize,
        domain: Option<symbol_resolved_trees::side_table::SymbolId>,
    ) {
        if let Some(entry) = self.slots.get_mut(slot) {
            entry.domain = domain;
        }
    }

    fn domain_of(&self, slot: usize) -> Option<symbol_resolved_trees::side_table::SymbolId> {
        self.slots.get(slot).and_then(|entry| entry.domain)
    }

    fn mark_homed(&mut self, slot: usize) {
        if let Some(entry) = self.slots.get_mut(slot) {
            entry.homed = true;
        }
    }

    fn mark_mutable(&mut self, slot: usize) {
        if let Some(entry) = self.slots.get_mut(slot) {
            entry.mutable = true;
        }
    }

    fn mark_borrowed(&mut self, slot: usize, access: language_core::ReferenceAccess) {
        if let Some(entry) = self.slots.get_mut(slot) {
            entry.borrowed = Some(access);
        }
    }

    pub(super) fn clear_borrowed(&mut self, slot: usize) {
        self.slots[slot].borrowed = None;
    }

    pub(super) fn is_borrowed(&self, slot: usize) -> bool {
        self.slots
            .get(slot)
            .is_some_and(|entry| entry.borrowed.is_some())
    }

    fn borrowed_access(&self, slot: usize) -> Option<language_core::ReferenceAccess> {
        self.slots.get(slot).and_then(|entry| entry.borrowed)
    }

    pub(super) fn is_homed(&self, slot: usize) -> bool {
        self.slots.get(slot).is_some_and(|entry| entry.homed)
    }

    pub(super) fn is_mutable(&self, slot: usize) -> bool {
        self.slots.get(slot).is_some_and(|entry| entry.mutable)
    }

    fn lookup_symbol(&self, symbol_id: u32) -> Option<usize> {
        if symbol_id == 0 {
            return None;
        }
        self.symbol_slots
            .iter()
            .rev()
            .find_map(|&(bound_sym, slot)| (bound_sym == symbol_id).then_some(slot))
    }

    pub(super) fn lookup_name(&self, name: &str) -> Option<usize> {
        self.name_slots
            .iter()
            .rev()
            .find_map(|(bound_name, slot)| (bound_name.as_ref() == name).then_some(*slot))
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum SumCaseExclusion {
    Live,
    DefaultDomain,
    NamedDomain,
}

struct DomainSubstitution<'ctx> {
    subject: Expression,
    indices: Vec<(&'ctx str, Expression)>,
}

pub(super) struct BodyLowerer<'a, 'ctx> {
    pub(super) context: BodyContext<'a, 'ctx>,
    pub(super) signatures: &'a IdTable<MachineId, Signature>,
    pub(super) source: MachineSource,
    state_index: usize,
    pub(super) machine_id: MachineId,
    pub(super) active_spec: Option<SpecId>,
    active_synthetic_spec: Option<usize>,
    pub(super) spec_type_args: &'a [u32],
    pub(super) scope: &'a mut SlotScope,
    evidence: super::indexed::EvidenceScope,
    has_result: bool,
    pub(super) result_type: Option<ValueType>,
    return_type: syntax_trees::types::TypeReferenceHandle,
    return_reference_access: Option<language_core::ReferenceAccess>,
    saved_subjects: &'a mut Vec<(Handle<MatchSubjectCapture>, Expression)>,
    pub(super) collected_calls: &'a mut Vec<SideTableCallSite>,
    pub(super) names: &'a mut crate::MachineNames,
    self_substitution: Option<DomainSubstitution<'ctx>>,
    active_domains: Vec<&'ctx str>, // Cycle guard (capped at depth 64) for domain membership expansion.
    statement_handles: &'a [StatementHandle], // Current state's statements for lazy borrow-name analysis.
    borrowed_local_names: Option<Vec<&'ctx str>>, // Lazily collected locals whose address or borrow is taken in this state.
    active_dispatch_case: Option<usize>, // Enclosing sum case index inside a dispatch/match arm.
    active_pattern_case: Option<(ExpressionHandle, usize)>, // Case-headed `let` subject + case index.
    pub(super) assembly_target_requirement: language_core::inline_assembly::AsmTargetApplicability,
    pub(super) assembly_verbatim: bool,
    skip_top_level_const_fold: bool, // True once for `const` initializers so Stage 06 checks `data requires`.
    erased_context: bool, // Permits reading `erased_slots` inside witness/erased-argument lowering.
    allow_mutable_omission: bool, // True only for direct RHS of mutable binding or assignment.
    data_access_mode: super::access::DataAccessMode, // Active read/write mode for default-domain `data` access rules.
    block_floor: Option<usize>, // Slot count on entry to an expression block; assignments below it use `Store`.
    open_generic_layout_slots: Vec<(
        symbol_resolved_trees::side_table::SymbolId,
        terminal_psi::LayoutMeasurement,
        usize,
    )>,
    pub(super) has_selected_call: bool,
}

fn lower_single_machine(
    mut context: BodyContext<'_, '_>,
    signatures: &IdTable<MachineId, Signature>,
    plan: LoweredMachinePlan,
    signature: &Signature,
    scratch: &mut BodyLoweringScratch,
    collected_calls: &mut Vec<SideTableCallSite>,
) -> (
    bool,
    Vec<(MachineId, usize, ValueType)>,
    Checked<(Body, Option<Ranking>)>,
) {
    let machine_declaration = match context.machine_decl(plan.source) {
        Some(decl) => decl,
        None => {
            return (
                context.needs_serial_intern(),
                Vec::new(),
                Err(Unserved::Machine("planned machine source is not a Machine")
                    .at_machine(plan.machine_id)),
            );
        }
    };

    scratch.reset_for_machine(signature);
    let bare_machine_name = machine_declaration.name.as_str(context.syntax);
    scratch.names.machine = match plan.source {
        super::context::MachineSource::ConformanceMember {
            conformance_item, ..
        }
        | super::context::MachineSource::TraitDefault {
            conformance_item, ..
        } => {
            if let syntax_trees::item::Item::Conformance(conformance) =
                context.syntax.items.item(conformance_item)
            {
                let owner = conformance
                    .alias
                    .as_ref()
                    .unwrap_or(&conformance.trait_name)
                    .as_str(context.syntax);
                format!("{owner}::{bare_machine_name}").into_boxed_str()
            } else {
                Box::from(bare_machine_name)
            }
        }
        _ => Box::from(bare_machine_name),
    };
    scratch.names.declared = Some(machine_declaration.name.source_span());
    let (requires_texts, ensures_texts) = match &mut context {
        BodyContext::Mutable(mutable_context) => {
            mutable_context.take_machine_contract_texts(plan.machine_id)
        }
        BodyContext::ReadOnly {
            context: read_only_context,
            ..
        } => read_only_context.clone_machine_contract_texts(plan.machine_id),
    };
    scratch.names.requires = requires_texts;
    scratch.names.ensures = ensures_texts;
    if context
        .indexed
        .theorems
        .iter()
        .any(|row| row.0 == plan.machine_id)
        || super::structural_laws::is_direct_proof_citation(&context, machine_declaration)
    {
        if let Some(state) = context.machine_state(plan.source, plan.state_index) {
            for &param_handle in context.syntax.items.state_parameters(state.parameters) {
                let param = context.syntax.items.state_parameter(param_handle);
                scratch
                    .names
                    .formals
                    .push(Box::from(param.name.as_str(context.syntax)));
            }
            for type_param in context
                .syntax
                .items
                .type_parameters(machine_declaration.type_parameters)
            {
                if matches!(
                    type_param.kind,
                    syntax_trees::item::TypeParameterKind::Value { .. }
                ) && !super::contracts::is_theorem_type_parameter(&context, type_param)
                {
                    scratch
                        .names
                        .formals
                        .push(Box::from(type_param.name.as_str(context.syntax)));
                }
            }
        }
        return (
            false,
            Vec::new(),
            Ok((
                Body {
                    assembly_target_requirement: Default::default(),
                    assembly_verbatim: false,
                    slots: signature.parameters.clone(),
                    statements: std::sync::Arc::from([]),
                    has_selected_call: false,
                },
                None,
            )),
        );
    }

    let Some(state) = context.machine_state(plan.source, plan.state_index) else {
        scratch.record_machine_watermarks();
        return (
            false,
            Vec::new(),
            Ok((
                Body {
                    assembly_target_requirement: Default::default(),
                    assembly_verbatim: false,
                    slots: std::sync::Arc::from(scratch.scope.slot_types()),
                    statements: std::sync::Arc::from([]),
                    has_selected_call: false,
                },
                None,
            )),
        );
    };
    let state_name = state.name.as_str(context.syntax);
    scratch.names.state = if state_name.is_empty() {
        Box::from("entry")
    } else {
        Box::from(state_name)
    };
    scratch
        .spec_type_args
        .extend_from_slice(context.plan_type_args(&plan));

    let parameter_handles = context.syntax.items.state_parameters(state.parameters);
    for (position, &param_handle) in parameter_handles.iter().enumerate() {
        let param = context.syntax.items.state_parameter(param_handle);
        let parameter_name = param.name.as_str(context.syntax);
        scratch.names.formals.push(Box::from(parameter_name));
        scratch
            .scope
            .bind_formal(position, None, parameter_name.to_owned());
        if param.is_mutable {
            scratch.scope.mark_mutable(position);
        }
        let dom = context.semantic_domain_for_type_reference(param.type_reference);
        scratch.scope.set_domain(position, dom);
        scratch.scope.set_lifetime(
            position,
            reference_lifetime_name(context.syntax, param.type_reference),
        );
        let regions = context.implementation_regions(param.type_reference);
        if !regions.is_empty() {
            scratch
                .scope
                .implementation_regions
                .push((position, regions));
        }
    }
    if let Some(spec_index) = plan.synthetic_spec
        && let Some(spec) = context.synthetic_conformance_specs.get(spec_index)
        && !spec.symbolic_const_params.is_empty()
    {
        for (offset, (const_name, _)) in spec.symbolic_const_params.iter().enumerate() {
            let slot_position = parameter_handles.len() + offset;
            scratch.names.formals.push(Box::from(const_name.as_ref()));
            scratch
                .scope
                .bind_formal(slot_position, None, const_name.clone());
        }
    }
    let value_tparams: Vec<String> = context
        .syntax
        .items
        .type_parameters(machine_declaration.type_parameters)
        .iter()
        .filter(|tp| {
            matches!(tp.kind, syntax_trees::item::TypeParameterKind::Value { .. })
                && !super::contracts::is_theorem_type_parameter(&context, tp)
        })
        .map(|tp| tp.name.as_str(context.syntax).to_owned())
        .collect();
    if !value_tparams.is_empty() && signature.parameters.len() >= value_tparams.len() {
        let base_position = signature.parameters.len() - value_tparams.len();
        for (offset, value_name) in value_tparams.into_iter().enumerate() {
            scratch.names.formals.push(Box::from(value_name.as_str()));
            scratch
                .scope
                .bind_formal(base_position + offset, None, value_name);
        }
    }

    scratch.ranking_subject_handles.extend_from_slice(
        context
            .syntax
            .expressions
            .expression_handles(machine_declaration.ranking_subjects),
    );
    let ranking_view_name: Option<String> = context
        .syntax
        .items
        .identifier_path_members(machine_declaration.ranking_view)
        .last()
        .map(|ident| ident.as_str(context.syntax).to_owned());
    scratch.ranking_view_arg_handles.extend_from_slice(
        context
            .syntax
            .expressions
            .expression_handles(machine_declaration.ranking_view_arguments),
    );
    let ranking_range_handle = machine_declaration.ranking_range;
    scratch
        .statement_handles
        .extend_from_slice(context.syntax.items.statements(state.statements));
    let assembly_target_requirement = state.assembly_target_requirement;
    let assembly_verbatim = state.assembly_verbatim;

    let return_reference_access = match signature.result {
        Some(ValueType::Record(rec_id, _, _)) => {
            match context.records.get(rec_id).map(|record| &record.shape) {
                Some(StorageShape::Reference { access, .. }) => match access {
                    terminal_psi::StructuralAccess::SharedBorrow => {
                        Some(language_core::ReferenceAccess::Shared)
                    }
                    terminal_psi::StructuralAccess::MutableBorrow => {
                        Some(language_core::ReferenceAccess::Mutable)
                    }
                    terminal_psi::StructuralAccess::WriteOnlyBorrow => {
                        Some(language_core::ReferenceAccess::WriteOnly)
                    }
                    terminal_psi::StructuralAccess::Owned => None,
                },
                _ => None,
            }
        }
        _ => None,
    };

    // Match EvidenceScope::new's activation condition before requesting mutation.
    let needs_evidence = !context.indexed.records.is_empty() && (
parameter_handles.iter().any(|&handle| super::indexed::family(&context, context.syntax.items.state_parameter(handle).type_reference).is_some())
|| context.syntax.items.statements(state.statements).iter().any(|&handle| matches!(context.syntax.statements.statement(handle), StatementNode::LocalData(local) if super::indexed::family(&context, context.syntax.statements.local_data(*local).type_reference).is_some())));
    let evidence = if !needs_evidence {
        super::indexed::EvidenceScope::default()
    } else {
        let evidence_res = match context.as_mut_or_defer(plan.machine_id) {
            Ok(mutable_context) => super::indexed::EvidenceScope::new(
                mutable_context,
                plan.machine_id,
                machine_declaration,
                state,
            ),
            Err(err) => Err(err),
        };
        match evidence_res {
            Ok(scope) => scope,
            Err(err) => return (context.needs_serial_intern(), Vec::new(), Err(err)),
        }
    };
    let (needs_serial_intern, qualified_arguments, lowered) = {
        let mut lowerer = BodyLowerer {
            context,
            evidence,
            signatures,
            source: plan.source,
            state_index: plan.state_index,
            machine_id: plan.machine_id,
            active_spec: plan.spec_id,
            active_synthetic_spec: plan.synthetic_spec,
            spec_type_args: &scratch.spec_type_args,
            scope: &mut scratch.scope,
            has_result: signature.result.is_some(),
            result_type: signature.result,
            return_type: state.return_type,
            return_reference_access,
            saved_subjects: &mut scratch.saved_subjects,
            collected_calls,
            names: &mut scratch.names,
            self_substitution: None,
            active_domains: Vec::new(),
            statement_handles: &scratch.statement_handles,
            borrowed_local_names: None,
            active_dispatch_case: None,
            active_pattern_case: None,
            assembly_target_requirement,
            assembly_verbatim,
            skip_top_level_const_fold: false,
            erased_context: false,
            allow_mutable_omission: false,
            data_access_mode: super::access::DataAccessMode::Read,
            block_floor: None,
            open_generic_layout_slots: Vec::new(),
            has_selected_call: false,
        };

        let lowered = lower_machine_body_with_lowerer(
            &mut lowerer,
            machine_declaration,
            state,
            parameter_handles,
            signature,
            ranking_view_name.as_deref(),
            ranking_range_handle,
            &scratch.ranking_subject_handles,
            &scratch.ranking_view_arg_handles,
            &scratch.statement_handles,
        );
        let needs_serial = lowerer.context.needs_serial_intern();
        let qualified_args = lowerer.context.take_qualified_arguments();
        (needs_serial, qualified_args, lowered)
    };
    if !needs_serial_intern && lowered.is_ok() {
        scratch.record_machine_watermarks();
    }
    (needs_serial_intern, qualified_arguments, lowered)
}

#[allow(clippy::too_many_arguments)]
fn lower_machine_body_with_lowerer<'a, 'ctx>(
    lowerer: &mut BodyLowerer<'a, 'ctx>,
    machine_declaration: &'ctx syntax_trees::item::Machine,
    state: &'ctx syntax_trees::item::State,
    parameter_handles: &[syntax_trees::item::StateParameterHandle],
    signature: &Signature,
    ranking_view_name: Option<&str>,
    ranking_range_handle: ExpressionHandle,
    ranking_subject_handles: &[ExpressionHandle],
    ranking_view_arg_handles: &[ExpressionHandle],
    statement_handles: &[StatementHandle],
) -> Checked<(Body, Option<Ranking>)> {
    for (position, &handle) in parameter_handles.iter().enumerate() {
        let parameter = lowerer.context.syntax.items.state_parameter(handle);
        if let Some(&value) = signature.parameters.get(position) {
            lowerer.bind_package_names(position, parameter.type_reference, value)?;
        }
    }

    let ranking = if !ranking_subject_handles.is_empty() {
        let mut fixed_bounds = Vec::new();
        let measures = match (ranking_view_name, ranking_subject_handles) {
            (Some("BoundedDistance"), &[lower_handle, upper_handle]) => {
                let mut lower_expr = lowerer.lower_expression(lower_handle)?;
                let mut upper_expr = lowerer.lower_expression(upper_handle)?;
                if let Some(target_ty) = lower_expr
                    .result
                    .and_then(ValueType::scalar)
                    .map(ValueType::plain)
                    && upper_expr.result != Some(target_ty)
                {
                    lowerer.coerce_literal_expression(upper_handle, &mut upper_expr, target_ty);
                }
                if let Some(target_ty) = upper_expr
                    .result
                    .and_then(ValueType::scalar)
                    .map(ValueType::plain)
                    && lower_expr.result != Some(target_ty)
                {
                    lowerer.coerce_literal_expression(lower_handle, &mut lower_expr, target_ty);
                }
                vec![ranking_distance(lower_expr, upper_expr)]
            }
            (Some("IncreasingTo"), &[cursor_handle]) if ranking_view_arg_handles.len() == 1 => {
                let cursor_expression = lowerer.lower_expression(cursor_handle)?;
                let limit_handle = ranking_view_arg_handles[0];
                let mut limit_expr = lowerer.lower_expression(limit_handle)?;
                if let Some(target_ty) = cursor_expression
                    .result
                    .and_then(ValueType::scalar)
                    .map(ValueType::plain)
                    && limit_expr.result != Some(target_ty)
                {
                    lowerer.coerce_literal_expression(limit_handle, &mut limit_expr, target_ty);
                }
                fixed_bounds.push(limit_expr.clone());
                vec![ranking_distance(cursor_expression, limit_expr)]
            }
            (Some("SliceLength" | "Length"), &[subject_handle]) => {
                let subject_expression = lowerer.lower_expression(subject_handle)?;
                let source = subject_expression.source;
                let u64_ty = ValueType::plain(ScalarType::Integer(
                    IntegerType::new(IntegerSign::Unsigned, 64).expect("u64"),
                ));
                vec![Expression::new(
                    ExpressionKind::CollectionMeasure {
                        base: std::sync::Arc::new(subject_expression),
                        measure: crate::declaration_selection::CollectionMeasure::Length,
                    },
                    Some(u64_ty),
                    source,
                )]
            }
            _ => {
                if !machine_declaration.ranking_view.is_empty()
                    && ranking_subject_handles.len() == 1
                    && let Some(measures) = lower_user_measure_ranking(
                        lowerer,
                        machine_declaration.ranking_view,
                        ranking_subject_handles[0],
                    )?
                {
                    measures
                } else {
                    let mut lowered = Vec::with_capacity(ranking_subject_handles.len());
                    for &measure_handle in ranking_subject_handles {
                        lowered.push(lowerer.lower_expression(measure_handle)?);
                    }
                    lowered
                }
            }
        };
        let range = if ranking_range_handle.is_valid()
            && let ExpressionNode::Range(range_node) = *lowerer
                .context
                .syntax
                .expressions
                .expression(ranking_range_handle)
        {
            let mut lower = lowerer.lower_expression(range_node.start)?;
            let mut upper = lowerer.lower_expression(range_node.end)?;
            if measures.len() == 1
                && let Some(measure_ty) = measures[0].result
            {
                if lower.result != Some(measure_ty) {
                    lowerer.coerce_literal_expression(range_node.start, &mut lower, measure_ty);
                }
                if upper.result != Some(measure_ty) {
                    lowerer.coerce_literal_expression(range_node.end, &mut upper, measure_ty);
                }
            }
            Some(std::sync::Arc::new(RankRange {
                lower,
                upper,
                upper_inclusive: range_node.end_inclusive,
            }))
        } else {
            None
        };
        Some(Ranking {
            measures: std::sync::Arc::from(measures),
            fixed_bounds: std::sync::Arc::from(fixed_bounds),
            range,
        })
    } else {
        None
    };

    let statement_count = statement_handles.len();
    let mut lowered_statements = Vec::with_capacity(statement_count);
    lowerer.names.fall_off = statement_count;
    for (index, &statement_handle) in statement_handles.iter().enumerate() {
        if lowerer.context.needs_serial_intern() {
            return Err(lowerer.context.defer_to_serial(lowerer.machine_id));
        }
        let is_tail = index + 1 == statement_count;
        let first = lowered_statements.len();
        lowerer.lower_statement(statement_handle, is_tail, &mut lowered_statements)?;
        if lowerer.context.needs_serial_intern() {
            return Err(lowerer.context.defer_to_serial(lowerer.machine_id));
        }
        // A single written statement can emit several arms and temporaries.
        // Keep its ordinal before partitioning changes the lowered sequence.
        let is_dispatch = matches!(
            lowerer
                .context
                .syntax
                .statements
                .statement(statement_handle),
            StatementNode::Dispatch(_)
        );
        let mut dispatch_arm_index = 0usize;
        for statement in &lowered_statements[first..] {
            if let Statement::Dispatch { arms, default, .. } = statement {
                // The dispatch occupies the statement slot. Its exit arms follow it.
                for (arm_index, (target, source)) in arms
                    .iter()
                    .map(|(_, target, source)| (target, source))
                    .chain(default.iter().map(|(target, source)| (target, source)))
                    .enumerate()
                {
                    if !matches!(target, Target::Crash(_))
                        && let Some(span) = source.span()
                    {
                        lowerer.names.exits.push((span, index + 1 + arm_index));
                    }
                }
            }
            if let Statement::Arm { source, target, .. } = statement {
                let statement_index = if is_dispatch {
                    let position = index + 1 + dispatch_arm_index;
                    dispatch_arm_index += 1;
                    position
                } else {
                    index
                };
                if !matches!(target, Target::Crash(_))
                    && let Some(span) = source.span()
                {
                    lowerer.names.exits.push((span, statement_index));
                }
            }
        }
    }
    let expected = lowerer.context.implementation_regions(state.return_type);
    if !expected.is_empty() {
        for statement in &lowered_statements {
            if let Statement::Arm {
                target: Target::Value(value),
                ..
            } = statement
            {
                lowerer.check_implementation_regions(value, &expected)?;
            }
        }
    }
    if let Some(ValueType::Record(expected_record, expected_qual, _)) = signature.result {
        let expected_referent = match lowerer
            .context
            .records
            .get(expected_record)
            .map(|record| &record.shape)
        {
            Some(StorageShape::Reference { referent, .. }) => Some(*referent),
            _ => None,
        };
        for statement in &lowered_statements {
            if let Statement::Arm {
                target: Target::Value(value),
                ..
            } = statement
            {
                if let (Some(expected), Some(actual)) = (signature.result, value.result)
                    && let Some(detail) = lowerer.context.const_argument_mismatch(expected, actual)
                {
                    return Err(crate::reject(lowerer.machine_id, value.source, detail));
                }
                let (actual_domains_opt, is_borrow_referent) = if let Some(referent) =
                    expected_referent
                {
                    if let ExpressionKind::Borrow { place, .. } = &value.kind
                        && let Some(ValueType::Record(place_record, place_qual, _)) = place.result
                        && place_record == referent
                    {
                        (Some(place_qual.domains), true)
                    } else if let Some(ValueType::Record(actual_record, actual_qual, _)) =
                        value.result
                        && actual_record == expected_record
                    {
                        (Some(actual_qual.domains), true)
                    } else {
                        (None, false)
                    }
                } else if let Some(ValueType::Record(actual_record, actual_qual, _)) = value.result
                    && actual_record == expected_record
                {
                    (Some(actual_qual.domains), false)
                } else {
                    (None, false)
                };
                if let Some(actual_domains) = actual_domains_opt
                    && actual_domains != expected_qual.domains
                {
                    let exposes_hidden_type = actual_domains.members().any(|domain| {
                        !expected_qual.domains.contains(domain)
                            && domain.declaration.generation() == 2
                            && lowerer
                                .context
                                .generic_access_domains
                                .get(domain.identity.0.saturating_sub(1) as usize)
                                .is_some_and(|(_, canonical_args, _, _)| {
                                    canonical_args.iter().any(|arg| {
                                        let super::context::CanonicalGenericArg::Raw(raw) = arg
                                        else {
                                            return false;
                                        };
                                        typed_trees::side_table::TypeId::new(*raw)
                                            .and_then(|ty| lowerer.context.typed.type_pool.row(ty))
                                            .is_some_and(|row| {
                                                row.kind
                                                    == typed_trees::side_table::TypeKind::GenericParam
                                                    && (lowerer
                                                        .context
                                                        .some_witness_for_owner_param(
                                                            row.data_first,
                                                            row.data_second as usize,
                                                        )
                                                        .is_some()
                                                        || lowerer.context.syntax.root_items().any(
                                                            |item| {
                                                                matches!(
                                                                    item,
                                                                    syntax_trees::item::Item::Data(
                                                                        data
                                                                    ) if lowerer
                                                                        .context
                                                                        .syntax
                                                                        .items
                                                                        .type_parameters(
                                                                            data.type_parameters
                                                                        )
                                                                        .iter()
                                                                        .any(|param| {
                                                                            matches!(
                                                                                param.kind,
                                                                                syntax_trees::item::TypeParameterKind::SomeType
                                                                            ) && lowerer
                                                                                .context
                                                                                .resolved
                                                                                .parameter_symbol(
                                                                                    param
                                                                                        .name
                                                                                        .source_span()
                                                                                )
                                                                                .map(
                                                                                    symbol_resolved_trees::side_table::SymbolId::raw
                                                                                )
                                                                                == Some(
                                                                                    row.data_first
                                                                                )
                                                                        })
                                                                )
                                                            },
                                                        ))
                                            })
                                    })
                                })
                    });
                    if exposes_hidden_type {
                        return Err(crate::reject(
                            lowerer.machine_id,
                            value.source,
                            "returned value exposes a hidden type outside its package opening",
                        ));
                    }
                    let carrier = super::contracts::carrier_name_for_type_reference(
                        &lowerer.context,
                        state.return_type,
                    )
                    .unwrap_or_else(|| "value".to_owned());
                    let format_domains =
                        |domains| lowerer.context.format_domain_set(domains, &carrier);
                    let body_owner = lowerer.names.machine.clone();
                    let subject = if is_borrow_referent {
                        "the borrow's referent type declares"
                    } else {
                        "the machine's result declares"
                    };
                    let detail = match (actual_domains.is_empty(), expected_qual.domains.is_empty())
                    {
                        (true, false) => format!(
                            "this value's type carries no domain and {subject} {} while reading the body of `{body_owner}`",
                            format_domains(expected_qual.domains),
                        ),
                        (false, true) => format!(
                            "this value's type carries {} and {subject} no domain while reading the body of `{body_owner}`",
                            format_domains(actual_domains),
                        ),
                        _ => format!(
                            "this value's type carries {} and {subject} {} while reading the body of `{body_owner}`",
                            format_domains(actual_domains),
                            format_domains(expected_qual.domains),
                        ),
                    };
                    return Err(crate::reject(lowerer.machine_id, value.source, detail));
                }
            }
        }
    }

    partition_common_transfers(&lowerer.context, &mut lowered_statements);
    let slot_names = lowerer.scope.slot_names();
    for statement in &lowered_statements {
        record_statement_bindings(statement, &slot_names, lowerer.names);
        record_value_exits(statement, &mut lowerer.names.exits);
    }
    let body_slots = lowerer.scope.slot_types();
    let assembly_target_requirement = lowerer.assembly_target_requirement;
    let assembly_verbatim = lowerer.assembly_verbatim;
    let has_selected_call = lowerer.has_selected_call;

    Ok((
        Body {
            assembly_target_requirement,
            assembly_verbatim,
            slots: std::sync::Arc::from(body_slots),
            statements: std::sync::Arc::from(lowered_statements),
            has_selected_call,
        },
        ranking,
    ))
}

// An owned field moved on every outgoing edge consumes its enclosing record.
// Open that record once, leaving cleanup of the remaining fields to custody.
fn partition_common_transfers(context: &SideTableContext<'_>, statements: &mut Vec<Statement>) {
    let Some(first) = statements
        .iter()
        .position(|statement| matches!(statement, Statement::Arm { .. }))
    else {
        return;
    };
    let mut common: Option<Vec<(usize, Expression)>> = None;
    for statement in &statements[first..] {
        let Statement::Arm {
            target: Target::Value(value),
            ..
        } = statement
        else {
            return;
        };
        let moved = transferred_owners(context, value);
        if let Some(previous) = &mut common {
            previous.retain(|(slot, _)| moved.iter().any(|(other, _)| slot == other));
        } else {
            common = Some(moved);
        }
    }
    let Some(mut common) = common.filter(|owners| !owners.is_empty()) else {
        return;
    };
    // Only the last binding of each slot flows to the arms. Scan its moves
    // once, opening the wrapper before the first sibling leaves it.
    let mut openings = Vec::new();
    let mut positions = vec![first; common.len()];
    for (index, statement) in statements[..first].iter().enumerate().rev() {
        let stop = match statement {
            Statement::Bind { slot, .. } => Some((*slot, true)),
            Statement::Decompose { subject } => match subject.kind {
                ExpressionKind::Slot(slot) => Some((slot, false)),
                _ => None,
            },
            _ => None,
        };
        if let Some((slot, needs_opening)) = stop
            && let Some(owner) = common.iter().position(|(candidate, _)| *candidate == slot)
        {
            let (_, subject) = common.swap_remove(owner);
            let position = positions.swap_remove(owner);
            if needs_opening {
                openings.push((position, subject));
            }
            if common.is_empty() {
                break;
            }
        }
        let value = match statement {
            Statement::Store { value, .. }
            | Statement::Bind { value, .. }
            | Statement::Evaluate {
                expression: value, ..
            } => value,
            Statement::AssemblyRegister { .. }
            | Statement::RegisterAccess { .. }
            | Statement::GlobalDescriptorTable { .. }
            | Statement::FxState { .. }
            | Statement::PrivilegeExit { .. }
            | Statement::AssemblyGraph { .. }
            | Statement::Observe { .. }
            | Statement::CaptureReference { .. }
            | Statement::Witness { .. }
            | Statement::Declare { .. }
            | Statement::Decompose { .. }
            | Statement::ProveCase { .. }
            | Statement::Dispatch { .. }
            | Statement::Arm { .. } => continue,
        };
        for (slot, _) in transferred_owners(context, value) {
            if let Some(owner) = common.iter().position(|(candidate, _)| *candidate == slot) {
                positions[owner] = index;
            }
        }
    }
    openings.extend(
        positions
            .into_iter()
            .zip(common.into_iter().map(|(_, subject)| subject)),
    );
    openings.sort_by_key(|(position, _)| *position);
    for (position, subject) in openings.into_iter().rev() {
        statements.insert(position, Statement::Decompose { subject });
    }
}

fn transferred_owners(
    context: &SideTableContext<'_>,
    value: &Expression,
) -> Vec<(usize, Expression)> {
    let mut pending = vec![value];
    let mut moved = Vec::new();
    while let Some(expression) = pending.pop() {
        match &expression.kind {
            ExpressionKind::Case { fields, .. } | ExpressionKind::Record { fields, .. } => {
                pending.extend(fields.iter().map(|(_, value)| value))
            }
            ExpressionKind::Call { arguments, .. } => pending.extend(arguments.iter()),
            ExpressionKind::Field { base, .. } => {
                if let ExpressionKind::Slot(slot) = base.kind
                    && let Some(ValueType::Record(record, ..)) = expression.result
                    && context
                        .records
                        .get(record)
                        .is_some_and(|definition| !definition.is_copyable())
                    && let Some(ValueType::Record(owner, ..)) = base.result
                    && context.records.get(owner).is_some_and(|definition| {
                        matches!(definition.shape, StorageShape::Record(_))
                            && definition.cleanup.is_none()
                    })
                    && !moved.iter().any(|(known, _)| *known == slot)
                {
                    moved.push((slot, base.as_ref().clone()));
                }
            }
            ExpressionKind::CpuSupports(_)
            | ExpressionKind::Atomic(_)
            | ExpressionKind::RegisterAccess { .. }
            | ExpressionKind::TheoremApplication { .. }
            | ExpressionKind::SavedSubject(_)
            | ExpressionKind::TestMembership { .. }
            | ExpressionKind::Integer(_)
            | ExpressionKind::WideInteger(_)
            | ExpressionKind::Float(_)
            | ExpressionKind::Boolean(_)
            | ExpressionKind::Zero
            | ExpressionKind::MachineValue { .. }
            | ExpressionKind::ByteLiteral(_)
            | ExpressionKind::StorageLocation { .. }
            | ExpressionKind::CollectionMeasure { .. }
            | ExpressionKind::PackedInteger { .. }
            | ExpressionKind::ByteSequencePredicate { .. }
            | ExpressionKind::ScalarApplication { .. }
            | ExpressionKind::ByteElement { .. }
            | ExpressionKind::ByteWordLoad { .. }
            | ExpressionKind::CpuHint { .. }
            | ExpressionKind::ByteWordStore { .. }
            | ExpressionKind::CollectionSubslice { .. }
            | ExpressionKind::CollectionFixedArray { .. }
            | ExpressionKind::CollectionView { .. }
            | ExpressionKind::Array { .. }
            | ExpressionKind::Index { .. }
            | ExpressionKind::Slot(_)
            | ExpressionKind::OwnedTemporary { .. }
            | ExpressionKind::Payload { .. }
            | ExpressionKind::IsCase { .. }
            | ExpressionKind::Match { .. }
            | ExpressionKind::Block { .. }
            | ExpressionKind::Strict { .. }
            | ExpressionKind::Not(_)
            | ExpressionKind::BitwiseNot(_)
            | ExpressionKind::IntegerBitOp { .. }
            | ExpressionKind::Cast(_)
            | ExpressionKind::Requalify(_)
            | ExpressionKind::ScalarSelect { .. }
            | ExpressionKind::ScalarClassify(_)
            | ExpressionKind::ScalarDeclassify { .. }
            | ExpressionKind::ReclassifyStorage(_)
            | ExpressionKind::Establish { .. }
            | ExpressionKind::RequireValueIndices { .. }
            | ExpressionKind::ShortCircuit { .. }
            | ExpressionKind::Borrow { .. }
            | ExpressionKind::EstablishAccessReference { .. }
            | ExpressionKind::Referent(_)
            | ExpressionKind::NativeBorrow { .. }
            | ExpressionKind::EstablishActivationClaim { .. }
            | ExpressionKind::ReleaseActivationClaim { .. }
            | ExpressionKind::NativeCodeLayout { .. }
            | ExpressionKind::MachineAddress { .. } => {}
        }
    }
    moved
}

impl<'a, 'ctx> BodyLowerer<'a, 'ctx> {
    pub(super) fn origin_for_expression(&self, handle: ExpressionHandle) -> SourceOrigin {
        if handle.is_valid() {
            let span = self.context.syntax.expressions.source_span(handle);
            SourceOrigin::of(span)
        } else {
            SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent)
        }
    }

    fn expression_value_type(&mut self, handle: ExpressionHandle) -> Checked<Option<ValueType>> {
        // Local and formal slots already carry their specialized ValueType from
        // signature/statement lowering; reuse it directly rather than re-lowering
        // a template TypeId that omits symbolic const-expression arguments.
        if let ExpressionNode::Name {
            members,
            application: None,
        } = *self.context.syntax.expressions.expression(handle)
        {
            if let Some(symbol_id) = self
                .context
                .effective_expression_symbol(self.active_spec, handle)
                && let Some(slot) = self.scope.lookup_symbol(symbol_id.raw())
                && let Some(slot_type) = self.scope.slot_type(slot)
            {
                return Ok(Some(slot_type));
            }
            if let [ident] = self
                .context
                .syntax
                .expressions
                .identifier_path_members(members)
                && let Some(slot) = self.scope.lookup_name(ident.as_str(self.context.syntax))
                && let Some(slot_type) = self.scope.slot_type(slot)
            {
                return Ok(Some(slot_type));
            }
        }
        // A field's storage type belongs to the instantiated receiver. Lowering its
        // template in the enclosing machine would use the wrong const arguments.
        if matches!(
            self.context.syntax.expressions.expression(handle),
            ExpressionNode::Member(_)
        ) && let Some(field_type) = self
            .context
            .effective_expression_type(self.active_spec, handle)
            && matches!(
                self.context.typed.type_pool.kind(field_type),
                Some(
                    typed_trees::side_table::TypeKind::Array
                        | typed_trees::side_table::TypeKind::GenericInstance
                )
            )
        {
            return Ok(None);
        }
        let Some(raw_type_id) = self
            .context
            .effective_expression_type(self.active_spec, handle)
        else {
            return Ok(None);
        };
        let concrete_type_id =
            substitute_generic_param_type(&self.context, raw_type_id, self.spec_type_args);
        if let ExpressionNode::StructLiteral(literal_handle) =
            self.context.syntax.expressions.expression(handle)
            && self
                .context
                .syntax
                .expressions
                .struct_literal(*literal_handle)
                .application_type
                .is_valid()
        {
            let literal = self
                .context
                .syntax
                .expressions
                .struct_literal(*literal_handle);
            let app_type_id = self
                .context
                .type_reference_type(literal.application_type)
                .map(|ty| substitute_generic_param_type(&self.context, ty, self.spec_type_args))
                .unwrap_or(concrete_type_id);
            return self.context.lower_type_for_reference(
                self.machine_id,
                literal.application_type,
                app_type_id,
                self.spec_type_args,
            );
        }
        self.context
            .lower_type(self.machine_id, concrete_type_id, self.spec_type_args)
    }

    fn boundary_call_site_scope(&self) -> super::context::BoundaryCallSiteScope {
        if let Some(spec_id) = self.active_spec {
            super::context::BoundaryCallSiteScope::Spec(spec_id)
        } else if let Some(synthetic_index) = self.active_synthetic_spec {
            super::context::BoundaryCallSiteScope::SyntheticConformance(synthetic_index)
        } else {
            super::context::BoundaryCallSiteScope::Unspecialized
        }
    }

    pub(super) fn lower_expression(&mut self, handle: ExpressionHandle) -> Checked<Expression> {
        self.lower_expression_into(handle, Default::default(), None, false)
    }

    // Only the outer call at a statement, binding, transition subject or
    // terminal position may suspend. Its operands are ordinary expressions.
    fn lower_suspension_root(&mut self, handle: ExpressionHandle) -> Checked<Expression> {
        self.lower_expression_into(handle, Default::default(), None, true)
    }

    // A shared loan needs a stable root even when folding produced a value.
    // Preserve existing places so projections still borrow the original storage.
    fn is_constant_borrow_root(&self, mut handle: ExpressionHandle) -> bool {
        let expressions = &self.context.syntax.expressions;
        while handle.is_valid() {
            match expressions.expression(handle) {
                ExpressionNode::Member(member_handle) => {
                    handle = expressions.member(*member_handle).receiver
                }
                ExpressionNode::Indexed(indexed) => handle = indexed.collection,
                ExpressionNode::Name { members, .. } => {
                    let path = expressions.identifier_path_members(*members);
                    if let [ident] = path {
                        let name = ident.as_str(self.context.syntax);
                        if self.scope.lookup_name(name).is_some() {
                            return false;
                        }
                    }
                    return self
                        .context
                        .effective_expression_symbol(self.active_spec, handle)
                        .and_then(|sym| self.context.item_for_symbol(sym.raw()))
                        .is_some_and(|item| {
                            matches!(
                                self.context.syntax.items.item(item),
                                syntax_trees::item::Item::Const(_)
                            )
                        });
                }
                _ => return false,
            }
        }
        false
    }

    fn shared_borrow_place(
        &mut self,
        target: ExpressionHandle,
        mut place: Expression,
    ) -> Expression {
        match &mut place.kind {
            ExpressionKind::Slot(_)
            | ExpressionKind::SavedSubject(_)
            | ExpressionKind::Referent(_)
            | ExpressionKind::OwnedTemporary { .. }
            | ExpressionKind::Requalify(_)
            | ExpressionKind::ScalarSelect { .. }
            | ExpressionKind::ScalarClassify(_)
            | ExpressionKind::ScalarDeclassify { .. }
            | ExpressionKind::ReclassifyStorage(_)
            | ExpressionKind::Establish { .. }
            | ExpressionKind::RequireValueIndices { .. } => {
                return place;
            }
            ExpressionKind::Field { base, .. }
            | ExpressionKind::Index { base, .. }
            | ExpressionKind::ByteElement { base, .. }
            | ExpressionKind::Payload { base, .. }
            | ExpressionKind::CollectionView { base, .. }
            | ExpressionKind::CollectionSubslice { base, .. } => {
                let placeholder = Expression {
                    call_context: None,
                    result: None,
                    source: base.source,
                    kind: ExpressionKind::Zero,
                };
                let inner = std::mem::replace(Arc::make_mut(base), placeholder);
                *Arc::make_mut(base) = self.shared_borrow_place(target, inner);
                return place;
            }
            ExpressionKind::CpuSupports(_)
            | ExpressionKind::Atomic(_)
            | ExpressionKind::RegisterAccess { .. }
            | ExpressionKind::TheoremApplication { .. }
            | ExpressionKind::TestMembership { .. }
            | ExpressionKind::Integer(_)
            | ExpressionKind::WideInteger(_)
            | ExpressionKind::Float(_)
            | ExpressionKind::Boolean(_)
            | ExpressionKind::Zero
            | ExpressionKind::MachineValue { .. }
            | ExpressionKind::ByteLiteral(_)
            | ExpressionKind::StorageLocation { .. }
            | ExpressionKind::CollectionMeasure { .. }
            | ExpressionKind::PackedInteger { .. }
            | ExpressionKind::ByteSequencePredicate { .. }
            | ExpressionKind::ScalarApplication { .. }
            | ExpressionKind::ByteWordLoad { .. }
            | ExpressionKind::CpuHint { .. }
            | ExpressionKind::ByteWordStore { .. }
            | ExpressionKind::CollectionFixedArray { .. }
            | ExpressionKind::Array { .. }
            | ExpressionKind::Record { .. }
            | ExpressionKind::Case { .. }
            | ExpressionKind::IsCase { .. }
            | ExpressionKind::Match { .. }
            | ExpressionKind::Block { .. }
            | ExpressionKind::Strict { .. }
            | ExpressionKind::Not(_)
            | ExpressionKind::BitwiseNot(_)
            | ExpressionKind::IntegerBitOp { .. }
            | ExpressionKind::Cast(_)
            | ExpressionKind::ShortCircuit { .. }
            | ExpressionKind::Borrow { .. }
            | ExpressionKind::EstablishAccessReference { .. }
            | ExpressionKind::NativeBorrow { .. }
            | ExpressionKind::EstablishActivationClaim { .. }
            | ExpressionKind::ReleaseActivationClaim { .. }
            | ExpressionKind::NativeCodeLayout { .. }
            | ExpressionKind::MachineAddress { .. }
            | ExpressionKind::Call { .. } => {}
        }
        if let ExpressionKind::Borrow { access, .. } = place.kind
            && let Some(referent_type) = place.result
        {
            let structural_access = match access {
                language_core::ReferenceAccess::Shared => {
                    terminal_psi::StructuralAccess::SharedBorrow
                }
                language_core::ReferenceAccess::Mutable => {
                    terminal_psi::StructuralAccess::MutableBorrow
                }
                language_core::ReferenceAccess::WriteOnly => {
                    terminal_psi::StructuralAccess::WriteOnlyBorrow
                }
            };
            if let Ok(reference_record_id) = self.context.intern_reference_record(
                self.machine_id,
                referent_type,
                structural_access,
            ) {
                let reference_qualification = referent_type.qualification();
                let reference_regions = match referent_type {
                    ValueType::Record(_, _, regions) => regions,
                    _ => Default::default(),
                };
                place.result = Some(ValueType::Record(
                    reference_record_id,
                    reference_qualification,
                    reference_regions,
                ));
            }
        }
        let scalar_home = match place.result {
            Some(ValueType::Scalar(scalar, qualification)) => Some(
                self.context
                    .intern_scalar_element_record(scalar, qualification),
            ),
            _ => None,
        };
        Expression {
            call_context: None,
            result: place.result,
            source: place.source,
            kind: ExpressionKind::OwnedTemporary {
                occurrence: target.into(),
                value: std::sync::Arc::new(place),
                scalar_home,
            },
        }
    }

    fn lower_collection_index(&mut self, handle: ExpressionHandle) -> Checked<Expression> {
        let saved_access_mode = self.data_access_mode;
        self.data_access_mode = super::access::DataAccessMode::Read;
        let index_result = self.lower_expression(handle);
        self.data_access_mode = saved_access_mode;
        let index = index_result?;
        let index_type = ValueType::plain(ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 64).expect("u64"),
        ));
        if index.result != Some(index_type)
            && matches!(
                index.result.and_then(ValueType::scalar),
                Some(ScalarType::Integer(_))
            )
        {
            return Ok(Expression {
                call_context: None,
                source: index.source,
                kind: ExpressionKind::Cast(std::sync::Arc::new(index)),
                result: Some(index_type),
            });
        }
        Ok(index)
    }
}

#[cfg(test)]
mod parallel_tests {
    use super::*;
    use crate::side_table_lowering::test_inputs::*;
    use source_text::SourceId;
    use symbol_resolved_trees::side_table::SymbolId;
    use syntax_trees::{
        SyntaxTrees,
        expression::{TableStructLiteral, TableStructLiteralField},
        types::{FixedArrayLength, TypeReferenceNode},
    };
    use typed_trees::side_table::{FixedArrayExtent, REFERENCE_ACCESS_SHARED};

    fn compare(syntax: &SyntaxTrees, bundle: &SideTableBundle) -> Checked<SideTableScratchStats> {
        let run = |workers| {
            worker_budget::ExecutionBudget::with_workers(workers)
                .unwrap()
                .run(|| bundle.lower_compilation(syntax, None, Default::default()))
        };
        let serial = run(1);
        let parallel = run(16);
        assert_eq!(serial.as_ref().err(), parallel.as_ref().err());
        let serial = serial?;
        let parallel = parallel?;
        assert_eq!(serial.calls, parallel.calls);
        assert_eq!(
            terminal_codec::encode_module(&serial.elaboration.module).unwrap(),
            terminal_codec::encode_module(&parallel.elaboration.module).unwrap()
        );
        assert_eq!(
            format!("{:?}", serial.elaboration),
            format!("{:?}", parallel.elaboration)
        );
        Ok(parallel.scratch_stats)
    }

    #[test]
    fn qualified_generic_calls_and_declarations_encode_identically() {
        use prepared_source::side_table::PreparedCallTarget;
        use syntax_trees::item::{DomainDefinition, Item, TypeParameterKind};
        use typed_trees::side_table::TypeKind;
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let scalar = make_named_type(&mut syntax, "u64");
        let qualified = make_constrained_type(&mut syntax, scalar, "Count", 2);
        let domain = syntax.push_root_item(Item::Domain(DomainDefinition {
            name: make_identifier("Count", 1),
            target_type: scalar,
            ..Default::default()
        }));
        let generic = make_named_type(&mut syntax, "T");
        let mut machine = total_machine(make_identifier("consume", 10));
        machine.type_parameters =
            push_type_parameters(&mut syntax, &[("T", 18, TypeParameterKind::Type)]);
        let parameter = make_state_parameter(&mut syntax, "input", 20, generic);
        let parameters = push_parameters(&mut syntax, &[parameter]);
        let zero = integer(&mut syntax, 0);
        let statements = expression_body(&mut syntax, zero);
        let callee = push_machine(&mut syntax, machine, parameters, scalar, statements);
        let mut calls = Vec::new();
        for ordinal in 0..256 {
            let offset = 64 * (ordinal + 1);
            let argument_type = if ordinal < 128 { scalar } else { qualified };
            let parameter = make_state_parameter(&mut syntax, "value", offset + 8, argument_type);
            let parameters = push_parameters(&mut syntax, &[parameter]);
            let name = make_name_expression(&mut syntax, &["consume"]);
            let value = make_name_expression(&mut syntax, &["value"]);
            let call = make_call_with_arguments(
                &mut syntax,
                name,
                make_identifier("consume", offset + 16),
                &[value],
            );
            let statements = expression_body(&mut syntax, call);
            let caller = push_machine(
                &mut syntax,
                total_machine(make_identifier(&format!("caller{ordinal}"), offset)),
                parameters,
                scalar,
                statements,
            );
            calls.push((caller, name, value, call));
        }
        let mut bundle = SideTableBundle::new(&syntax, 512);
        let domain_symbol = SymbolId::new(1).unwrap();
        let callee_symbol = SymbolId::new(2).unwrap();
        bundle.bind_items(&[(domain, domain_symbol), (callee, callee_symbol)]);
        assert!(bundle.resolved.bind_constraint_domain(
            &bundle.dense_index,
            qualified,
            0,
            domain_symbol
        ));
        let parameter = bundle
            .typed
            .type_pool
            .intern(TypeKind::GenericParam, 400, 0, 0);
        bundle.bind_types(&[
            (scalar, TypeId::U64),
            (qualified, TypeId::U64),
            (generic, parameter),
        ]);
        bundle.bind_expression_type(zero, TypeId::U64);
        let spec_id = bundle
            .prepared
            .register_specialization(2, 1, false, &[TypeId::U64.raw()], 0, 1)
            .unwrap();
        for (slot, (caller, name, value, call)) in calls.into_iter().enumerate() {
            let symbol = SymbolId::new(slot as u32 + 3).unwrap();
            bundle.bind_item(caller, symbol);
            bundle.bind_expression_symbol(name, callee_symbol);
            bundle.bind_expression_types(&[(value, TypeId::U64), (call, TypeId::U64)]);
            let base = bundle.dense_index.expression_slot(name).unwrap();
            let call_slot = bundle.dense_index.expression_slot(call).unwrap();
            let caller_spec = bundle
                .prepared
                .register_monomorphic_specialization(
                    symbol.raw(),
                    slot as u32 + 2,
                    false,
                    base,
                    call_slot - base + 1,
                )
                .unwrap();
            assert!(bundle.prepared.record_closed_call(
                caller_spec,
                call_slot - base,
                PreparedCallTarget::Machine { spec_id }
            ));
        }
        let run = |workers| {
            worker_budget::ExecutionBudget::with_workers(workers)
                .unwrap()
                .run(|| bundle.lower_compilation(&syntax, None, Default::default()))
                .unwrap()
                .elaboration
                .module
        };
        let serial = run(1);
        // The two qualifications must have caused a second concrete callee.
        assert_eq!(serial.machines.len(), 258);
        let encoded = terminal_codec::encode_module(&serial).unwrap();
        for workers in [4, 16] {
            let module = run(workers);
            assert_eq!(encoded, terminal_codec::encode_module(&module).unwrap());
            assert_eq!(serial, module);
        }
    }

    #[test]
    fn qualified_argument_hits_keep_first_seen_order_across_chunks() {
        use semantic_vocabulary::{IntegerSign, IntegerType};
        let target = MachineId::new(1).unwrap();
        let origin = SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
        let types = [64, 8, 32].map(|width| {
            ValueType::plain(ScalarType::Integer(
                IntegerType::new(IntegerSign::Unsigned, width).unwrap(),
            ))
        });
        let mut bodies = arena::IdTable::default();
        for slot in 0..263 {
            let actual = types[if slot < 80 {
                0
            } else if slot < 250 {
                1
            } else {
                2
            }];
            let argument = Expression::new(ExpressionKind::Zero, Some(actual), origin);
            let expression = Expression::new(
                ExpressionKind::Call {
                    callee: CallTarget::Machine(target),
                    required_contract: None,
                    static_reach_binding: None,
                    static_reach_arguments: Arc::from([]),
                    forwarded_binders: Arc::from([]),
                    proof_arguments: Arc::from([]),
                    arguments: Arc::from([argument]),
                    designated: None,
                },
                None,
                origin,
            );
            bodies.push(Body {
                assembly_target_requirement: Default::default(),
                assembly_verbatim: false,
                slots: Arc::from([]),
                has_selected_call: false,
                statements: Arc::from([Statement::Evaluate {
                    expression,
                    discards_result: true,
                }]),
            });
        }
        for workers in [1, 4, 16] {
            let mut targets = [(target, vec![0], Vec::new())];
            let callers = worker_budget::ExecutionBudget::with_workers(workers)
                .unwrap()
                .run(|| observe_qualified_arguments(&bodies, &mut targets, workers));
            assert_eq!(targets[0].2, types);
            assert!(callers.iter().eq(bodies.iter().map(|(id, _)| id)));
        }
    }

    #[test]
    fn overlapping_specialized_body_types_keep_plan_order() {
        use syntax_trees::item::TypeParameterKind;
        use typed_trees::side_table::TypeKind;
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let generic = make_named_type(&mut syntax, "T");
        let lengths = [3, 1, 2];
        let mut inputs = Vec::new();
        for ordinal in 0..260 {
            let mut machine = total_machine(make_identifier(
                &format!("identity{ordinal}"),
                ordinal * 64 + 1,
            ));
            machine.type_parameters = push_type_parameters(
                &mut syntax,
                &[("T", ordinal * 64 + 12, TypeParameterKind::Type)],
            );
            let parameter = make_state_parameter(&mut syntax, "value", 1, generic);
            let parameters = push_parameters(&mut syntax, &[parameter]);
            let elements: Vec<_> = (0..lengths[ordinal % lengths.len()])
                .map(|_| make_name_expression(&mut syntax, &["value"]))
                .collect();
            let handles = syntax
                .expressions
                .insert_expression_handles(elements.iter().copied());
            let literal = syntax
                .expressions
                .insert(ExpressionNode::ArrayLiteral(handles));
            let local = make_local_data(
                &mut syntax,
                "copies",
                20,
                Default::default(),
                literal,
                false,
            );
            let value = make_name_expression(&mut syntax, &["value"]);
            let tail = expression_statement(&mut syntax, value);
            let statements = push_statements(&mut syntax, &[local, tail]);
            let item = push_machine(&mut syntax, machine, parameters, generic, statements);
            inputs.push((item, elements, literal, value));
        }
        let mut bundle = SideTableBundle::new(&syntax, 512);
        let pool = &mut bundle.typed.type_pool;
        let parameter = pool.intern(TypeKind::GenericParam, 80, 0, 0);
        let arrays = lengths.map(|length| {
            pool.intern_array(parameter, FixedArrayExtent::Literal(length))
                .unwrap()
        });
        bundle.bind_type(generic, parameter);
        for (slot, (item, elements, literal, value)) in inputs.into_iter().enumerate() {
            let symbol = SymbolId::new(slot as u32 + 1).unwrap();
            bundle.bind_item(item, symbol);
            let base = bundle.dense_index.expression_slot(elements[0]).unwrap();
            let last = bundle.dense_index.expression_slot(value).unwrap();
            let argument = [TypeId::U64, TypeId::U32][slot % 2];
            let spec = bundle
                .prepared
                .register_specialization(
                    symbol.raw(),
                    slot as u32,
                    false,
                    &[argument.raw()],
                    base,
                    last - base + 1,
                )
                .unwrap();
            for element in elements.into_iter().chain([value]) {
                bundle.bind_expression_type(element, parameter);
                let offset = bundle.dense_index.expression_slot(element).unwrap() - base;
                assert!(
                    bundle
                        .prepared
                        .set_specialized_type(spec, offset, argument.raw())
                );
            }
            let array = arrays[slot % arrays.len()];
            bundle.bind_expression_type(literal, array);
            let offset = bundle.dense_index.expression_slot(literal).unwrap() - base;
            assert!(
                bundle
                    .prepared
                    .set_specialized_type(spec, offset, array.raw())
            );
        }
        let run = |workers| {
            worker_budget::ExecutionBudget::with_workers(workers)
                .unwrap()
                .run(|| bundle.lower_compilation(&syntax, None, Default::default()))
                .unwrap()
        };
        let serial = run(1).elaboration.module;
        assert!(serial.types.structural_types.len() >= 6);
        for workers in [4, 16] {
            let output = run(workers);
            assert_eq!(output.scratch_stats.read_only_completed, 260);
            let module = output.elaboration.module;
            assert_eq!(serial.types, module.types);
            assert_eq!(serial, module);
            assert_eq!(
                terminal_codec::encode_module(&serial).unwrap(),
                terminal_codec::encode_module(&module).unwrap()
            );
        }
    }

    #[test]
    fn read_only_typed_locals_and_imported_literals() {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let scalar = make_named_type(&mut syntax, "u64");
        let data = push_single_field_data(
            &mut syntax,
            make_identifier_in("Point", SourceId(2), 1),
            make_identifier_in("x", SourceId(2), 7),
            scalar,
        );
        let point = make_named_type(&mut syntax, "Point");
        let array = make_fixed_array_type(&mut syntax, scalar, FixedArrayLength::Literal(4));
        let slice = syntax.type_references.insert(TypeReferenceNode::Slice {
            element_type: scalar,
        });
        let view = make_reference_type(&mut syntax, slice, language_core::ReferenceAccess::Shared);
        let reference =
            make_reference_type(&mut syntax, scalar, language_core::ReferenceAccess::Shared);
        let mut inputs = Vec::new();
        for ordinal in 0..40 {
            let mut parameters = Vec::new();
            let mut statements = Vec::new();
            let mut expressions = Vec::new();
            for (name, ty) in [("items", array), ("view", view), ("borrow", reference)] {
                parameters.push(make_state_parameter(&mut syntax, name, 1, ty));
                let value = make_name_expression(&mut syntax, &[name]);
                expressions.push(value);
                statements.push(make_local_data(
                    &mut syntax,
                    &format!("copy_{name}"),
                    12,
                    ty,
                    value,
                    false,
                ));
            }
            let value = integer(&mut syntax, 42);
            let fields = syntax
                .expressions
                .insert_struct_fields([TableStructLiteralField {
                    qualifier: None,
                    name: make_identifier("x", 18),
                    value,
                }]);
            let literal = syntax.expressions.insert_struct_literal_expression(
                TableStructLiteral {
                    zero_omitted_fields: false,
                    application_type: point,
                    constructor_name: make_identifier("Point", 14),
                    fields,
                },
                Default::default(),
            );
            statements.push(make_local_data(
                &mut syntax,
                "point",
                20,
                point,
                literal,
                false,
            ));
            let number = integer(&mut syntax, 17);
            statements.push(make_local_data(
                &mut syntax,
                "answer",
                28,
                scalar,
                number,
                false,
            ));
            let tail = make_name_expression(&mut syntax, &["answer"]);
            statements.push(expression_statement(&mut syntax, tail));
            let parameters = push_parameters(&mut syntax, &parameters);
            let body = push_statements(&mut syntax, &statements);
            let item = push_machine(
                &mut syntax,
                total_machine(make_identifier(&format!("read{ordinal}"), ordinal * 64 + 1)),
                parameters,
                scalar,
                body,
            );
            inputs.push((item, expressions, literal, [value, number, tail]));
        }
        use syntax_trees::item::{ConformanceItem, ConformanceMember, Item, State, StateSignature};
        let method_name = make_identifier("measure", 1);
        let parameter = make_state_parameter(&mut syntax, "value", 1, scalar);
        let parameters = push_parameters(&mut syntax, &[parameter]);
        let value = make_name_expression(&mut syntax, &["value"]);
        let statements = expression_body(&mut syntax, value);
        let state = syntax.items.insert_state(&State {
            name: method_name.clone(),
            parameters,
            return_type: scalar,
            statements,
            ..Default::default()
        });
        let states = push_states(&mut syntax, &[state]);
        let member = syntax
            .items
            .append_conformance_member(ConformanceMember::Machine(syntax_trees::item::Machine {
                states,
                ..total_machine(method_name.clone())
            }));
        let (owner, _) = push_single_signature_trait(
            &mut syntax,
            make_identifier("Measure", 1),
            false,
            StateSignature {
                name: method_name,
                parameters,
                return_type: scalar,
                ..Default::default()
            },
        );
        let conformance = syntax.push_root_item(Item::Conformance(ConformanceItem {
            is_public: true,
            trait_name: make_identifier("Measure", 1),
            members: arena::HandleSpan::from_parts(member, 1),
            ..Default::default()
        }));
        let mut bundle = SideTableBundle::new(&syntax, 128);
        let owner_symbol = SymbolId::new(50).unwrap();
        let member_symbol = SymbolId::new(51).unwrap();
        let conformance_symbol = SymbolId::new(52).unwrap();
        bundle.bind_item(owner, owner_symbol);
        bundle.bind_item(conformance, conformance_symbol);
        bundle
            .resolved
            .conformance_traits
            .push((conformance_symbol, owner_symbol));
        bundle
            .resolved
            .bind_conformance_member(conformance_symbol, 0, member_symbol);
        bundle.bind_expression_type(value, TypeId::U64);
        bundle.bind_item(data, SymbolId::new(1).unwrap());
        let pool = &mut bundle.typed.type_pool;
        let record = pool.intern_data(1);
        let array_id = pool
            .intern_array(TypeId::U64, FixedArrayExtent::Literal(4))
            .unwrap();
        let slice_id = pool.intern_slice(TypeId::U64);
        let view_id = pool.intern_reference(slice_id, REFERENCE_ACCESS_SHARED);
        let reference_id = pool.intern_reference(TypeId::U64, REFERENCE_ACCESS_SHARED);
        bundle.bind_types(&[
            (scalar, TypeId::U64),
            (point, record),
            (array, array_id),
            (view, view_id),
            (slice, slice_id),
            (reference, reference_id),
        ]);
        for (slot, (item, expressions, literal, scalars)) in inputs.into_iter().enumerate() {
            bundle.bind_item(item, SymbolId::new(slot as u32 + 2).unwrap());
            for (expression, ty) in expressions
                .into_iter()
                .zip([array_id, view_id, reference_id])
            {
                bundle.bind_expression_type(expression, ty);
            }
            bundle.bind_expression_type(literal, record);
            for expression in scalars {
                bundle.bind_expression_type(expression, TypeId::U64);
            }
        }
        let stats = compare(&syntax, &bundle).unwrap();
        assert_eq!(stats.read_only_completed, 41);
        assert_eq!(stats.deferred_count, 0);
    }

    #[test]
    fn new_float_boundaries_defer_in_slot_order_and_invalid_bodies_agree() {
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let scalar = make_named_type(&mut syntax, "f64");
        let mut inputs = Vec::new();
        for ordinal in 0..32 {
            let parameter = make_state_parameter(&mut syntax, "value", 1, scalar);
            let parameters = push_parameters(&mut syntax, &[parameter]);
            let left = make_name_expression(&mut syntax, &["value"]);
            let right = make_name_expression(&mut syntax, &["value"]);
            let operator = if ordinal % 2 == 0 {
                BinaryOperator::Add
            } else {
                BinaryOperator::Multiply
            };
            let sum = make_binary(&mut syntax, operator, left, right);
            let body = expression_body(&mut syntax, sum);
            let item = push_machine(
                &mut syntax,
                total_machine(make_identifier(
                    &format!("compute{ordinal}"),
                    ordinal * 32 + 1,
                )),
                parameters,
                scalar,
                body,
            );
            inputs.push((item, [left, right, sum]));
        }
        let mut bundle = SideTableBundle::new(&syntax, 64);
        bundle.bind_type(scalar, TypeId::F64);
        for (slot, (item, expressions)) in inputs.iter().enumerate() {
            bundle.bind_item(*item, SymbolId::new(slot as u32 + 1).unwrap());
            for &expression in expressions {
                bundle.bind_expression_type(expression, TypeId::F64);
            }
        }
        let stats = compare(&syntax, &bundle).unwrap();
        assert_eq!(stats.deferred_count, 32);
        assert_eq!(stats.read_only_completed, 0);
        bundle.bind_expression_type(inputs[1].1[2], TypeId::new(999999).unwrap());
        assert!(compare(&syntax, &bundle).is_err());
    }

    #[test]
    fn parallel_pass4_contracts_and_lock_free_contract_texts_agree_across_workers() {
        use syntax_trees::item::{CapabilityContract, CapabilityContractKind, ProofFact};
        let mut syntax = SyntaxTrees::new(SourceId(1));
        let scalar = make_named_type(&mut syntax, "u64");
        let mut inputs = Vec::new();
        for ordinal in 0..96 {
            let parameter = make_state_parameter(&mut syntax, "value", 1, scalar);
            let parameters = push_parameters(&mut syntax, &[parameter]);
            let left = make_name_expression(&mut syntax, &["value"]);
            let zero = integer(&mut syntax, 0);
            let predicate = make_binary(&mut syntax, BinaryOperator::Greater, left, zero);
            let fact = syntax
                .items
                .append_proof_fact(ProofFact::Expression(predicate));
            let contract = syntax.items.append_capability_contract(CapabilityContract {
                kind: CapabilityContractKind::Requires,
                keyword_source_span: None,
                binding: None,
                facts: arena::HandleSpan::from_parts(fact, 1),
            });
            let mut machine = total_machine(make_identifier(
                &format!("checked_identity{ordinal}"),
                ordinal * 32 + 1,
            ));
            machine.contracts = arena::HandleSpan::from_parts(contract, 1);
            let body_value = make_name_expression(&mut syntax, &["value"]);
            let body = expression_body(&mut syntax, body_value);
            let item = push_machine(&mut syntax, machine, parameters, scalar, body);
            inputs.push((item, left, zero, predicate, body_value));
        }
        let mut bundle = SideTableBundle::new(&syntax, 256);
        bundle.bind_type(scalar, TypeId::U64);
        for (slot, (item, left, zero, predicate, body_value)) in inputs.into_iter().enumerate() {
            let symbol = SymbolId::new(slot as u32 + 1).unwrap();
            bundle.bind_item(item, symbol);
            bundle.bind_expression_type(left, TypeId::U64);
            bundle.bind_expression_type(zero, TypeId::U64);
            bundle.bind_expression_type(predicate, TypeId::BOOL);
            bundle.bind_expression_type(body_value, TypeId::U64);
            let base = bundle.dense_index.expression_slot(body_value).unwrap();
            let _ = bundle
                .prepared
                .register_specialization(symbol.raw(), slot as u32, false, &[], base, 1)
                .unwrap();
        }
        let run = |workers| {
            worker_budget::ExecutionBudget::with_workers(workers)
                .unwrap()
                .run(|| bundle.lower_compilation(&syntax, None, Default::default()))
                .unwrap()
        };
        let serial = run(1);
        assert_eq!(serial.elaboration.module.machines.len(), 96);
        for workers in [4, 8] {
            let parallel = run(workers);
            assert_eq!(parallel.elaboration.module, serial.elaboration.module);
            for slot in 1..=96u64 {
                let id = MachineId::new(slot).unwrap();
                assert_eq!(
                    parallel.elaboration.names.get(id),
                    serial.elaboration.names.get(id)
                );
                assert!(
                    !parallel
                        .elaboration
                        .names
                        .get(id)
                        .expect("machine names")
                        .requires
                        .is_empty()
                );
            }
            assert_eq!(parallel.scratch_stats.read_only_completed, 96);
            assert_eq!(parallel.scratch_stats.deferred_count, 0);
        }
    }
}
