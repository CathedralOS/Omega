//! Stage 05 machine body lowering directly from frozen `SyntaxTrees` and Stage 02–04
//! additive side-tables into `crate::body::Body` (zero AST cloning).

mod active_visitation;
mod coverage;
mod domain_indices;
mod observations;
mod packages;
mod recasts;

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
use terminal_check_tables::{Checked, Construct};
use typed_trees::side_table::TypeId;

use super::context::{LoweredMachinePlan, MachineSource, ResolvedSideTableCall, SideTableContext};
use super::declarations::substitute_generic_param_type;
use crate::body::{
    ArmGuard, AssemblyGraphBlock, AssemblyGraphExit, AtomicAccess, AtomicOperation, Body,
    CallTarget, CaseSelector, CollectionContract, Expression, ExpressionKind, MatchOperand, Policy,
    RankRange, Ranking, Selector, Signature, Statement, StorageShape, Strict, Target, ValueType,
};
use crate::{SourceOrigin, Unserved, refuse};

/// Source call-site `(machine, path, span)` captured during side-table body lowering.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableCallSite {
    pub machine: MachineId,
    pub path: String,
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

/// Telemetry from Stage 05's reset-and-reuse per-machine body lowering scratch buffers.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct SideTableScratchStats {
    pub machines_lowered: usize,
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
        return Err(refuse(
            machine_id,
            Construct::Machine,
            Unserved::Machine("missing signature for const initializer check"),
        ));
    };
    scratch.reset_for_machine(signature);
    let mut collected_calls = Vec::new();
    let mut lowerer = BodyLowerer {
        context,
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
        borrowed_local_names: Vec::new(),
        active_dispatch_case: None,
        assembly_target_requirement: Default::default(),
        skip_top_level_const_fold: true,
        erased_context: false,
        block_floor: None,
    };
    let expr = lowerer.lower_expression(initializer)?;
    let source = expr.source;
    let body_slots = lowerer.scope.slots.clone();
    Ok(Body {
        assembly_target_requirement: Default::default(),
        slots: body_slots,
        statements: vec![Statement::Arm {
            guard: ArmGuard::Always,
            target: Target::Value(expr),
            source,
        }],
    })
}

pub(crate) fn lower_machine_bodies(
    context: &mut SideTableContext<'_>,
    signatures: &mut IdTable<MachineId, Signature>,
    collected_calls: &mut Vec<SideTableCallSite>,
    names: &mut terminal_check_tables::CheckingRows<MachineId, crate::MachineNames>,
) -> Checked<(IdTable<MachineId, Body>, SideTableScratchStats)> {
    let mut bodies: IdTable<MachineId, Body> = IdTable::default();
    let mut scratch = BodyLoweringScratch::default();
    let plans = context.machine_plans.clone();

    for &plan in &plans {
        if let Some(signature) = signatures.get(plan.machine_id) {
            super::indexed::prepare(context, plan, signature)?;
        }
    }
    for plan in plans {
        let signature = signatures
            .get(plan.machine_id)
            .ok_or_else(|| {
                refuse(
                    plan.machine_id,
                    Construct::Machine,
                    Unserved::Machine("missing lowered signature for planned machine"),
                )
            })?
            .clone();
        let plan_overrides = context.plan_const_overrides(&plan).to_vec();
        let prev_const_overrides =
            std::mem::replace(&mut context.active_const_overrides, plan_overrides);
        let lowered_result = lower_single_machine(
            context,
            signatures,
            plan,
            &signature,
            &mut scratch,
            collected_calls,
        );
        context.active_const_overrides = prev_const_overrides;
        let (body, ranking) = lowered_result?;
        if let (Some(ranking_clause), Some(sig_mut)) =
            (ranking, signatures.get_mut(plan.machine_id))
        {
            sig_mut.ranking = Some(ranking_clause);
        }
        let pushed_id = bodies.push(body);
        names.push(std::mem::take(&mut scratch.names));
        debug_assert_eq!(pushed_id, plan.machine_id);
    }

    // Specialization type IDs identify carriers. Restore the exact qualification
    // of an inferred bare type parameter on its declaration and storage slot.
    // When the same generic specialization is called with different domain
    // qualifications (e.g. `drop(raw: Claim)` and `drop(claim: Claim in Issued)`),
    // clone the specialization per distinct qualification set and retarget the
    // matching call sites so every call delivers its formal's exact domains.
    if !context.qualified_arguments.is_empty() {
        let mut affected_targets: Vec<MachineId> = context
            .qualified_arguments
            .iter()
            .map(|&(target, _, _)| target)
            .collect();
        affected_targets.sort_unstable();
        affected_targets.dedup();
        for target in affected_targets {
            let mut positions: Vec<usize> = context
                .qualified_arguments
                .iter()
                .filter(|&&(candidate, _, _)| candidate == target)
                .map(|&(_, position, _)| position)
                .collect();
            positions.sort_unstable();
            positions.dedup();

            // Collect every distinct argument-type tuple observed across calls
            // to `target` at the affected bare generic parameter positions in a
            // flat stride-indexed buffer (avoiding nested `Vec<Vec<ValueType>>`).
            let stride = positions.len();
            if stride == 0 {
                continue;
            }
            let mut observed_values: Vec<ValueType> = Vec::new();
            let mut tuple_scratch: Vec<ValueType> = Vec::with_capacity(stride);
            for (_, body) in bodies.iter_mut() {
                visit_body_calls_mut(body, &mut |callee, arguments| {
                    if *callee != CallTarget::Machine(target) {
                        return;
                    }
                    tuple_scratch.clear();
                    for &position in &positions {
                        let Some(actual) = arguments.get(position).and_then(|arg| arg.result)
                        else {
                            return;
                        };
                        tuple_scratch.push(actual);
                    }
                    if !observed_values
                        .chunks_exact(stride)
                        .any(|existing| existing == tuple_scratch.as_slice())
                    {
                        observed_values.extend_from_slice(&tuple_scratch);
                    }
                });
            }

            let observed_count = observed_values.len() / stride;
            if observed_count <= 1 {
                // Single consistent qualification across all calls: update in place.
                for &(candidate, position, actual) in &context.qualified_arguments {
                    if candidate != target {
                        continue;
                    }
                    let mismatch = || {
                        refuse(
                            target,
                            Construct::Machine,
                            Unserved::Call("generic argument has inconsistent retained domains"),
                        )
                    };
                    let formal = signatures
                        .get_mut(target)
                        .and_then(|signature| signature.parameters.get_mut(position))
                        .ok_or_else(mismatch)?;
                    let slot = bodies
                        .get_mut(target)
                        .and_then(|body| body.slots.get_mut(position))
                        .ok_or_else(mismatch)?;
                    if formal.qualified(actual.qualification()) != Some(actual)
                        || *slot != *formal
                        || (*formal != actual
                            && formal.qualification() != crate::body::Qualification::NONE)
                    {
                        return Err(mismatch());
                    }
                    *formal = actual;
                    *slot = actual;
                }
            } else {
                // Multiple distinct qualifications: keep `target` for the plain
                // carrier (or the first observed tuple) and clone `target` for
                // each additional qualification tuple.
                let base_sig = signatures.get(target).cloned().ok_or_else(|| {
                    refuse(
                        target,
                        Construct::Machine,
                        Unserved::Call("generic argument has inconsistent retained domains"),
                    )
                })?;
                let base_body = bodies.get(target).cloned().ok_or_else(|| {
                    refuse(
                        target,
                        Construct::Machine,
                        Unserved::Call("generic argument has inconsistent retained domains"),
                    )
                })?;
                let base_name = names.get(target).cloned().unwrap_or_default();
                let base_plan = context
                    .machine_plans
                    .iter()
                    .find(|plan| plan.machine_id == target)
                    .cloned();
                let base_tuple: Vec<ValueType> = positions
                    .iter()
                    .filter_map(|&position| base_sig.parameters.get(position).copied())
                    .collect();

                let mut clones: Vec<(usize, MachineId)> = Vec::new();
                for (tuple_index, tuple) in observed_values.chunks_exact(stride).enumerate() {
                    if tuple == base_tuple.as_slice() {
                        continue;
                    }
                    let mut cloned_sig = base_sig.clone();
                    let mut cloned_body = base_body.clone();
                    for (&position, &actual) in positions.iter().zip(tuple.iter()) {
                        let mismatch = || {
                            refuse(
                                target,
                                Construct::Machine,
                                Unserved::Call(
                                    "generic argument has inconsistent retained domains",
                                ),
                            )
                        };
                        let formal = cloned_sig
                            .parameters
                            .get_mut(position)
                            .ok_or_else(mismatch)?;
                        let slot = cloned_body.slots.get_mut(position).ok_or_else(mismatch)?;
                        if formal.qualified(actual.qualification()) != Some(actual)
                            || *slot != *formal
                        {
                            return Err(mismatch());
                        }
                        *formal = actual;
                        *slot = actual;
                    }
                    let cloned_id = signatures.push(cloned_sig);
                    let pushed_body_id = bodies.push(cloned_body);
                    debug_assert_eq!(pushed_body_id, cloned_id);
                    names.push(base_name.clone());
                    if let Some(mut plan) = base_plan {
                        plan.machine_id = cloned_id;
                        context.machine_plans.push(plan);
                    }
                    clones.push((tuple_index, cloned_id));
                }

                // Retarget matching calls to their cloned specialization.
                for (_, body) in bodies.iter_mut() {
                    visit_body_calls_mut(body, &mut |callee, arguments| {
                        if *callee != CallTarget::Machine(target) {
                            return;
                        }
                        tuple_scratch.clear();
                        for &position in &positions {
                            let Some(actual) = arguments.get(position).and_then(|arg| arg.result)
                            else {
                                return;
                            };
                            tuple_scratch.push(actual);
                        }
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
    }
    Ok((bodies, scratch.stats))
}

fn visit_body_calls_mut(body: &mut Body, visitor: &mut impl FnMut(&mut CallTarget, &[Expression])) {
    for statement in &mut body.statements {
        visit_statement_calls_mut(statement, visitor);
    }
}

fn visit_statement_calls_mut(
    statement: &mut Statement,
    visitor: &mut impl FnMut(&mut CallTarget, &[Expression]),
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
            visit_expression_calls_mut(value, visitor);
        }
        Statement::Store {
            destination, value, ..
        } => {
            visit_expression_calls_mut(destination, visitor);
            visit_expression_calls_mut(value, visitor);
        }
        Statement::RegisterAccess { inputs, .. } => {
            for input in inputs {
                visit_expression_calls_mut(input, visitor);
            }
        }
        Statement::Dispatch {
            subject,
            arms,
            default,
            ..
        } => {
            visit_expression_calls_mut(subject, visitor);
            for (_, target, _) in arms {
                visit_target_calls_mut(target, visitor);
            }
            if let Some((target, _)) = default {
                visit_target_calls_mut(target, visitor);
            }
        }
        Statement::Arm { target, .. } => {
            visit_target_calls_mut(target, visitor);
        }
        Statement::AssemblyGraph { blocks, .. } => {
            for block in blocks {
                for stmt in &mut block.statements {
                    visit_statement_calls_mut(stmt, visitor);
                }
            }
        }
        Statement::AssemblyRegister { .. }
        | Statement::AssemblyAdjacent { .. }
        | Statement::CaptureReference { .. }
        | Statement::Declare { .. }
        | Statement::PrivilegeExit { .. } => {}
    }
}

fn visit_target_calls_mut(
    target: &mut Target,
    visitor: &mut impl FnMut(&mut CallTarget, &[Expression]),
) {
    match target {
        Target::Value(expr) | Target::AssemblyReturn(_, expr) => {
            visit_expression_calls_mut(expr, visitor)
        }
        Target::Unit | Target::Crash(_) => {}
    }
}

fn visit_expression_calls_mut(
    expr: &mut Expression,
    visitor: &mut impl FnMut(&mut CallTarget, &[Expression]),
) {
    match &mut expr.kind {
        ExpressionKind::Call {
            callee, arguments, ..
        } => {
            for arg in arguments.iter_mut() {
                visit_expression_calls_mut(arg, visitor);
            }
            visitor(callee, arguments);
        }
        ExpressionKind::Record { fields, .. } | ExpressionKind::Case { fields, .. } => {
            for (_, value) in fields {
                visit_expression_calls_mut(value, visitor);
            }
        }
        ExpressionKind::Field { base, .. }
        | ExpressionKind::Cast(base)
        | ExpressionKind::Requalify(base)
        | ExpressionKind::Establish { operand: base, .. }
        | ExpressionKind::RequireValueIndices { operand: base, .. }
        | ExpressionKind::Borrow { place: base, .. }
        | ExpressionKind::OwnedTemporary { value: base, .. }
        | ExpressionKind::CollectionMeasure { base, .. } => {
            visit_expression_calls_mut(base, visitor);
        }
        ExpressionKind::Strict { left, right, .. } => {
            visit_expression_calls_mut(left, visitor);
            visit_expression_calls_mut(right, visitor);
        }
        _ => {}
    }
}

/// Flat binding table mapping local/parameter `SymbolId`s and names to Stage 05 body slots
/// (zero `HashMap`/`BTreeMap`), reset-and-reused across machines.
#[derive(Default)]
pub(crate) struct SlotScope {
    slots: Vec<ValueType>,
    borrowed_slots: Vec<Option<language_core::ReferenceAccess>>,
    homed_slots: Vec<bool>,
    mutable_slots: Vec<bool>,
    erased_slots: Vec<bool>,
    slot_lifetimes: Vec<Option<String>>,
    slot_domains: Vec<Option<symbol_resolved_trees::side_table::SymbolId>>,
    markers: Vec<(usize, domain_indices::Marker)>,
    openings: Vec<(usize, crate::read::field_openings::FieldOpening)>,
    implementation_regions: Vec<(usize, Vec<String>)>,
    symbol_slots: Vec<(u32, usize)>,
    name_slots: Vec<(String, usize)>,
}

impl SlotScope {
    fn reset_for_formals(&mut self, signature: &Signature) {
        self.slots.clear();
        self.slots.extend_from_slice(&signature.parameters);
        self.borrowed_slots.clear();
        self.borrowed_slots.resize(signature.parameters.len(), None);
        for borrowed in &signature.borrowed {
            if borrowed.position < self.borrowed_slots.len() {
                self.borrowed_slots[borrowed.position] = Some(borrowed.access);
            }
        }
        self.homed_slots.clear();
        self.homed_slots.resize(signature.parameters.len(), false);
        self.mutable_slots.clear();
        self.mutable_slots.resize(signature.parameters.len(), false);
        self.erased_slots.clear();
        self.erased_slots.resize(signature.parameters.len(), false);
        for (position, erased) in self.erased_slots.iter_mut().enumerate() {
            if signature.is_erased(position) {
                *erased = true;
            }
        }
        self.slot_lifetimes.clear();
        self.slot_lifetimes.resize(signature.parameters.len(), None);
        self.slot_domains.clear();
        self.markers.clear();
        self.openings.clear();
        self.implementation_regions.clear();
        self.slot_domains.resize(signature.parameters.len(), None);
        self.symbol_slots.clear();
        self.name_slots.clear();
    }

    fn bind_formal(&mut self, slot: usize, symbol_id: Option<u32>, name: String) {
        if let Some(symbol_id) = symbol_id
            && symbol_id != 0
        {
            self.symbol_slots.push((symbol_id, slot));
        }
        self.name_slots.push((name, slot));
    }

    fn slot_names(&self) -> Vec<String> {
        let mut names = vec![String::new(); self.slots.len()];
        for (name, slot) in &self.name_slots {
            if let Some(entry) = names.get_mut(*slot)
                && entry.is_empty()
            {
                *entry = name.clone();
            }
        }
        names
    }

    pub(super) fn push_local(
        &mut self,
        value_type: ValueType,
        symbol_id: Option<u32>,
        name: String,
    ) -> usize {
        let slot = self.slots.len();
        self.slots.push(value_type);
        self.borrowed_slots.push(None);
        self.homed_slots.push(false);
        self.mutable_slots.push(false);
        self.erased_slots.push(false);
        self.slot_lifetimes.push(None);
        self.slot_domains.push(None);
        self.bind_formal(slot, symbol_id, name);
        slot
    }

    pub(super) fn is_erased(&self, slot: usize) -> bool {
        self.erased_slots.get(slot).copied().unwrap_or(false)
    }

    fn mark_erased(&mut self, slot: usize) {
        if let Some(entry) = self.erased_slots.get_mut(slot) {
            *entry = true;
        }
    }

    fn set_lifetime(&mut self, slot: usize, lifetime: Option<String>) {
        if let Some(entry) = self.slot_lifetimes.get_mut(slot) {
            *entry = lifetime;
        }
    }

    fn slot_lifetime(&self, slot: usize) -> Option<&str> {
        self.slot_lifetimes.get(slot).and_then(Option::as_deref)
    }

    pub(super) fn slot_count(&self) -> usize {
        self.slots.len()
    }

    pub(super) fn slot_type(&self, slot: usize) -> Option<ValueType> {
        self.slots.get(slot).copied()
    }

    pub(super) fn name_for_slot(&self, slot: usize) -> Option<&str> {
        self.name_slots
            .iter()
            .find_map(|(name, bound)| (*bound == slot).then_some(name.as_str()))
    }

    fn set_domain(
        &mut self,
        slot: usize,
        domain: Option<symbol_resolved_trees::side_table::SymbolId>,
    ) {
        if let Some(entry) = self.slot_domains.get_mut(slot) {
            *entry = domain;
        }
    }

    fn domain_of(&self, slot: usize) -> Option<symbol_resolved_trees::side_table::SymbolId> {
        self.slot_domains.get(slot).copied().flatten()
    }

    fn mark_homed(&mut self, slot: usize) {
        if let Some(flag) = self.homed_slots.get_mut(slot) {
            *flag = true;
        }
    }

    fn mark_mutable(&mut self, slot: usize) {
        if let Some(flag) = self.mutable_slots.get_mut(slot) {
            *flag = true;
        }
    }

    fn mark_borrowed(&mut self, slot: usize, access: language_core::ReferenceAccess) {
        if let Some(entry) = self.borrowed_slots.get_mut(slot) {
            *entry = Some(access);
        }
    }

    pub(super) fn is_borrowed(&self, slot: usize) -> bool {
        self.borrowed_slots.get(slot).copied().flatten().is_some()
    }

    fn borrowed_access(&self, slot: usize) -> Option<language_core::ReferenceAccess> {
        self.borrowed_slots.get(slot).copied().flatten()
    }

    pub(super) fn is_homed(&self, slot: usize) -> bool {
        self.homed_slots.get(slot).copied().unwrap_or(false)
    }

    pub(super) fn is_mutable(&self, slot: usize) -> bool {
        self.mutable_slots.get(slot).copied().unwrap_or(false)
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
            .find_map(|(bound_name, slot)| (bound_name == name).then_some(*slot))
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum SumCaseExclusion {
    Live,
    DefaultDomain,
    NamedDomain,
}

pub(super) struct BodyLowerer<'a, 'ctx> {
    pub(super) context: &'a mut SideTableContext<'ctx>,
    pub(super) signatures: &'a IdTable<MachineId, Signature>,
    pub(super) source: MachineSource,
    state_index: usize,
    pub(super) machine_id: MachineId,
    active_spec: Option<SpecId>,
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
    names: &'a mut crate::MachineNames,
    self_substitution: Option<Expression>,
    active_domains: Vec<&'ctx str>,
    borrowed_local_names: Vec<String>,
    active_dispatch_case: Option<usize>,
    pub(super) assembly_target_requirement: language_core::inline_assembly::AsmTargetApplicability,
    skip_top_level_const_fold: bool,
    erased_context: bool,
    block_floor: Option<usize>,
}

fn lower_single_machine(
    context: &mut SideTableContext<'_>,
    signatures: &IdTable<MachineId, Signature>,
    plan: LoweredMachinePlan,
    signature: &Signature,
    scratch: &mut BodyLoweringScratch,
    collected_calls: &mut Vec<SideTableCallSite>,
) -> Checked<(Body, Option<Ranking>)> {
    let machine_decl = context.machine_decl(plan.source).ok_or_else(|| {
        refuse(
            plan.machine_id,
            Construct::Machine,
            Unserved::Machine("planned machine source is not a Machine"),
        )
    })?;

    scratch.reset_for_machine(signature);
    let bare_machine_name = machine_decl.name.as_str(context.syntax);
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
                format!("{owner}::{bare_machine_name}")
            } else {
                bare_machine_name.to_owned()
            }
        }
        _ => bare_machine_name.to_owned(),
    };
    scratch.names.declared = Some(machine_decl.name.source_span());
    let (requires_texts, ensures_texts) = context.take_machine_contract_texts(plan.machine_id);
    scratch.names.requires = requires_texts;
    scratch.names.ensures = ensures_texts;
    if context
        .indexed
        .theorems
        .iter()
        .any(|row| row.0 == plan.machine_id)
    {
        return Ok((
            Body {
                assembly_target_requirement: Default::default(),
                slots: signature.parameters.clone(),
                statements: Vec::new(),
            },
            None,
        ));
    }

    let Some(state) = context.machine_state(plan.source, plan.state_index) else {
        scratch.record_machine_watermarks();
        return Ok((
            Body {
                assembly_target_requirement: Default::default(),
                slots: scratch.scope.slots.clone(),
                statements: Vec::new(),
            },
            None,
        ));
    };
    let state_name = state.name.as_str(context.syntax);
    scratch.names.state = if state_name.is_empty() {
        String::from("entry")
    } else {
        state_name.to_owned()
    };
    scratch
        .spec_type_args
        .extend_from_slice(context.plan_type_args(&plan));

    let param_handles = context.syntax.items.state_parameters(state.parameters);
    for (position, &param_handle) in param_handles.iter().enumerate() {
        let param = context.syntax.items.state_parameter(param_handle);
        let param_name = param.name.as_str(context.syntax).to_owned();
        scratch.names.formals.push(param_name.clone());
        scratch.scope.bind_formal(position, None, param_name);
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
    let value_tparams: Vec<String> = context
        .syntax
        .items
        .type_parameters(machine_decl.type_parameters)
        .iter()
        .filter(|tp| {
            matches!(tp.kind, syntax_trees::item::TypeParameterKind::Value { .. })
                && !super::contracts::is_theorem_type_parameter(context, tp)
        })
        .map(|tp| tp.name.as_str(context.syntax).to_owned())
        .collect();
    if !value_tparams.is_empty() && signature.parameters.len() >= value_tparams.len() {
        let base_position = signature.parameters.len() - value_tparams.len();
        for (offset, value_name) in value_tparams.into_iter().enumerate() {
            scratch.names.formals.push(value_name.clone());
            scratch
                .scope
                .bind_formal(base_position + offset, None, value_name);
        }
    }

    scratch.ranking_subject_handles.extend_from_slice(
        context
            .syntax
            .expressions
            .expression_handles(machine_decl.ranking_subjects),
    );
    let ranking_view_name: Option<String> = context
        .syntax
        .items
        .identifier_path_members(machine_decl.ranking_view)
        .last()
        .map(|ident| ident.as_str(context.syntax).to_owned());
    scratch.ranking_view_arg_handles.extend_from_slice(
        context
            .syntax
            .expressions
            .expression_handles(machine_decl.ranking_view_arguments),
    );
    let ranking_range_handle = machine_decl.ranking_range;
    scratch
        .statement_handles
        .extend_from_slice(context.syntax.items.statements(state.statements));
    let assembly_target_requirement = state.assembly_target_requirement;

    let borrowed_local_names = collect_borrowed_local_names(context, &scratch.statement_handles);

    let return_reference_access = match signature.result {
        Some(ValueType::Record(rec_id, _, _)) => {
            match context.records.get(rec_id).map(|r| &r.shape) {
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

    let evidence =
        super::indexed::EvidenceScope::new(context, plan.machine_id, machine_decl, state)?;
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
        borrowed_local_names,
        active_dispatch_case: None,
        assembly_target_requirement,
        skip_top_level_const_fold: false,
        erased_context: false,
        block_floor: None,
    };

    let ranking = if !scratch.ranking_subject_handles.is_empty() {
        let mut fixed_bounds = Vec::new();
        let measures = match (
            ranking_view_name.as_deref(),
            scratch.ranking_subject_handles.as_slice(),
        ) {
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
            (Some("IncreasingTo"), &[cursor_handle])
                if scratch.ranking_view_arg_handles.len() == 1 =>
            {
                let cursor_expr = lowerer.lower_expression(cursor_handle)?;
                let limit_handle = scratch.ranking_view_arg_handles[0];
                let mut limit_expr = lowerer.lower_expression(limit_handle)?;
                if let Some(target_ty) = cursor_expr
                    .result
                    .and_then(ValueType::scalar)
                    .map(ValueType::plain)
                    && limit_expr.result != Some(target_ty)
                {
                    lowerer.coerce_literal_expression(limit_handle, &mut limit_expr, target_ty);
                }
                fixed_bounds.push(limit_expr.clone());
                vec![ranking_distance(cursor_expr, limit_expr)]
            }
            (Some("SliceLength" | "Length"), &[subject_handle]) => {
                let subject_expr = lowerer.lower_expression(subject_handle)?;
                let source = subject_expr.source;
                let u64_ty = ValueType::plain(ScalarType::Integer(
                    IntegerType::new(IntegerSign::Unsigned, 64).expect("u64"),
                ));
                vec![Expression {
                    call_context: None,
                    kind: ExpressionKind::CollectionMeasure {
                        base: Box::new(subject_expr),
                        measure: crate::declaration_selection::CollectionMeasure::Length,
                    },
                    result: Some(u64_ty),
                    source,
                }]
            }
            _ => {
                if let Some(view_name) = ranking_view_name.as_deref()
                    && scratch.ranking_subject_handles.len() == 1
                    && let Some(measures) = lower_user_measure_ranking(
                        &mut lowerer,
                        view_name,
                        scratch.ranking_subject_handles[0],
                    )?
                {
                    measures
                } else {
                    let mut lowered = Vec::with_capacity(scratch.ranking_subject_handles.len());
                    for &measure_handle in &scratch.ranking_subject_handles {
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
            Some(Box::new(RankRange {
                lower,
                upper,
                upper_inclusive: range_node.end_inclusive,
            }))
        } else {
            None
        };
        Some(Ranking {
            measures,
            fixed_bounds,
            range,
        })
    } else {
        None
    };

    let statement_count = scratch.statement_handles.len();
    let mut lowered_statements = Vec::with_capacity(statement_count);
    lowerer.names.fall_off = statement_count;
    for (index, &statement_handle) in scratch.statement_handles.iter().enumerate() {
        let is_tail = index + 1 == statement_count;
        let first = lowered_statements.len();
        lowerer.lower_statement(statement_handle, is_tail, &mut lowered_statements)?;
        // A single written statement can emit several arms and temporaries.
        // Keep its ordinal before partitioning changes the lowered sequence.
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
            if let Statement::Arm { source, target, .. } = statement
                && !matches!(target, Target::Crash(_))
                && let Some(span) = source.span()
            {
                lowerer.names.exits.push((span, index));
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
        for statement in &lowered_statements {
            if let Statement::Arm {
                target: Target::Value(value),
                ..
            } = statement
                && let Some(ValueType::Record(actual_record, actual_qual, _)) = value.result
                && actual_record == expected_record
                && actual_qual.domains != expected_qual.domains
            {
                let carrier = super::contracts::carrier_name_for_type_reference(
                    lowerer.context,
                    state.return_type,
                )
                .unwrap_or_else(|| "value".to_owned());
                let format_domains = |domains: crate::body::DomainSet| -> String {
                    domains
                        .members()
                        .map(|domain| {
                            let name = lowerer
                                .context
                                .domain_name_for_symbol(domain.identity.0)
                                .unwrap_or("<unknown>");
                            if name.contains("::") {
                                name.to_owned()
                            } else {
                                format!("{carrier}::{name}")
                            }
                        })
                        .collect::<Vec<_>>()
                        .join(" & ")
                };
                let body_owner = lowerer.names.machine.clone();
                let detail = match (
                    actual_qual.domains.is_empty(),
                    expected_qual.domains.is_empty(),
                ) {
                    (true, false) => format!(
                        "this value's type carries no domain and the machine's result declares `{}` while reading the body of `{body_owner}`",
                        format_domains(expected_qual.domains),
                    ),
                    (false, true) => format!(
                        "this value's type carries `{}` and the machine's result declares no domain while reading the body of `{body_owner}`",
                        format_domains(actual_qual.domains),
                    ),
                    _ => format!(
                        "this value's type carries `{}` and the machine's result declares `{}` while reading the body of `{body_owner}`",
                        format_domains(actual_qual.domains),
                        format_domains(expected_qual.domains),
                    ),
                };
                return Err(crate::reject(lowerer.machine_id, value.source, detail));
            }
        }
    }

    partition_common_transfers(lowerer.context, &mut lowered_statements);
    let slot_names = lowerer.scope.slot_names();
    for statement in &lowered_statements {
        record_statement_bindings(statement, &slot_names, lowerer.names);
        record_value_exits(statement, &mut lowerer.names.exits);
    }
    let body_slots = lowerer.scope.slots.clone();
    let assembly_target_requirement = lowerer.assembly_target_requirement;
    scratch.record_machine_watermarks();

    Ok((
        Body {
            assembly_target_requirement,
            slots: body_slots,
            statements: lowered_statements,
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
            _ => continue,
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
            ExpressionKind::Call { arguments, .. } => pending.extend(arguments),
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
            _ => {}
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
            substitute_generic_param_type(self.context, raw_type_id, self.spec_type_args);
        self.context
            .lower_type(self.machine_id, concrete_type_id, self.spec_type_args)
    }

    fn project_record(
        &self,
        base: Expression,
        record_id: semantic_vocabulary::StructuralTypeId,
    ) -> (Expression, semantic_vocabulary::StructuralTypeId) {
        let Some(StorageShape::Reference { referent, .. }) = self
            .context
            .records
            .get(record_id)
            .map(|record| &record.shape)
        else {
            return (base, record_id);
        };
        let source = base.source;
        let result = base.result.and_then(|ty| match ty {
            ValueType::Record(_, qualification, regions) => {
                Some(ValueType::Record(*referent, qualification, regions))
            }
            _ => None,
        });
        (
            Expression {
                call_context: None,
                kind: ExpressionKind::Referent(Box::new(base)),
                result,
                source,
            },
            *referent,
        )
    }

    fn byte_element_record(&mut self) -> semantic_vocabulary::StructuralTypeId {
        self.context.intern_scalar_element_record(
            ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).expect("u8")),
            crate::body::Qualification::NONE,
        )
    }

    fn mutable_slice_element(
        &mut self,
        parameter: semantic_vocabulary::StructuralTypeId,
        descriptor: semantic_vocabulary::StructuralTypeId,
    ) -> Option<semantic_vocabulary::StructuralTypeId> {
        use terminal_psi::ByteSequenceCarrier;

        match (
            &self.context.records.get(parameter)?.shape,
            &self.context.records.get(descriptor)?.shape,
        ) {
            (
                StorageShape::ElementView {
                    element,
                    qualification: held,
                    access: None,
                },
                StorageShape::ElementView {
                    element: wanted,
                    qualification: requested,
                    access: Some(terminal_psi::StructuralAccess::MutableBorrow),
                },
            ) if element == wanted && held == requested => Some(*element),
            (
                StorageShape::ByteSequence(ByteSequenceCarrier::BorrowedView { access: None }),
                StorageShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                    access: Some(terminal_psi::StructuralAccess::MutableBorrow),
                }),
            ) => Some(self.byte_element_record()),
            _ => None,
        }
    }

    fn reject_local_borrow_escape(
        &self,
        target: &Expression,
        dest_ty: ValueType,
        value: &Expression,
    ) -> Checked<()> {
        fn root_slot(expr: &Expression) -> Option<usize> {
            match &expr.kind {
                ExpressionKind::Slot(slot) => Some(*slot),
                ExpressionKind::Field { base, .. }
                | ExpressionKind::Payload { base, .. }
                | ExpressionKind::Index { base, .. }
                | ExpressionKind::ByteElement { base, .. }
                | ExpressionKind::Referent(base) => root_slot(base),
                _ => None,
            }
        }
        fn borrowed_source_slot(expr: &Expression) -> Option<usize> {
            match &expr.kind {
                ExpressionKind::Borrow { place, .. } => root_slot(place),
                ExpressionKind::CollectionView { base, .. }
                | ExpressionKind::CollectionSubslice { base, .. } => root_slot(base),
                _ => None,
            }
        }
        fn find_qualified_name(
            syntax: &syntax_trees::SyntaxTrees,
            machine: &syntax_trees::item::Machine,
            target_span: source_text::SourceSpan,
            prefix: &str,
        ) -> Option<String> {
            let name = machine.name.as_str(syntax);
            let full = if prefix.is_empty() {
                name.to_owned()
            } else {
                format!("{prefix}::{name}")
            };
            if machine.name.source_span() == target_span {
                return Some(full);
            }
            for nested in machine.nested_machines.handles() {
                if let syntax_trees::declarations::Item::Machine(child) = syntax.items.item(nested)
                    && let Some(found) = find_qualified_name(syntax, child, target_span, &full)
                {
                    return Some(found);
                }
            }
            None
        }
        let Some(target_slot) = root_slot(target) else {
            return Ok(());
        };
        // Only assignments into a caller-owned formal parameter can escape the call.
        if target_slot >= self.names.formals.len() {
            return Ok(());
        }
        let dest_carries_borrow = matches!(
            dest_ty,
            ValueType::Record(record_id, _, _)
                if self.context.records.get(record_id).is_some_and(|record| matches!(
                    record.shape,
                    StorageShape::Reference { .. }
                        | StorageShape::ByteSequence(
                            terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                        )
                ))
        );
        if !dest_carries_borrow {
            return Ok(());
        }
        let Some(source_slot) = borrowed_source_slot(value) else {
            return Ok(());
        };
        if source_slot < self.names.formals.len() || self.scope.is_borrowed(source_slot) {
            return Ok(());
        }
        let source_is_ref_carrier = matches!(
            self.scope.slots.get(source_slot),
            Some(ValueType::Record(record_id, _, _))
                if self.context.records.get(*record_id).is_some_and(|record| matches!(
                    record.shape,
                    StorageShape::Reference { .. }
                        | StorageShape::ByteSequence(
                            terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                        )
                ))
        );
        if source_is_ref_carrier {
            return Ok(());
        }
        let local_name = self
            .scope
            .name_slots
            .iter()
            .rev()
            .find_map(|(name, slot)| (*slot == source_slot).then_some(name.as_str()))
            .filter(|name| !name.is_empty())
            .unwrap_or("local");
        let body_owner = self
            .names
            .declared
            .and_then(|target_span| {
                self.context.syntax.roots.items.iter().find_map(|&handle| {
                    let syntax_trees::declarations::Item::Machine(root_machine) =
                        self.context.syntax.items.item(handle)
                    else {
                        return None;
                    };
                    find_qualified_name(self.context.syntax, root_machine, target_span, "")
                })
            })
            .unwrap_or_else(|| self.names.machine.clone());
        Err(crate::reject(
            self.machine_id,
            value.source,
            format!(
                "the place it is assigned to requires one of the machine's declared lifetimes. Storage for `{local_name}` does not outlive the call, so local storage cannot establish that promise while reading the body of `{body_owner}`"
            ),
        ))
    }

    fn coerce_reference_field_value(
        &mut self,
        value: &mut Expression,
        expected_ty: ValueType,
        source: SourceOrigin,
    ) -> bool {
        let ValueType::Record(ref_rec_id, _, _) = expected_ty else {
            return false;
        };
        // A mutable range/slice borrow (`@mutable a[..]` / `@mutable a[0..n]`)
        // is wrapped in `ExpressionKind::Borrow` for call-argument lowering.
        // When stored in a slice-view field, slot, or element, unwrap that
        // outer wrapper so persistent lowering locates the slice descriptor
        // directly.
        if matches!(
            self.context.records.get(ref_rec_id).map(|rec| &rec.shape),
            Some(
                StorageShape::ElementView { .. }
                    | StorageShape::ByteSequence(
                        terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                    )
            )
        ) && matches!(
            value.kind,
            ExpressionKind::Borrow { ref place, .. }
                if matches!(
                    place.kind,
                    ExpressionKind::CollectionView { .. }
                        | ExpressionKind::CollectionSubslice { .. }
                )
        ) {
            let dummy = Expression {
                call_context: None,
                kind: ExpressionKind::Boolean(false),
                result: None,
                source,
            };
            if let ExpressionKind::Borrow { place, .. } = std::mem::replace(value, dummy).kind {
                *value = *place;
                return true;
            }
        }
        // A direct mutable slice parameter carries permission on the slot.
        // A stored view must carry it in the descriptor. Reborrow the exact
        // element type so lowering emits the loan and its handback.
        if let ExpressionKind::Slot(slot) = value.kind
            && self.scope.borrowed_access(slot) == Some(language_core::ReferenceAccess::Mutable)
            && let Some(ValueType::Record(actual, qualification, regions)) = value.result
            && qualification == expected_ty.qualification()
            && let Some(element) = self.mutable_slice_element(actual, ref_rec_id)
        {
            let base = Expression {
                kind: ExpressionKind::Slot(slot),
                result: value.result,
                source: value.source,
                call_context: value.call_context.take(),
            };
            value.kind = ExpressionKind::CollectionView {
                base: Box::new(base),
                access: language_core::ReferenceAccess::Mutable,
                element,
                contract: None,
            };
            value.result = Some(ValueType::Record(ref_rec_id, qualification, regions));
            return true;
        }
        // A borrowed slice parameter is caller storage. A stored view must
        // borrow that backing again, never move the caller's descriptor.
        if value.result == Some(expected_ty)
            && let ExpressionKind::Slot(slot) = value.kind
            && let Some(access) = self.scope.borrowed_access(slot)
            && let Some(StorageShape::ElementView { element, .. }) = self
                .context
                .records
                .get(ref_rec_id)
                .map(|record| &record.shape)
        {
            *value = Expression {
                call_context: None,
                kind: ExpressionKind::CollectionView {
                    base: Box::new(Expression {
                        call_context: None,
                        kind: ExpressionKind::Slot(slot),
                        result: value.result,
                        source: value.source,
                    }),
                    access,
                    element: *element,
                    contract: None,
                },
                result: Some(expected_ty),
                source,
            };
            return true;
        }
        let Some(StorageShape::Reference {
            access: ref_access, ..
        }) = self.context.records.get(ref_rec_id).map(|rec| &rec.shape)
        else {
            return false;
        };
        if matches!(value.kind, ExpressionKind::Borrow { .. }) {
            value.result = Some(expected_ty);
            return true;
        }
        if let ExpressionKind::Slot(slot) = value.kind
            && self.scope.is_borrowed(slot)
        {
            let access = match *ref_access {
                terminal_psi::StructuralAccess::SharedBorrow => {
                    language_core::ReferenceAccess::Shared
                }
                terminal_psi::StructuralAccess::MutableBorrow => {
                    language_core::ReferenceAccess::Mutable
                }
                terminal_psi::StructuralAccess::WriteOnlyBorrow => {
                    language_core::ReferenceAccess::WriteOnly
                }
                terminal_psi::StructuralAccess::Owned => language_core::ReferenceAccess::Shared,
            };
            let inner = std::mem::replace(
                value,
                Expression {
                    call_context: None,
                    kind: ExpressionKind::Slot(slot),
                    result: None,
                    source,
                },
            );
            *value = Expression {
                call_context: None,
                kind: ExpressionKind::Borrow {
                    access,
                    place: Box::new(inner),
                    home: None,
                    window: None,
                },
                result: Some(expected_ty),
                source,
            };
            return true;
        }
        false
    }

    fn type_has_zero_representation(&self, value_type: ValueType) -> bool {
        self.zeroable_at_depth(value_type, 0)
    }

    fn zeroable_at_depth(&self, value_type: ValueType, depth: usize) -> bool {
        match value_type {
            ValueType::Scalar(
                ScalarType::Integer(_) | ScalarType::Boolean | ScalarType::IeeeFloat(_),
                _,
            ) => true,
            ValueType::Scalar(ScalarType::Callable(_), _) | ValueType::Rigid(_) => false,
            ValueType::Record(record_id, _, _) => {
                self.record_has_zero_representation(record_id, depth)
            }
        }
    }

    fn record_has_zero_representation(
        &self,
        record_id: semantic_vocabulary::StructuralTypeId,
        depth: usize,
    ) -> bool {
        if depth > 16 {
            return false;
        }
        let Some(record) = self.context.records.get(record_id) else {
            return false;
        };
        // Zero supplies storage only. The checker must still establish every
        // predicate, including those of the first case of a zeroed sum.
        let zero_case = (!record.cases().is_empty()).then_some(0);
        if record.erased.iter().any(|field| field.case == zero_case) {
            return false;
        }
        match &record.shape {
            StorageShape::PrimitiveScalar {
                scalar_type: ScalarType::Integer(_) | ScalarType::Boolean | ScalarType::IeeeFloat(_),
                ..
            } => true,
            StorageShape::AtomicCell(_, qual) => qual.is_none(),
            StorageShape::FixedArray { element, .. } => {
                self.record_has_zero_representation(*element, depth + 1)
            }
            StorageShape::Record(_) | StorageShape::Sum(_) => record
                .cases()
                .first()
                .map_or_else(|| record.fields(), |case| case.fields.as_slice())
                .iter()
                .all(|field| {
                    field.byte_predicates.holds_for(&[])
                        && self.zeroable_at_depth(field.value_type, depth + 1)
                }),
            _ => false,
        }
    }

    fn zero_default_expression(&self, value_type: ValueType, source: SourceOrigin) -> Expression {
        if let ValueType::Scalar(scalar, qual) = value_type
            && !qual.is_none()
        {
            return Expression {
                call_context: None,
                kind: ExpressionKind::Requalify(Box::new(Expression {
                    call_context: None,
                    kind: ExpressionKind::Zero,
                    result: Some(ValueType::plain(scalar)),
                    source,
                })),
                result: Some(value_type),
                source,
            };
        }
        Expression {
            call_context: None,
            kind: ExpressionKind::Zero,
            result: Some(value_type),
            source,
        }
    }

    fn cast_application(
        &self,
        cast: &syntax_trees::expression::TableCastExpression,
        scalar: ScalarType,
    ) -> Option<&crate::qualifications::ScalarApplication> {
        if self.context.scalar_applications.is_empty() {
            return None;
        }
        let name = self
            .context
            .syntax
            .expressions
            .identifier_path_members(cast.semantic_domain)
            .last()?
            .as_str(self.context.syntax);
        let arguments = self
            .context
            .literal_arguments(cast.semantic_domain_arguments)?;
        self.context.scalar_applications.iter().find(|application| {
            application.name == name
                && application.carrier == scalar
                && application.arguments == arguments
        })
    }

    fn lower_domain_entry_clauses_for_cast(
        &self,
        cast: &syntax_trees::expression::TableCastExpression,
        scalar_type: ScalarType,
    ) -> Checked<Option<Vec<semantic_vocabulary::Proposition>>> {
        let domain_name = self
            .context
            .syntax
            .expressions
            .identifier_path_members(cast.semantic_domain)
            .last()
            .map(|ident| ident.as_str(self.context.syntax).to_owned())
            .unwrap_or_default();
        if let Some(application) = self.cast_application(cast, scalar_type) {
            return Ok(Some(application.clauses.clone()));
        }
        let Some(domain_def) = self.context.domain_definition_by_name(&domain_name) else {
            return Ok(None);
        };
        let mut const_bindings = Vec::new();
        let type_params = self
            .context
            .syntax
            .items
            .type_parameters(domain_def.type_parameters);
        let domain_args = self
            .context
            .syntax
            .type_references
            .type_reference_handles(cast.semantic_domain_arguments);
        for (param, &arg_ref) in type_params.iter().zip(domain_args.iter()) {
            if let syntax_trees::types::TypeReferenceNode::ConstExpression(expr_handle) =
                self.context.syntax.type_references.type_reference(arg_ref)
                && let ExpressionNode::Integer(literal) =
                    self.context.syntax.expressions.expression(*expr_handle)
                && let Some(bignum_val) = literal.value_bignum()
            {
                let int_ty = match scalar_type {
                    ScalarType::Integer(int_type) => int_type,
                    _ => IntegerType::new(IntegerSign::Unsigned, 64).expect("u64"),
                };
                if let Ok(term) = ScalarTerm::integer_literal(int_ty, bignum_val) {
                    const_bindings.push((
                        param.name.as_str(self.context.syntax).to_owned(),
                        term,
                        ScalarType::Integer(int_ty),
                    ));
                }
            }
        }
        let clauses = super::contracts::lower_domain_entry_clauses(
            self.context,
            self.machine_id,
            self.spec_type_args,
            domain_def,
            scalar_type,
            const_bindings,
        )?;
        Ok((!clauses.is_empty()).then_some(clauses))
    }

    pub(super) fn coerce_literal_expression(
        &mut self,
        handle: ExpressionHandle,
        expr: &mut Expression,
        target_ty: ValueType,
    ) {
        match (
            self.context.syntax.expressions.expression(handle),
            target_ty,
        ) {
            (
                ExpressionNode::Integer(literal),
                ValueType::Scalar(scalar @ ScalarType::Integer(_), qual),
            ) => {
                if let Some(coerced) = integer_value_from_literal(literal, target_ty) {
                    if qual.is_none() {
                        expr.kind = ExpressionKind::Integer(coerced);
                        expr.result = Some(target_ty);
                    } else {
                        let source = expr.source;
                        expr.kind = ExpressionKind::Requalify(Box::new(Expression {
                            call_context: None,
                            kind: ExpressionKind::Integer(coerced),
                            result: Some(ValueType::plain(scalar)),
                            source,
                        }));
                        expr.result = Some(target_ty);
                    }
                }
            }
            (
                ExpressionNode::Integer(literal),
                ValueType::Scalar(ScalarType::IeeeFloat(fmt), _),
            ) if literal.landing().is_none() => {
                if let Some(ieee) = float_value_from_integer_literal(literal, fmt) {
                    expr.kind = ExpressionKind::Float(ieee);
                    expr.result = Some(ValueType::plain(ScalarType::IeeeFloat(fmt)));
                }
            }
            (ExpressionNode::Float(spelling), ValueType::Scalar(ScalarType::IeeeFloat(fmt), _)) => {
                if let Some(literal) = spelling.literal(self.context.syntax)
                    && literal.landing().is_none()
                {
                    let (_, ieee) =
                        super::context::float_constant(&literal, Some(ScalarType::IeeeFloat(fmt)));
                    expr.kind = ExpressionKind::Float(ieee);
                    expr.result = Some(target_ty);
                }
            }
            (ExpressionNode::StructLiteral(_), ValueType::Record(dst_rec, _, _)) => {
                if let ExpressionKind::Record {
                    mutable_omission,
                    fields,
                    ..
                } = &expr.kind
                    && let Some(ValueType::Record(src_rec, _, _)) = expr.result
                    && src_rec != dst_rec
                    && let (Some(src_record), Some(dst_record)) = (
                        self.context.records.get(src_rec),
                        self.context.records.get(dst_rec),
                    )
                    && self.context.specializes_literal(src_rec, dst_rec)
                    && src_record.fields().len() == dst_record.fields().len()
                    && (dst_record.fields().len() == fields.len() || mutable_omission.is_some())
                    && fields.iter().all(|(field_index, field_expr)| {
                        dst_record
                            .fields()
                            .get(*field_index)
                            .is_some_and(|dst_field| {
                                field_expr.result == Some(dst_field.value_type)
                            })
                    })
                {
                    expr.result = Some(target_ty);
                }
            }
            (ExpressionNode::String(bytes), ValueType::Record(record_id, _, _)) => {
                if self
                    .context
                    .records
                    .get(record_id)
                    .is_some_and(|rec| matches!(rec.shape, StorageShape::FixedArray { .. }))
                {
                    let u8_int = IntegerType::new(IntegerSign::Unsigned, 8).expect("u8");
                    let u8_val_ty = ValueType::plain(ScalarType::Integer(u8_int));
                    let source = expr.source;
                    let elements = bytes
                        .iter()
                        .map(|&byte| Expression {
                            call_context: None,
                            kind: ExpressionKind::Integer(IntegerValue::Unsigned(u128::from(byte))),
                            result: Some(u8_val_ty),
                            source,
                        })
                        .collect();
                    expr.kind = ExpressionKind::Array { elements };
                    expr.result = Some(target_ty);
                }
            }
            (ExpressionNode::ArrayLiteral(elements_span), ValueType::Record(record_id, _, _)) => {
                let elem_target_ty =
                    self.context
                        .records
                        .get(record_id)
                        .and_then(|record| match record.shape {
                            StorageShape::FixedArray {
                                element,
                                qualification,
                                ..
                            } => self.context.records.get(element).map(|elem_rec| {
                                match elem_rec.shape {
                                    StorageShape::PrimitiveScalar {
                                        scalar_type,
                                        qualification: elem_qual,
                                    } => ValueType::Scalar(scalar_type, elem_qual),
                                    _ => ValueType::Record(
                                        element,
                                        qualification,
                                        crate::body::Regions::NONE,
                                    ),
                                }
                            }),
                            _ => None,
                        });
                if let ExpressionKind::Array { elements } = &mut expr.kind {
                    if let Some(elem_target) = elem_target_ty {
                        let handles = self
                            .context
                            .syntax
                            .expressions
                            .expression_handles(*elements_span);
                        for (&elem_handle, elem_expr) in handles.iter().zip(elements.iter_mut()) {
                            if elem_expr.result != Some(elem_target) {
                                self.coerce_literal_expression(elem_handle, elem_expr, elem_target);
                            }
                        }
                    }
                    expr.result = Some(target_ty);
                }
            }
            (ExpressionNode::Cast(cast), _) => {
                let value_handle = cast.value;
                match &mut expr.kind {
                    ExpressionKind::Requalify(inner) => {
                        let existing_qualified = matches!(
                            expr.result,
                            Some(ValueType::Scalar(_, qual)) if !qual.is_none()
                        );
                        let target_qualified = matches!(
                            target_ty,
                            ValueType::Scalar(_, qual) if !qual.is_none()
                        );
                        let inner_target = match target_ty {
                            ValueType::Scalar(scalar, _) => ValueType::plain(scalar),
                            other => other,
                        };
                        if inner.result != Some(inner_target) {
                            self.coerce_literal_expression(value_handle, inner, inner_target);
                        }
                        if inner.result.and_then(ValueType::scalar) == target_ty.scalar()
                            && (target_qualified || !existing_qualified)
                        {
                            expr.result = Some(target_ty);
                        }
                    }
                    ExpressionKind::Establish {
                        operand: inner,
                        clauses,
                        ..
                    } => {
                        let old_scalar = inner.result.and_then(ValueType::scalar);
                        if inner.result != Some(target_ty) {
                            self.coerce_literal_expression(value_handle, inner, target_ty);
                        }
                        if inner.result == Some(target_ty) {
                            expr.result = Some(target_ty);
                            if let Some(new_scalar) = target_ty.scalar()
                                && old_scalar != Some(new_scalar)
                                && let Ok(Some(relowered)) =
                                    self.lower_domain_entry_clauses_for_cast(cast, new_scalar)
                            {
                                *clauses = relowered;
                            }
                        }
                    }
                    _ => {
                        self.coerce_literal_expression(value_handle, expr, target_ty);
                    }
                }
            }
            (ExpressionNode::Unary(unary), ValueType::Scalar(ScalarType::Integer(_), _)) => {
                let inner_handle = unary.operand;
                match &mut expr.kind {
                    ExpressionKind::BitwiseNot(operand) => {
                        if operand.result != Some(target_ty) {
                            self.coerce_literal_expression(inner_handle, operand, target_ty);
                        }
                        if operand.result == Some(target_ty) {
                            expr.result = Some(target_ty);
                        }
                    }
                    ExpressionKind::Strict { left, right, .. } => {
                        // Unary `-x` lowers as `0 - x`.
                        if let ExpressionKind::Integer(_) = left.kind
                            && let ValueType::Scalar(ScalarType::Integer(int_ty), _) = target_ty
                        {
                            let zero = match int_ty.sign() {
                                IntegerSign::Signed => IntegerValue::Signed(0),
                                IntegerSign::Unsigned => IntegerValue::Unsigned(0),
                            };
                            left.kind = ExpressionKind::Integer(zero);
                            left.result = Some(target_ty);
                        }
                        if right.result != Some(target_ty) {
                            self.coerce_literal_expression(inner_handle, right, target_ty);
                        }
                        if left.result == Some(target_ty) && right.result == Some(target_ty) {
                            expr.result = Some(target_ty);
                        }
                    }
                    _ => {}
                }
            }
            (ExpressionNode::Binary(binary), ValueType::Scalar(ScalarType::Integer(_), _)) => {
                let left_handle = binary.left;
                let right_handle = binary.right;
                let is_shift = matches!(
                    binary.operator,
                    BinaryOperator::ShiftLeft | BinaryOperator::ShiftRight
                );
                if let ExpressionKind::Strict { left, right, .. } = &mut expr.kind {
                    if left.result != Some(target_ty) {
                        self.coerce_literal_expression(left_handle, left, target_ty);
                    }
                    if !is_shift && right.result != Some(target_ty) {
                        self.coerce_literal_expression(right_handle, right, target_ty);
                    }
                    if left.result == Some(target_ty)
                        && (is_shift || right.result == Some(target_ty))
                    {
                        expr.result = Some(target_ty);
                    }
                }
            }
            (ExpressionNode::Call(_), _) => {
                if let ExpressionKind::Call {
                    callee: CallTarget::Boundary { boundary, .. },
                    ..
                } = &mut expr.kind
                    && expr.result != Some(target_ty)
                    && expr
                        .result
                        .and_then(|ty| ty.qualified(crate::body::Qualification::NONE))
                        == target_ty.qualified(crate::body::Qualification::NONE)
                    && let Some(rebound) =
                        self.context.rebind_boundary_overload(*boundary, target_ty)
                {
                    *boundary = rebound;
                    expr.result = Some(target_ty);
                }
            }
            (ExpressionNode::Borrow(borrow), _) => {
                if let ExpressionKind::Borrow { place, home, .. } = &mut expr.kind {
                    let target_handle = borrow.target;
                    match &mut place.kind {
                        ExpressionKind::OwnedTemporary {
                            value, scalar_home, ..
                        } => {
                            if value.result != Some(target_ty) {
                                self.coerce_literal_expression(target_handle, value, target_ty);
                            }
                            if value.result == Some(target_ty) {
                                *scalar_home = match target_ty {
                                    ValueType::Scalar(scalar, qual) => Some(
                                        self.context.intern_scalar_element_record(scalar, qual),
                                    ),
                                    _ => None,
                                };
                                place.result = Some(target_ty);
                                expr.result = Some(target_ty);
                            }
                        }
                        _ => {
                            if place.result != Some(target_ty) {
                                self.coerce_literal_expression(target_handle, place, target_ty);
                            }
                            if place.result == Some(target_ty) {
                                if matches!(place.kind, ExpressionKind::Slot(_))
                                    && let ValueType::Scalar(scalar, qualification) = target_ty
                                {
                                    if qualification.policy.is_some() {
                                        self.context
                                            .intern_scalar_element_record(scalar, qualification);
                                    }
                                    *home = Some(
                                        self.context.scalar_home_identity(scalar, qualification),
                                    );
                                }
                                expr.result = Some(target_ty);
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }

    /// The host only reads the activation identity. Check the source receiver
    /// before adapting it to the shared preparation boundary.
    pub(super) fn selection_receiver(&mut self, handle: ExpressionHandle) -> Checked<Expression> {
        use crate::lower::places::{borrowed_access, require_access};
        let receiver = self.lower_expression(handle)?;
        let mut current = &receiver;
        let mut at_receiver = true;
        loop {
            let access = match current.result {
                Some(ValueType::Record(record, ..)) => {
                    match self.context.records.get(record).map(|row| &row.shape) {
                        Some(StorageShape::Reference { access, .. }) => Some(*access),
                        _ => None,
                    }
                }
                _ => None,
            }
            .or_else(|| match current.kind {
                ExpressionKind::Slot(slot) => self.scope.borrowed_access(slot).map(borrowed_access),
                ExpressionKind::Borrow { access, .. } => Some(borrowed_access(access)),
                _ => None,
            });
            if let Some(access) = access {
                require_access(
                    self.machine_id,
                    receiver.source,
                    access,
                    terminal_psi::StructuralAccess::MutableBorrow,
                )?;
            } else if at_receiver {
                return Err(crate::reject(
                    self.machine_id,
                    receiver.source,
                    "Build selection requires a mutable reference to the current activation",
                ));
            }
            at_receiver = false;
            current = match &current.kind {
                ExpressionKind::Referent(base)
                | ExpressionKind::Borrow { place: base, .. }
                | ExpressionKind::Field { base, .. }
                | ExpressionKind::Index { base, .. }
                | ExpressionKind::Payload { base, .. } => base,
                _ => break,
            };
        }
        Ok(receiver)
    }

    pub(super) fn adapt_call_argument(
        &mut self,
        arg_handle: ExpressionHandle,
        mut arg_expr: Expression,
        position: usize,
        callee_sig_info: Option<&(Vec<ValueType>, Vec<(usize, language_core::ReferenceAccess)>)>,
    ) -> Expression {
        if let Some((params, borrowed)) = callee_sig_info {
            if let Some(&expected_ty) = params.get(position)
                && arg_expr.result != Some(expected_ty)
            {
                self.coerce_literal_expression(arg_handle, &mut arg_expr, expected_ty);
            }
            if let Some(access) = borrowed
                .iter()
                .find_map(|&(pos, acc)| (pos == position).then_some(acc))
                && !matches!(arg_expr.kind, ExpressionKind::Borrow { .. })
            {
                let arg_source = arg_expr.source;
                let is_ref_descriptor = matches!(
                    arg_expr.result,
                    Some(ValueType::Record(rec_id, _, _))
                        if matches!(
                            self.context.records.get(rec_id).map(|rec| &rec.shape),
                            Some(StorageShape::Reference { .. })
                        )
                );
                let place_expr = if is_ref_descriptor {
                    let referent_ty = params.get(position).copied().or(arg_expr.result);
                    Expression {
                        call_context: None,
                        kind: ExpressionKind::Referent(Box::new(arg_expr)),
                        result: referent_ty,
                        source: arg_source,
                    }
                } else {
                    arg_expr
                };
                let arg_result = place_expr.result;
                let home = if matches!(place_expr.kind, ExpressionKind::Slot(_))
                    && let Some(ValueType::Scalar(scalar, qualification)) = arg_result
                {
                    Some(self.context.scalar_home_identity(scalar, qualification))
                } else {
                    None
                };
                return Expression {
                    call_context: None,
                    kind: ExpressionKind::Borrow {
                        access,
                        place: Box::new(place_expr),
                        home,
                        window: None,
                    },
                    result: arg_result,
                    source: arg_source,
                };
            }
            return arg_expr;
        }
        // Fallback for dynamic `CallTarget::Selected` where the callee signature is not
        // directly available in `signatures`/`boundaries`.
        if let ExpressionKind::Slot(slot) = arg_expr.kind
            && let Some(access) = self.scope.borrowed_access(slot)
        {
            let arg_result = arg_expr.result;
            let arg_source = arg_expr.source;
            let home = match arg_result {
                Some(ValueType::Scalar(scalar, qualification)) => {
                    Some(self.context.scalar_home_identity(scalar, qualification))
                }
                _ => None,
            };
            return Expression {
                call_context: None,
                kind: ExpressionKind::Borrow {
                    access,
                    place: Box::new(arg_expr),
                    home,
                    window: None,
                },
                result: arg_result,
                source: arg_source,
            };
        }
        arg_expr
    }

    fn check_record_field_lifetime(
        &self,
        record_id: semantic_vocabulary::StructuralTypeId,
        destination: syntax_trees::types::TypeReferenceHandle,
        field_name: &str,
        value: &Expression,
    ) -> Checked<()> {
        if !destination.is_valid() {
            return Ok(());
        }
        let syntax = self.context.syntax;
        let Some(machine_decl) = self.context.machine_decl(self.source) else {
            return Ok(());
        };
        if machine_decl.lifetime_parameters.len() < 2 {
            return Ok(());
        }
        let Some(supplied_slot) = (match &value.kind {
            ExpressionKind::Slot(slot) => Some(*slot),
            ExpressionKind::Borrow { place, .. } => match place.kind {
                ExpressionKind::Slot(slot) => Some(slot),
                _ => None,
            },
            _ => None,
        }) else {
            return Ok(());
        };
        let Some(actual_life) = self.scope.slot_lifetime(supplied_slot) else {
            return Ok(());
        };
        let is_machine_lifetime = |candidate: &str| {
            machine_decl
                .lifetime_parameters
                .iter()
                .any(|param| param.as_str(syntax) == candidate)
        };
        if !is_machine_lifetime(actual_life) {
            return Ok(());
        }
        let Some(owner_item) = self
            .context
            .record_metadata_for(record_id)
            .and_then(|metadata| metadata.owner)
            .and_then(|symbol| self.context.item_for_symbol(symbol.raw()))
        else {
            return Ok(());
        };
        let syntax_trees::item::Item::Data(data_def) = syntax.items.item(owner_item) else {
            return Ok(());
        };
        if data_def.lifetime_parameters.is_empty() {
            return Ok(());
        }
        let dest_lifetimes: Vec<&str> = match syntax.type_references.type_reference(destination) {
            syntax_trees::types::TypeReferenceNode::Generic {
                lifetime_arguments, ..
            } => lifetime_arguments
                .iter()
                .map(|ident| ident.as_str(syntax))
                .collect(),
            syntax_trees::types::TypeReferenceNode::StaticSelection(selection)
            | syntax_trees::types::TypeReferenceNode::ConstructorCarrier(selection) => selection
                .application
                .as_ref()
                .map(|app| {
                    app.lifetime_arguments
                        .iter()
                        .map(|ident| ident.as_str(syntax))
                        .collect()
                })
                .unwrap_or_default(),
            _ => return Ok(()),
        };
        if dest_lifetimes.len() != data_def.lifetime_parameters.len() {
            return Ok(());
        }
        let declared_field_life =
            syntax
                .items
                .data_members(data_def.members)
                .iter()
                .find_map(|member| {
                    let syntax_trees::item::DataMember::Field(field) = member else {
                        return None;
                    };
                    (field.name.as_str(syntax) == field_name)
                        .then(|| reference_lifetime_name(syntax, field.type_reference))
                        .flatten()
                });
        let Some(declared_field_life) = declared_field_life else {
            return Ok(());
        };
        let Some(expected_life) = data_def
            .lifetime_parameters
            .iter()
            .position(|param| param.as_str(syntax) == declared_field_life)
            .and_then(|index| dest_lifetimes.get(index).copied())
        else {
            return Ok(());
        };
        if is_machine_lifetime(expected_life) && actual_life != expected_life {
            return Err(crate::reject(
                self.machine_id,
                value.source,
                format!(
                    "this view is of the region of another lifetime of the machine than the field it initializes names: nothing relates two lifetimes of one machine while reading the body of `{}`",
                    self.names.machine,
                ),
            ));
        }
        Ok(())
    }

    fn check_implementation_regions(
        &self,
        expression: &Expression,
        expected: &[String],
    ) -> Checked<()> {
        if matches!(expression.kind, ExpressionKind::Record { .. }) {
            // A fresh constructor takes its regions from the destination type.
            return Ok(());
        }
        let supplied = self.forwarded_regions(expression, Some(expected))?;
        if supplied != expected {
            return Err(crate::reject(
                self.machine_id,
                expression.source,
                "an implementation argument must retain its captured region",
            ));
        }
        Ok(())
    }

    fn forwarded_regions(
        &self,
        expression: &Expression,
        destination: Option<&[String]>,
    ) -> Checked<Vec<String>> {
        let unavailable = || {
            refuse(
                self.machine_id,
                Construct::Machine,
                Unserved::Call("unresolved implementation region binding"),
            )
        };
        match &expression.kind {
            ExpressionKind::Slot(slot) => self
                .scope
                .implementation_regions
                .iter()
                .find(|(position, _)| position == slot)
                .map(|(_, regions)| regions.clone())
                .ok_or_else(unavailable),
            ExpressionKind::Call {
                callee: CallTarget::Machine(target),
                arguments,
                ..
            } => {
                let plan = self
                    .context
                    .machine_plans
                    .iter()
                    .find(|plan| plan.machine_id == *target)
                    .ok_or_else(unavailable)?;
                let declaration = self
                    .context
                    .machine_decl(plan.source)
                    .ok_or_else(unavailable)?;
                let items = &self.context.syntax.items;
                let state = items.state(
                    *items
                        .state_handles(declaration.states)
                        .get(plan.state_index)
                        .ok_or_else(unavailable)?,
                );
                let mut result = self.context.implementation_regions(state.return_type);
                if result.is_empty() {
                    return Err(unavailable());
                }
                // Bind in the callee's namespace. The caller can have an unrelated
                // lifetime with the very same spelling as the callee's binder.
                let mut bindings = Vec::new();
                for (&parameter, argument) in items
                    .state_parameters(state.parameters)
                    .iter()
                    .zip(arguments)
                {
                    let formal = self
                        .context
                        .implementation_regions(items.state_parameter(parameter).type_reference);
                    if formal.is_empty() {
                        continue;
                    }
                    let actual = self.forwarded_regions(argument, None)?;
                    if formal.len() != actual.len() {
                        return Err(unavailable());
                    }
                    for (binder, region) in formal.into_iter().zip(actual) {
                        if bindings
                            .iter()
                            .any(|(name, bound)| name == &binder && bound != &region)
                        {
                            return Err(crate::reject(
                                self.machine_id,
                                expression.source,
                                "inconsistent implementation region arguments",
                            ));
                        }
                        bindings.push((binder, region));
                    }
                }
                for (position, region) in result.iter_mut().enumerate() {
                    if let Some((_, actual)) = bindings.iter().find(|(binder, _)| binder == region)
                    {
                        *region = actual.clone();
                    } else {
                        // An output-only binder is caller-chosen. The callee's
                        // body must still prove its result for that binder.
                        let chosen = destination
                            .and_then(|regions| regions.get(position))
                            .ok_or_else(unavailable)?;
                        bindings.push((region.clone(), chosen.clone()));
                        *region = chosen.clone();
                    }
                }
                Ok(result)
            }
            _ => Err(unavailable()),
        }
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

    fn wrap_returned_reference(&self, mut expr: Expression) -> Expression {
        match &mut expr.kind {
            ExpressionKind::Match { arms, default, .. } => {
                for (_, arm_expr) in arms.iter_mut() {
                    let placeholder = Expression {
                        call_context: None,
                        kind: ExpressionKind::Boolean(false),
                        result: None,
                        source: arm_expr.source,
                    };
                    let taken = std::mem::replace(arm_expr, placeholder);
                    *arm_expr = self.wrap_returned_reference(taken);
                }
                if let Some(default_expr) = default.take() {
                    *default = Some(Box::new(self.wrap_returned_reference(*default_expr)));
                }
                if self.return_reference_access.is_some()
                    && let Some(ret_ty) = self.result_type
                {
                    expr.result = Some(ret_ty);
                }
                return expr;
            }
            ExpressionKind::Block {
                value: Some(tail), ..
            } => {
                let placeholder = Expression {
                    call_context: None,
                    kind: ExpressionKind::Boolean(false),
                    result: None,
                    source: tail.source,
                };
                let taken = std::mem::replace(tail.as_mut(), placeholder);
                **tail = self.wrap_returned_reference(taken);
                if self.return_reference_access.is_some()
                    && let Some(ret_ty) = self.result_type
                {
                    expr.result = Some(ret_ty);
                }
                return expr;
            }
            _ => {}
        }
        if let Some(access) = self.return_reference_access {
            let expected_structural_access = match access {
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
            if let Some(ValueType::Record(record_id, _, _)) = expr.result
                && let Some(StorageShape::Reference {
                    access: expr_access,
                    ..
                }) = self.context.records.get(record_id).map(|rec| &rec.shape)
                && *expr_access == expected_structural_access
            {
                return expr;
            }
            if matches!(
                expr.kind,
                ExpressionKind::CollectionView { .. }
                    | ExpressionKind::CollectionSubslice { .. }
                    | ExpressionKind::CollectionFixedArray { .. }
                    | ExpressionKind::Call { .. }
            ) {
                return expr;
            }
            if matches!(expr.kind, ExpressionKind::Borrow { .. }) {
                if let Some(ret_ty) = self.result_type {
                    expr.result = Some(ret_ty);
                }
                return expr;
            }
            let expr_source = expr.source;
            let home = if matches!(expr.kind, ExpressionKind::Slot(_))
                && let Some(ValueType::Scalar(scalar, qualification)) = expr.result
            {
                Some(self.context.scalar_home_identity(scalar, qualification))
            } else {
                None
            };
            let ret_result = self.result_type.or(expr.result);
            return Expression {
                call_context: None,
                kind: ExpressionKind::Borrow {
                    access,
                    place: Box::new(expr),
                    home,
                    window: None,
                },
                result: ret_result,
                source: expr_source,
            };
        }
        // When returning a borrowed slice (`@mutable [T]` / `@[T]`), unwrap a
        // call-argument `Borrow` wrapper around `CollectionView`/`CollectionSubslice`
        // so persistent return lowering locates the slice descriptor directly.
        let returns_slice_view = matches!(
            self.result_type,
            Some(ValueType::Record(rec_id, _, _))
                if matches!(
                    self.context.records.get(rec_id).map(|rec| &rec.shape),
                    Some(
                        StorageShape::ByteSequence(
                            terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                        ) | StorageShape::ElementView { .. }
                    )
                )
        );
        if returns_slice_view
            && matches!(
                expr.kind,
                ExpressionKind::Borrow { ref place, .. }
                    if matches!(
                        place.kind,
                        ExpressionKind::CollectionView { .. }
                            | ExpressionKind::CollectionSubslice { .. }
                    )
            )
            && let ExpressionKind::Borrow { place, .. } = expr.kind
        {
            return *place;
        }
        expr
    }

    fn lower_statement(
        &mut self,
        statement_handle: StatementHandle,
        is_tail: bool,
        out: &mut Vec<Statement>,
    ) -> Checked<()> {
        let node = self
            .context
            .syntax
            .statements
            .statement(statement_handle)
            .clone();
        match node {
            StatementNode::LocalData(local)
                if local.role == language_core::LocalBindingRole::RecordPattern =>
            {
                // The parser emits the field bindings separately. The marker consumes
                // the subject in place, without moving it to an unused temporary.
                let subject = self.lower_expression(local.initial_value)?;
                let Some(ValueType::Record(record, ..)) = subject.result else {
                    return Err(refuse(
                        self.machine_id,
                        Construct::Machine,
                        Unserved::Expression("record pattern needs a record"),
                    ));
                };
                let definition = self.context.records.get(record).ok_or_else(|| {
                    refuse(
                        self.machine_id,
                        Construct::Machine,
                        Unserved::Expression("record pattern has no definition"),
                    )
                })?;
                if !definition.is_copyable() {
                    let roster = self
                        .context
                        .syntax
                        .expressions
                        .match_fields(local.pattern_fields);
                    if !matches!(definition.shape, StorageShape::Record(_))
                        || roster.len() != definition.fields().len()
                        || !definition.fields().iter().all(|field| {
                            roster
                                .iter()
                                .filter(|entry| {
                                    entry.member.as_str(self.context.syntax) == field.identity
                                })
                                .count()
                                == 1
                        })
                    {
                        return Err(crate::reject(
                            self.machine_id,
                            subject.source,
                            "a consuming pattern must cover each record field exactly once",
                        ));
                    }
                    out.push(Statement::Decompose { subject });
                }
                Ok(())
            }
            StatementNode::LocalData(local) => {
                // A record pattern is a marker. The parser emits its bound
                // fields as the following locals, reading the original place.
                if local.role == language_core::LocalBindingRole::RecordPattern {
                    let subject = self.lower_expression(local.initial_value)?;
                    let mut place = &subject;
                    while let ExpressionKind::Field { base, .. } = &place.kind {
                        place = base;
                    }
                    if let ExpressionKind::Slot(slot) = place.kind
                        && let Some(ValueType::Record(record_id, ..)) = subject.result
                        && let Some(record) = self.context.records.get(record_id)
                        && matches!(record.shape, StorageShape::Record(_))
                    {
                        let fields = self
                            .context
                            .syntax
                            .expressions
                            .match_fields(local.pattern_fields);
                        let names = &self
                            .context
                            .record_metadata_for(record_id)
                            .ok_or_else(|| {
                                refuse(
                                    self.machine_id,
                                    Construct::Machine,
                                    Unserved::Statement("missing pattern record"),
                                )
                            })?
                            .field_names;
                        if fields.len() != names.len()
                            || names.iter().enumerate().any(|(index, name)| {
                                fields
                                    .iter()
                                    .filter(|field| match field.selector {
                                        language_core::PatternSelector::Name => {
                                            field.member.as_str(self.context.syntax) == name
                                        }
                                        language_core::PatternSelector::Position(position) => {
                                            position as usize == index
                                        }
                                        _ => false,
                                    })
                                    .count()
                                    != 1
                            })
                        {
                            return Err(refuse(
                                self.machine_id,
                                Construct::Machine,
                                Unserved::Statement("incomplete record pattern"),
                            ));
                        }
                        if self.scope.borrowed_access(slot).is_none()
                            && (!record.is_copyable() || record.cleanup.is_some())
                        {
                            out.push(Statement::Decompose { subject });
                        }
                        return Ok(());
                    }
                }
                if super::indexed::family(self.context, local.type_reference).is_some() {
                    if local.relevance != language_core::BindingRelevance::Erased
                        || local.is_mutable
                        || !local.initial_value.is_valid()
                    {
                        return Err(refuse(
                            self.machine_id,
                            Construct::Machine,
                            Unserved::Statement(
                                "indexed evidence must be an immutable erased binding",
                            ),
                        ));
                    }
                    let applied = self.evidence.initialize(
                        self.context,
                        self.scope,
                        self.machine_id,
                        local.type_reference,
                        local.initial_value,
                    )?;
                    let symbol = self
                        .context
                        .resolved
                        .local_symbol(self.context.dense_index, statement_handle)
                        .map(|symbol| symbol.raw());
                    let ty = ValueType::plain(ScalarType::Boolean);
                    let slot = self.scope.push_local(
                        ty,
                        symbol,
                        local.name.as_str(self.context.syntax).to_owned(),
                    );
                    self.evidence.held.push((slot, applied));
                    out.push(Statement::Witness {
                        slot,
                        term: Expression {
                            call_context: None,
                            kind: ExpressionKind::Boolean(true),
                            result: Some(ty),
                            source: self.origin_for_expression(local.initial_value),
                        },
                    });
                    return Ok(());
                }
                let raw_type_id = self
                    .context
                    .local_statement_type(statement_handle, local.type_reference)
                    .or_else(|| {
                        if local.initial_value.is_valid() {
                            self.context
                                .effective_expression_type(self.active_spec, local.initial_value)
                        } else {
                            None
                        }
                    })
                    .ok_or_else(|| {
                        refuse(
                            self.machine_id,
                            Construct::Machine,
                            Unserved::Statement("local binding missing TypeId in TypedSideTable"),
                        )
                    })?;
                let concrete_type_id =
                    substitute_generic_param_type(self.context, raw_type_id, self.spec_type_args);
                let is_ref = self.context.reference_access(concrete_type_id).is_some();
                let is_recast_init = is_ref
                    && local.initial_value.is_valid()
                    && matches!(
                        self.context.syntax.expressions.expression(local.initial_value),
                        ExpressionNode::Cast(cast) if cast.form.recast_access().is_some()
                    );
                let mut value_type = self
                    .context
                    .lower_type_for_reference(
                        self.machine_id,
                        local.type_reference,
                        concrete_type_id,
                        self.spec_type_args,
                    )?
                    .ok_or_else(|| {
                        refuse(
                            self.machine_id,
                            Construct::Machine,
                            Unserved::Statement("unit local binding not supported"),
                        )
                    })?;
                let is_slice_view_local = matches!(
                    value_type,
                    ValueType::Record(rec_id, _, _)
                        if matches!(
                            self.context.records.get(rec_id).map(|rec| &rec.shape),
                            Some(
                                StorageShape::ByteSequence(
                                    terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                                ) | StorageShape::ElementView { .. }
                            )
                        )
                );
                // A loan lives until the last use of its descriptor, even for
                // a shared borrow under a domain cast. Views carry their own loan.
                let borrows_place = is_ref && local.initial_value.is_valid() && {
                    let expressions = &self.context.syntax.expressions;
                    let mut initializer = expressions.expression(local.initial_value);
                    while let ExpressionNode::Cast(cast) = initializer {
                        initializer = expressions.expression(cast.value);
                    }
                    matches!(initializer, ExpressionNode::Borrow(_))
                        || matches!(
                            initializer,
                            ExpressionNode::Call(_)
                                if self.is_native_borrow_call_expr(local.initial_value)
                        )
                };
                let declared_referent_type = value_type;
                let is_stored_ref_local = is_ref
                    && (local.is_mutable
                        || (!is_slice_view_local && (is_recast_init || borrows_place)));
                if is_stored_ref_local {
                    let stored_access = if local.type_reference.is_valid()
                        && let syntax_trees::types::TypeReferenceNode::Reference { access, .. } =
                            self.context
                                .syntax
                                .type_references
                                .type_reference(local.type_reference)
                    {
                        *access
                    } else {
                        self.context
                            .reference_access(concrete_type_id)
                            .unwrap_or(language_core::ReferenceAccess::Shared)
                    };
                    let structural_access = match stored_access {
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
                    let ref_record_id = self.context.intern_reference_record(
                        self.machine_id,
                        value_type,
                        structural_access,
                    )?;
                    let ref_qual = value_type.qualification();
                    let ref_regions = match value_type {
                        ValueType::Record(_, _, regions) => regions,
                        _ => Default::default(),
                    };
                    value_type = ValueType::Record(ref_record_id, ref_qual, ref_regions);
                }
                let local_symbol = self
                    .context
                    .resolved
                    .local_symbol(self.context.dense_index, statement_handle)
                    .map(|symbol| symbol.raw());
                let local_name = local.name.as_str(self.context.syntax).to_owned();
                let needs_home = self
                    .borrowed_local_names
                    .iter()
                    .any(|name| name == &local_name);
                let slot = self.scope.push_local(value_type, local_symbol, local_name);
                if local.is_mutable {
                    self.scope.mark_mutable(slot);
                }
                let local_dom = self
                    .context
                    .semantic_domain_for_type_reference(local.type_reference);
                self.scope.set_domain(slot, local_dom);
                let regions = self.context.implementation_regions(local.type_reference);
                if !regions.is_empty() {
                    self.scope.implementation_regions.push((slot, regions));
                }
                if is_ref && !is_stored_ref_local {
                    let access = if local.type_reference.is_valid()
                        && let syntax_trees::types::TypeReferenceNode::Reference { access, .. } =
                            self.context
                                .syntax
                                .type_references
                                .type_reference(local.type_reference)
                    {
                        *access
                    } else {
                        self.context
                            .reference_access(concrete_type_id)
                            .unwrap_or(language_core::ReferenceAccess::Shared)
                    };
                    self.scope.mark_borrowed(slot, access);
                }

                let indexed = self.bind_marker(
                    slot,
                    local.type_reference,
                    local.is_mutable,
                    local.initial_value,
                )?;
                let local_is_erased = local.relevance == language_core::BindingRelevance::Erased;
                if local_is_erased {
                    self.scope.mark_erased(slot);
                }
                self.scope.set_lifetime(
                    slot,
                    reference_lifetime_name(self.context.syntax, local.type_reference),
                );
                if local.initial_value.is_valid() {
                    let saved_erased_context = self.erased_context;
                    if local_is_erased {
                        self.erased_context = true;
                    }
                    let lowered_init = match indexed {
                        Some(value) => Ok(value),
                        None => self.lower_expression_into(
                            local.initial_value,
                            local.type_reference,
                            Some(value_type),
                            true,
                        ),
                    };
                    self.erased_context = saved_erased_context;
                    let mut init_expr = lowered_init?;
                    if !local.type_reference.is_valid()
                        && let Some(actual) = init_expr.result
                        && !actual.qualification().domains.is_empty()
                        && value_type.qualified(actual.qualification()) == Some(actual)
                    {
                        value_type = actual;
                        self.scope.slots[slot] = actual;
                    }
                    let init_is_ref_descriptor_early = matches!(
                        init_expr.result,
                        Some(ValueType::Record(rec_id, _, _))
                            if matches!(
                                self.context.records.get(rec_id).map(|rec| &rec.shape),
                                Some(StorageShape::Reference { .. })
                            )
                    );
                    let expected_local_type =
                        if is_stored_ref_local && !init_is_ref_descriptor_early {
                            declared_referent_type
                        } else {
                            value_type
                        };
                    if let ValueType::Record(expected_record, expected, _) = expected_local_type
                        && let Some(ValueType::Record(actual_record, actual, _)) = init_expr.result
                        && expected_record == actual_record
                        && expected.domains != actual.domains
                    {
                        let carrier = super::contracts::carrier_name_for_type_reference(
                            self.context,
                            local.type_reference,
                        )
                        .unwrap_or_else(|| "value".to_owned());
                        let body_owner = &self.names.machine;
                        let detail = match (actual.domains.is_empty(), expected.domains.is_empty())
                        {
                            (true, false) => format!(
                                "this value's type carries no domain and the local it initializes declares {} while reading the body of `{body_owner}`",
                                self.context.format_domain_set(expected.domains, &carrier),
                            ),
                            (false, true) => format!(
                                "this value's type carries {} and the local it initializes declares no domain while reading the body of `{body_owner}`",
                                self.context.format_domain_set(actual.domains, &carrier),
                            ),
                            _ => format!(
                                "this value's type carries {} and the local it initializes declares {} while reading the body of `{body_owner}`",
                                self.context.format_domain_set(actual.domains, &carrier),
                                self.context.format_domain_set(expected.domains, &carrier),
                            ),
                        };
                        return Err(crate::reject(self.machine_id, init_expr.source, detail));
                    }
                    if let ValueType::Record(record, ..) = value_type
                        && self.context.records.get(record).is_some_and(|ty| {
                            ty.erased
                                .iter()
                                .any(|field| field.value_parameter.is_some())
                        })
                        && !matches!(init_expr.kind, ExpressionKind::Record { .. })
                    {
                        let source = init_expr.source;
                        let indices = self
                            .record_witnesses(record, None, local.type_reference, None, source)?
                            .into_iter()
                            .map(|(field, term)| {
                                (field, crate::body::ValueIndexExpectation::Expression(term))
                            })
                            .collect();
                        init_expr = Expression {
                            call_context: None,
                            result: init_expr.result,
                            source,
                            kind: ExpressionKind::RequireValueIndices {
                                operand: Box::new(init_expr),
                                indices,
                            },
                        };
                    }
                    if let Some((_, expected)) = self
                        .scope
                        .implementation_regions
                        .iter()
                        .find(|(position, _)| *position == slot)
                    {
                        self.check_implementation_regions(&init_expr, expected)?;
                    }
                    let init_is_ref_descriptor = matches!(
                        init_expr.result,
                        Some(ValueType::Record(rec_id, _, _))
                            if matches!(
                                self.context.records.get(rec_id).map(|rec| &rec.shape),
                                Some(StorageShape::Reference { .. })
                            )
                    );
                    if is_slice_view_local {
                        let source = init_expr.source;
                        self.coerce_reference_field_value(&mut init_expr, value_type, source);
                    }
                    if let Some(ValueType::Scalar(carrier, qualification)) = init_expr.result
                        && !qualification.domains.is_empty()
                        && value_type.scalar() == Some(carrier)
                    {
                        // A binding aliases the produced scalar. Keep its exact
                        // application until an explicit domain removal creates a new value.
                        // Issued domains already have a closed identity on the
                        // local type. Only resolve a resident application when
                        // the type pool has supplied the bare carrier.
                        let declared = if value_type.qualification().domains.is_empty() {
                            self.context.resident_qualification(
                                self.machine_id,
                                carrier,
                                local.type_reference,
                                self.spec_type_args,
                            )?
                        } else {
                            value_type.qualification()
                        };
                        if qualification != declared {
                            return Err(crate::reject(
                                self.machine_id,
                                init_expr.source,
                                "local domain differs from the supplied scalar application",
                            ));
                        }
                        value_type = ValueType::Scalar(carrier, declared);
                        self.scope.slots[slot] = value_type;
                    }
                    if !is_ref
                        && init_expr.result != Some(value_type)
                        && !self.coerce_accessor_read(&mut init_expr, value_type)?
                    {
                        self.coerce_literal_expression(
                            local.initial_value,
                            &mut init_expr,
                            value_type,
                        );
                    }
                    if is_stored_ref_local {
                        let init_source = init_expr.source;
                        if let Some(span) = init_source.span() {
                            let binder = self
                                .names
                                .intern_local_binder(local.name.as_str(self.context.syntax));
                            self.names.push_binding(span, binder);
                        }
                        self.coerce_reference_field_value(&mut init_expr, value_type, init_source);
                    }
                    if local.relevance == language_core::BindingRelevance::Erased {
                        out.push(Statement::Witness {
                            slot,
                            term: init_expr,
                        });
                    } else if is_ref && !is_stored_ref_local && init_is_ref_descriptor {
                        let is_non_write_match = matches!(
                            init_expr.kind,
                            ExpressionKind::Match { .. }
                        ) && matches!(
                            init_expr.result,
                            Some(ValueType::Record(ref_rec_id, _, _))
                                if matches!(
                                    self.context.records.get(ref_rec_id).map(|rec| &rec.shape),
                                    Some(StorageShape::Reference { access, .. })
                                        if *access != terminal_psi::StructuralAccess::WriteOnlyBorrow
                                )
                        );
                        if is_non_write_match {
                            let referent_expr = Expression {
                                call_context: None,
                                kind: ExpressionKind::Referent(Box::new(init_expr)),
                                result: Some(value_type),
                                source: self.origin_for_expression(local.initial_value),
                            };
                            out.push(Statement::Observe {
                                slot,
                                value: referent_expr,
                                home: None,
                            });
                        } else {
                            if let Some(ref_ty) = init_expr.result {
                                self.scope.slots[slot] = ref_ty;
                            }
                            self.scope.borrowed_slots[slot] = None;
                            out.push(Statement::Bind {
                                slot,
                                value: init_expr,
                            });
                        }
                    } else if is_ref
                        && !is_stored_ref_local
                        && let ExpressionKind::Slot(original) = init_expr.kind
                    {
                        out.push(Statement::CaptureReference { slot, original });
                    } else if is_ref
                        && !is_stored_ref_local
                        && let ExpressionKind::Borrow { place, home, .. } = init_expr.kind
                    {
                        if let ExpressionKind::Slot(original) = place.kind {
                            out.push(Statement::CaptureReference { slot, original });
                        } else {
                            out.push(Statement::Observe {
                                slot,
                                value: *place,
                                home,
                            });
                        }
                    } else if is_ref && !is_stored_ref_local {
                        out.push(Statement::Observe {
                            slot,
                            value: init_expr,
                            home: None,
                        });
                    } else if needs_home
                        && let ValueType::Scalar(scalar, qualification) = value_type
                    {
                        self.scope.mark_homed(slot);
                        if qualification.policy.is_some() {
                            self.context
                                .intern_scalar_element_record(scalar, qualification);
                        }
                        let home = Some(self.context.scalar_home_identity(scalar, qualification));
                        let source = SourceOrigin::of(local.name.source_span());
                        out.push(Statement::Declare {
                            slot,
                            home: home.clone(),
                            source,
                        });
                        out.push(Statement::Store {
                            slot_home: home,
                            destination: Expression {
                                call_context: None,
                                kind: ExpressionKind::Slot(slot),
                                result: Some(value_type),
                                source,
                            },
                            value: init_expr,
                            source,
                        });
                    } else {
                        if needs_home && matches!(value_type, ValueType::Record(..)) {
                            self.scope.mark_homed(slot);
                        }
                        out.push(Statement::Bind {
                            slot,
                            value: init_expr,
                        });
                    }
                } else {
                    let home = match value_type {
                        ValueType::Scalar(scalar, qualification) => {
                            self.scope.mark_homed(slot);
                            if qualification.policy.is_some() {
                                self.context
                                    .intern_scalar_element_record(scalar, qualification);
                            }
                            Some(self.context.scalar_home_identity(scalar, qualification))
                        }
                        ValueType::Record(..) | ValueType::Rigid(_) => None,
                    };
                    out.push(Statement::Declare {
                        slot,
                        home,
                        source: SourceOrigin::of(local.name.source_span()),
                    });
                }
                Ok(())
            }
            StatementNode::Assignment(assignment) => {
                if let ExpressionNode::Name { members, .. } = *self
                    .context
                    .syntax
                    .expressions
                    .expression(assignment.target)
                    && let [ident] = self
                        .context
                        .syntax
                        .expressions
                        .identifier_path_members(members)
                    && ident.as_str(self.context.syntax) == "_"
                {
                    let value = self.lower_expression(assignment.value)?;
                    out.push(Statement::Evaluate {
                        expression: value,
                        discards_result: true,
                    });
                    return Ok(());
                }
                let target_expr = self.lower_expression(assignment.target)?;
                let mut value = self.lower_expression(assignment.value)?;
                if let Some(accessor_stmt) = self.accessor_write_statement(
                    target_expr.clone(),
                    value.clone(),
                    self.origin_for_expression(assignment.target),
                )? {
                    out.push(accessor_stmt);
                    return Ok(());
                }
                if let Some(dest_ty) = target_expr.result {
                    let value_source = self.origin_for_expression(assignment.value);
                    if !self.coerce_reference_field_value(&mut value, dest_ty, value_source)
                        && value.result != Some(dest_ty)
                    {
                        self.coerce_literal_expression(assignment.value, &mut value, dest_ty);
                    }
                    self.reject_local_borrow_escape(&target_expr, dest_ty, &value)?;
                }
                if let ExpressionKind::Slot(slot) = target_expr.kind {
                    if matches!(
                        self.context
                            .syntax
                            .expressions
                            .expression(assignment.target),
                        ExpressionNode::Name { .. }
                    ) {
                        if self.scope.is_borrowed(slot) {
                            return Err(crate::reject(
                                self.machine_id,
                                self.origin_for_expression(assignment.target),
                                "this reference binding is immutable. A store through a writable reference uses `$`",
                            ));
                        }
                        if !self.scope.is_mutable(slot) {
                            return Err(crate::reject(
                                self.machine_id,
                                self.origin_for_expression(assignment.target),
                                "writing to an immutable owned binding requires `mutable`",
                            ));
                        }
                    }
                    if let Some((_, expected)) = self
                        .scope
                        .implementation_regions
                        .iter()
                        .find(|(position, _)| *position == slot)
                    {
                        self.check_implementation_regions(&value, expected)?;
                    }
                    if let Some(ValueType::Record(record, ..)) = target_expr.result
                        && let Some(record) = self.context.records.get(record)
                        && record
                            .erased
                            .iter()
                            .any(|field| field.value_parameter.is_some())
                    {
                        let indices = record
                            .erased
                            .iter()
                            .filter(|field| field.value_parameter.is_some())
                            .map(|field| {
                                (
                                    field.id,
                                    crate::body::ValueIndexExpectation::SameAsSlot(slot),
                                )
                            })
                            .collect();
                        value = Expression {
                            call_context: None,
                            source: value.source,
                            result: value.result,
                            kind: ExpressionKind::RequireValueIndices {
                                operand: Box::new(value),
                                indices,
                            },
                        };
                    }
                    let is_outer_scalar = self.block_floor.is_some_and(|floor| slot < floor)
                        && matches!(target_expr.result, Some(ValueType::Scalar(..)));
                    let is_record = matches!(target_expr.result, Some(ValueType::Record(..)));
                    if self.scope.is_borrowed(slot)
                        || self.scope.is_homed(slot)
                        || is_record
                        || is_outer_scalar
                    {
                        let slot_home = if (self.scope.is_homed(slot) || is_outer_scalar)
                            && let Some(ValueType::Scalar(scalar, qualification)) =
                                target_expr.result
                        {
                            Some(self.context.scalar_home_identity(scalar, qualification))
                        } else {
                            None
                        };
                        out.push(Statement::Store {
                            slot_home,
                            destination: target_expr,
                            value,
                            source: self.origin_for_expression(assignment.target),
                        });
                    } else {
                        out.push(Statement::Bind { slot, value });
                    }
                } else {
                    out.push(Statement::Store {
                        slot_home: None,
                        destination: target_expr,
                        value,
                        source: self.origin_for_expression(assignment.target),
                    });
                }
                Ok(())
            }
            StatementNode::Call(call) => {
                if super::build_ops::try_lower_designated_build_statement(
                    self,
                    call.expression,
                    false,
                    out,
                )? {
                    return Ok(());
                }
                if self.try_lower_reflection_field_visit(call.expression, out)? {
                    return Ok(());
                }
                let expression = self.lower_suspension_root(call.expression)?;
                let is_tail_unit_call = is_tail
                    && !self.has_result
                    && expression.result.is_none()
                    && matches!(expression.kind, ExpressionKind::Call { .. });
                if (is_tail && !call.discards_result && self.has_result) || is_tail_unit_call {
                    let source = expression.source;
                    out.push(Statement::Arm {
                        guard: ArmGuard::Always,
                        target: Target::Value(expression),
                        source,
                    });
                } else {
                    out.push(Statement::Evaluate {
                        expression,
                        discards_result: call.discards_result,
                    });
                }
                Ok(())
            }
            StatementNode::ProofOutputBindingStatement(proof_stmt) => {
                let expression = self.lower_suspension_root(proof_stmt.call)?;
                out.push(Statement::Evaluate {
                    expression,
                    discards_result: false,
                });
                Ok(())
            }
            StatementNode::Expression(expr_handle) => {
                if super::build_ops::try_lower_designated_build_statement(
                    self,
                    expr_handle,
                    is_tail,
                    out,
                )? {
                    return Ok(());
                }
                if self.try_lower_reflection_field_visit(expr_handle, out)? {
                    return Ok(());
                }
                let expression = if is_tail
                    && matches!(
                        self.context.syntax.expressions.expression(expr_handle),
                        ExpressionNode::StructLiteral(_)
                    ) {
                    self.lower_expression_into(
                        expr_handle,
                        self.return_type,
                        self.result_type,
                        true,
                    )?
                } else {
                    self.lower_suspension_root(expr_handle)?
                };
                if is_tail {
                    let source = expression.source;
                    let target = if expression.result.is_some() {
                        Target::Value(self.wrap_returned_reference(expression))
                    } else {
                        out.push(Statement::Evaluate {
                            expression,
                            discards_result: false,
                        });
                        Target::Unit
                    };
                    out.push(Statement::Arm {
                        guard: ArmGuard::Always,
                        target,
                        source,
                    });
                } else {
                    out.push(Statement::Evaluate {
                        expression,
                        discards_result: false,
                    });
                }
                Ok(())
            }
            StatementNode::Transition(transition) => {
                let guard = match transition.guard {
                    TransitionGuardNode::Always => ArmGuard::Always,
                    TransitionGuardNode::When(condition) => {
                        let condition_expr = self.lower_expression(condition)?;
                        if transition.ends_dispatch {
                            ArmGuard::Final(condition_expr)
                        } else {
                            ArmGuard::When(condition_expr)
                        }
                    }
                };
                let target = match transition.exit {
                    TransitionExit::Crash(cause) => Target::Crash(lower_crash_cause(cause)),
                    TransitionExit::Ordinary => self.lower_transition_target(transition.target)?,
                };
                out.push(Statement::Arm {
                    guard,
                    target,
                    source: SourceOrigin::of(transition.source_span),
                });
                Ok(())
            }
            StatementNode::Dispatch(dispatch_handle) => {
                let dispatch = self
                    .context
                    .syntax
                    .statements
                    .dispatch(dispatch_handle)
                    .clone();
                let subjects: Vec<ExpressionHandle> = self
                    .context
                    .syntax
                    .statements
                    .expression_handles(dispatch.subjects)
                    .to_vec();
                if subjects.is_empty() {
                    // Guard-only transition { cond -> target, _ -> fallback }
                    let arm_count = dispatch.arms.len();
                    for (arm_index, arm) in dispatch.arms.iter().enumerate() {
                        let is_last = arm_index + 1 == arm_count;
                        let (guard, taken_unconditionally) = match arm.guard {
                            TransitionGuardNode::Always => (ArmGuard::Always, true),
                            TransitionGuardNode::When(condition) => {
                                let is_type_guard = self.is_compile_time_type_guard(condition);
                                let cond_expr = self.lower_expression(condition)?;
                                // Only compile-time type-equality guards (`T == u64` in generic
                                // specializations) prune unreachable arms during Stage 05.
                                // Runtime boolean guard arms (`false -> ...` or arms after
                                // `true -> ...`) remain in unoptimized Psi so Stage 06 checks
                                // the unoptimized program and optional CFG cleanup belongs to
                                // `ControlFlowCleanup`.
                                if is_type_guard
                                    && matches!(cond_expr.kind, ExpressionKind::Boolean(false))
                                {
                                    continue;
                                }
                                if is_type_guard
                                    && matches!(cond_expr.kind, ExpressionKind::Boolean(true))
                                {
                                    (ArmGuard::Always, true)
                                } else if is_last {
                                    (ArmGuard::Final(cond_expr), false)
                                } else {
                                    (ArmGuard::When(cond_expr), false)
                                }
                            }
                        };
                        let target = self.lower_transition_target(arm.target)?;
                        out.push(Statement::Arm {
                            guard,
                            target,
                            source: SourceOrigin::of(arm.source_span),
                        });
                        if taken_unconditionally {
                            break;
                        }
                    }
                    return Ok(());
                }
                if subjects.len() == 1 {
                    let mut subject_expr = self.lower_suspension_root(subjects[0])?;
                    if let Some(ValueType::Record(record_id, _, _)) = subject_expr.result {
                        if !matches!(subject_expr.kind, ExpressionKind::Slot(_)) {
                            let subject_type = subject_expr.result.expect("record result type");
                            let temp_slot = self.scope.push_local(
                                subject_type,
                                None,
                                format!("__dispatch_subject_{}", self.scope.slots.len()),
                            );
                            // Freeze selectors without moving the selected storage.
                            out.push(if is_place_expression(&subject_expr) {
                                Statement::Observe {
                                    slot: temp_slot,
                                    value: subject_expr,
                                    home: None,
                                }
                            } else {
                                Statement::Bind {
                                    slot: temp_slot,
                                    value: subject_expr,
                                }
                            });
                            subject_expr = Expression {
                                call_context: None,
                                kind: ExpressionKind::Slot(temp_slot),
                                result: Some(subject_type),
                                source: SourceOrigin::of(dispatch.source_span),
                            };
                        }
                        let mut arms = Vec::new();
                        let mut default_arm = None;
                        for arm in &dispatch.arms {
                            let arm_origin = SourceOrigin::of(arm.source_span);
                            let saved_subjects_len = self.saved_subjects.len();
                            let first_pat = arm.patterns.first();
                            let has_valid_capture =
                                first_pat.is_some_and(|pat| pat.capture.is_valid());
                            if let Some(pat) = first_pat
                                && pat.capture.is_valid()
                            {
                                self.saved_subjects
                                    .push((pat.capture, subject_expr.clone()));
                            }
                            match first_pat.map(|pat| pat.pattern) {
                                None | Some(MatchPattern::Wildcard) => {
                                    let target = self.lower_transition_target(arm.target)?;
                                    default_arm = Some((target, arm_origin));
                                }
                                Some(MatchPattern::Destructure(destructure))
                                    if !destructure.head.is_valid()
                                        && destructure.subject_binding.is_valid() =>
                                {
                                    let saved_name_len = self.scope.name_slots.len();
                                    let saved_sym_len = self.scope.symbol_slots.len();
                                    let binding_stmt = self.bind_irrefutable_subject(
                                        destructure.subject_binding,
                                        &subject_expr,
                                    )?;
                                    let raw_target = self.lower_transition_target(arm.target)?;
                                    self.scope.name_slots.truncate(saved_name_len);
                                    self.scope.symbol_slots.truncate(saved_sym_len);
                                    let target = wrap_target_with_bindings(
                                        binding_stmt.into_iter().collect(),
                                        raw_target,
                                        arm_origin,
                                    );
                                    default_arm = Some((target, arm_origin));
                                }
                                Some(MatchPattern::Destructure(destructure)) => {
                                    let case_index =
                                        self.resolve_case_index(record_id, destructure.head)?;
                                    let saved_name_len = self.scope.name_slots.len();
                                    let saved_sym_len = self.scope.symbol_slots.len();
                                    let prev_dispatch_case = self.active_dispatch_case;
                                    self.active_dispatch_case = Some(case_index);
                                    let (field_bindings, field_cond) = self
                                        .lower_destructure_fields(
                                            record_id,
                                            case_index,
                                            &subject_expr,
                                            destructure,
                                            arm_origin,
                                            !has_valid_capture,
                                        )?;
                                    let guard_expr = self.combine_optional_guards(
                                        field_cond,
                                        destructure.guard,
                                        arm_origin,
                                    )?;
                                    let raw_target = self.lower_transition_target(arm.target)?;
                                    self.active_dispatch_case = prev_dispatch_case;
                                    self.scope.name_slots.truncate(saved_name_len);
                                    self.scope.symbol_slots.truncate(saved_sym_len);
                                    let target = wrap_target_with_bindings(
                                        field_bindings,
                                        raw_target,
                                        arm_origin,
                                    );
                                    arms.push((
                                        CaseSelector {
                                            case: case_index,
                                            condition: guard_expr.map(Box::new),
                                        },
                                        target,
                                        arm_origin,
                                    ));
                                }
                                Some(MatchPattern::Value(pattern_expr)) => {
                                    let case_index =
                                        self.resolve_case_index(record_id, pattern_expr)?;
                                    let target = self.lower_transition_target(arm.target)?;
                                    arms.push((CaseSelector::tag(case_index), target, arm_origin));
                                }
                            }
                            self.saved_subjects.truncate(saved_subjects_len);
                        }
                        if default_arm.is_none() {
                            self.check_generic_coverage(
                                subjects[0],
                                &subject_expr,
                                record_id,
                                arms.iter().map(|(selector, _, _)| selector.case),
                                SourceOrigin::of(dispatch.source_span),
                            )?;
                        }
                        out.push(Statement::Dispatch {
                            subject: subject_expr,
                            arms,
                            default: default_arm,
                            source: SourceOrigin::of(dispatch.source_span),
                        });
                        return Ok(());
                    }

                    // A folded type test selects one carrier. Do not emit the
                    // other widths as additional returns in this specialization.
                    let selected_arm = if !self.spec_type_args.is_empty()
                        && let ExpressionKind::Boolean(value) = subject_expr.kind
                    {
                        constant_boolean_arm(self.context.syntax, &dispatch.arms, value)
                    } else {
                        None
                    };

                    // Scalar dispatch: lower each arm as a guarded Statement::Arm, simplifying
                    // boolean literal patterns (`true` / `false`) and closing the final arm.
                    let arm_count = dispatch.arms.len();
                    let exhaustive_bool_pair = if let [first, second] = dispatch.arms.as_ref()
                        && matches!(first.guard, TransitionGuardNode::Always)
                        && matches!(second.guard, TransitionGuardNode::Always)
                        && let [first_pattern] = first.patterns.as_ref()
                        && let [second_pattern] = second.patterns.as_ref()
                    {
                        self.complementary_boolean_patterns(
                            first_pattern.pattern,
                            second_pattern.pattern,
                        )
                    } else {
                        false
                    };
                    for (arm_index, arm) in dispatch.arms.iter().enumerate() {
                        if selected_arm.is_some_and(|selected| selected != arm_index) {
                            continue;
                        }
                        let is_last = arm_index + 1 == arm_count;
                        let saved_subjects_len = self.saved_subjects.len();
                        if let Some(pat) = arm.patterns.first()
                            && pat.capture.is_valid()
                        {
                            self.saved_subjects
                                .push((pat.capture, subject_expr.clone()));
                        }
                        let target = self.lower_transition_target(arm.target)?;
                        let arm_origin = SourceOrigin::of(arm.source_span);
                        let guard = if selected_arm.is_some() || (is_last && exhaustive_bool_pair) {
                            ArmGuard::Always
                        } else {
                            match arm.patterns.first().map(|pat| pat.pattern) {
                                None | Some(MatchPattern::Wildcard) => match arm.guard {
                                    TransitionGuardNode::Always => ArmGuard::Always,
                                    TransitionGuardNode::When(condition) => {
                                        let cond_expr = self.lower_expression(condition)?;
                                        if is_last {
                                            ArmGuard::Final(cond_expr)
                                        } else {
                                            ArmGuard::When(cond_expr)
                                        }
                                    }
                                },
                                Some(MatchPattern::Value(pattern_expr)) => {
                                    let cond_expr = match self
                                        .context
                                        .syntax
                                        .expressions
                                        .expression(pattern_expr)
                                    {
                                        ExpressionNode::Boolean(true) => subject_expr.clone(),
                                        ExpressionNode::Boolean(false) => Expression {
                                            call_context: None,
                                            kind: ExpressionKind::Not(Box::new(
                                                subject_expr.clone(),
                                            )),
                                            result: Some(ValueType::plain(ScalarType::Boolean)),
                                            source: arm_origin,
                                        },
                                        _ => {
                                            let mut rhs = self.lower_expression(pattern_expr)?;
                                            if let Some(subject_ty) = subject_expr.result
                                                && rhs.result != Some(subject_ty)
                                            {
                                                self.coerce_literal_expression(
                                                    pattern_expr,
                                                    &mut rhs,
                                                    subject_ty,
                                                );
                                            }
                                            Expression {
                                                call_context: None,
                                                kind: ExpressionKind::Strict {
                                                    operation: Strict::Equal,
                                                    policy: None,
                                                    left: Box::new(subject_expr.clone()),
                                                    right: Box::new(rhs),
                                                },
                                                result: Some(ValueType::plain(ScalarType::Boolean)),
                                                source: arm_origin,
                                            }
                                        }
                                    };
                                    if is_last {
                                        ArmGuard::Final(cond_expr)
                                    } else {
                                        ArmGuard::When(cond_expr)
                                    }
                                }
                                Some(MatchPattern::Destructure(_)) => {
                                    self.saved_subjects.truncate(saved_subjects_len);
                                    return Err(refuse(
                                        self.machine_id,
                                        Construct::Machine,
                                        Unserved::Transition(
                                            "destructure pattern on scalar dispatch",
                                        ),
                                    ));
                                }
                            }
                        };
                        self.saved_subjects.truncate(saved_subjects_len);
                        out.push(Statement::Arm {
                            guard,
                            target,
                            source: arm_origin,
                        });
                    }
                    return Ok(());
                }
                // Multi-subject dispatch: evaluate all subjects once, then lower each arm's
                // per-subject patterns into a conjoined guard + payload bindings.
                let mut lowered_subjects = Vec::with_capacity(subjects.len());
                for subject_handle in subjects {
                    lowered_subjects.push(self.lower_suspension_root(subject_handle)?);
                }
                let arm_count = dispatch.arms.len();
                for (arm_index, arm) in dispatch.arms.iter().enumerate() {
                    let is_last = arm_index + 1 == arm_count;
                    let arm_origin = SourceOrigin::of(arm.source_span);
                    let saved_name_len = self.scope.name_slots.len();
                    let saved_sym_len = self.scope.symbol_slots.len();
                    let mut arm_bindings = Vec::new();
                    let mut arm_cond: Option<Expression> = None;

                    let arm_target_expr = if arm.target.is_valid() {
                        self.context
                            .syntax
                            .statements
                            .transition_target(arm.target)
                            .expression()
                            .unwrap_or_else(ExpressionHandle::invalid)
                    } else {
                        ExpressionHandle::invalid()
                    };
                    let arm_guard_expr = match arm.guard {
                        TransitionGuardNode::When(expr) => expr,
                        _ => ExpressionHandle::invalid(),
                    };
                    for (subject_index, pat) in arm.patterns.iter().enumerate() {
                        let Some(subject_expr) = lowered_subjects.get(subject_index) else {
                            break;
                        };
                        let (bindings, pat_cond) = self.lower_subject_pattern_check(
                            subject_expr,
                            pat.pattern,
                            arm_target_expr,
                            arm_guard_expr,
                            arm_origin,
                        )?;
                        arm_bindings.extend(bindings);
                        arm_cond = conjoin_optional_expr(arm_cond, pat_cond, arm_origin);
                    }
                    if let TransitionGuardNode::When(guard_handle) = arm.guard {
                        arm_cond =
                            self.combine_optional_guards(arm_cond, guard_handle, arm_origin)?;
                    }
                    let raw_target = self.lower_transition_target(arm.target)?;
                    self.scope.name_slots.truncate(saved_name_len);
                    self.scope.symbol_slots.truncate(saved_sym_len);
                    let target = wrap_target_with_bindings(arm_bindings, raw_target, arm_origin);
                    let guard = match arm_cond {
                        Some(cond_expr) if is_last => ArmGuard::Final(cond_expr),
                        Some(cond_expr) => ArmGuard::When(cond_expr),
                        None => ArmGuard::Always,
                    };
                    out.push(Statement::Arm {
                        guard,
                        target,
                        source: arm_origin,
                    });
                }
                Ok(())
            }
            StatementNode::RootBinding(root_binding) => {
                let slot_path = root_binding
                    .slot
                    .iter()
                    .map(|ident| ident.as_str(self.context.syntax))
                    .collect::<Vec<_>>()
                    .join("::");
                let implementation_path = root_binding
                    .implementation
                    .iter()
                    .map(|ident| ident.as_str(self.context.syntax))
                    .collect::<Vec<_>>()
                    .join("::");
                let call_origin = SourceOrigin::of(root_binding.source_span);
                super::build_ops::emit_root_binding(
                    self,
                    root_binding.receiver,
                    slot_path,
                    implementation_path,
                    root_binding.implementation_operand,
                    root_binding.source_span,
                    call_origin,
                    out,
                )
            }
            StatementNode::Assembly(assembly_handle) => {
                let graph = self
                    .context
                    .syntax
                    .statements
                    .assembly(assembly_handle)
                    .clone();
                let raw_blocks = self
                    .context
                    .syntax
                    .statements
                    .assembly_blocks(graph.blocks)
                    .to_vec();
                let block_labels: Vec<String> = raw_blocks
                    .iter()
                    .map(|block| block.label.as_str(self.context.syntax).to_owned())
                    .collect();
                let mut lowered_blocks = Vec::with_capacity(raw_blocks.len());
                for (block_index, block) in raw_blocks.iter().enumerate() {
                    let instr_handles: Vec<StatementHandle> = self
                        .context
                        .syntax
                        .statements
                        .assembly_instructions(block.instructions)
                        .to_vec();
                    let mut block_stmts = Vec::with_capacity(instr_handles.len());
                    for instr_handle in instr_handles {
                        self.lower_statement(instr_handle, false, &mut block_stmts)?;
                    }
                    let exit = match &block.exit {
                        syntax_trees::statement::AssemblyExit::Fallthrough
                        | syntax_trees::statement::AssemblyExit::Adjacent
                        | syntax_trees::statement::AssemblyExit::EnclosingTransition => {
                            AssemblyGraphExit::Fallthrough
                        }
                        syntax_trees::statement::AssemblyExit::Return => AssemblyGraphExit::Return,
                        syntax_trees::statement::AssemblyExit::PrivilegeExit => {
                            AssemblyGraphExit::PrivilegeExit
                        }
                        syntax_trees::statement::AssemblyExit::Jump(target_ident) => {
                            let target_name = target_ident.as_str(self.context.syntax);
                            let target_index = block_labels
                                .iter()
                                .position(|label| label == target_name)
                                .unwrap_or(block_index);
                            AssemblyGraphExit::Jump(target_index)
                        }
                        syntax_trees::statement::AssemblyExit::ZeroFlag(target_ident, when_set) => {
                            let target_name = target_ident.as_str(self.context.syntax);
                            let target_index = block_labels
                                .iter()
                                .position(|label| label == target_name)
                                .unwrap_or(block_index);
                            let zf_slot = self.scope.push_local(
                                ValueType::plain(ScalarType::Boolean),
                                None,
                                format!("__zf_{block_index}"),
                            );
                            AssemblyGraphExit::ZeroFlag {
                                zf_slot,
                                target: target_index,
                                when_set: *when_set,
                            }
                        }
                    };
                    lowered_blocks.push(AssemblyGraphBlock {
                        label: block_labels[block_index].clone(),
                        requires: Vec::new(),
                        ranking: None,
                        statements: block_stmts,
                        ensures: Vec::new(),
                        exit,
                        source: SourceOrigin::of(block.label.source_span()),
                    });
                }
                out.push(Statement::AssemblyGraph {
                    hardware_entry: None,
                    scratch_slots: Vec::new(),
                    hardware_registers: Vec::new(),
                    scalar_clause_slots: Vec::new(),
                    structural_clause_slots: Vec::new(),
                    result_type: if is_tail { self.result_type } else { None },
                    blocks: lowered_blocks,
                    source: SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                });
                Ok(())
            }
            StatementNode::AuthoredAssembly(authored_handle) => {
                super::authored_assembly::lower_authored_assembly(
                    self,
                    authored_handle,
                    is_tail,
                    out,
                )
            }
            StatementNode::AssemblyFact(_) => Ok(()),
        }
    }

    fn lower_transition_target(
        &mut self,
        target_handle: syntax_trees::statement::TransitionTargetHandle,
    ) -> Checked<Target> {
        if !target_handle.is_valid() {
            return Ok(Target::Unit);
        }
        let target_node = self
            .context
            .syntax
            .statements
            .transition_target(target_handle)
            .clone();
        match target_node {
            TransitionTargetNode::Terminal => Ok(Target::Unit),
            TransitionTargetNode::Value(expr_handle) => {
                if !expr_handle.is_valid() {
                    return Ok(Target::Unit);
                }
                let mut expr = self.lower_expression_into(
                    expr_handle,
                    self.return_type,
                    self.result_type,
                    true,
                )?;
                if let Some(expected_ret) = self
                    .signatures
                    .get(self.machine_id)
                    .and_then(|sig| sig.result)
                    && expr.result != Some(expected_ret)
                {
                    self.coerce_literal_expression(expr_handle, &mut expr, expected_ret);
                }
                if expr.result.is_none()
                    && matches!(
                        &expr.kind,
                        ExpressionKind::Block {
                            statements,
                            value: None,
                        } if statements.is_empty()
                    )
                {
                    Ok(Target::Unit)
                } else {
                    Ok(Target::Value(self.wrap_returned_reference(expr)))
                }
            }
            TransitionTargetNode::Named(expr_handle) => {
                if !expr_handle.is_valid() {
                    return Ok(Target::Unit);
                }
                // If the target is a bare state name (zero-arg transition to another state
                // in this machine), emit a call to that state's MachineId so Stage 05's
                // component analysis folds state cycles into canonical loops.
                if let ExpressionNode::Name { members, .. } =
                    *self.context.syntax.expressions.expression(expr_handle)
                {
                    let state_name = self
                        .context
                        .syntax
                        .expressions
                        .identifier_path_members(members)
                        .last()
                        .map(|ident| ident.as_str(self.context.syntax).to_owned());
                    if let Some(name) = state_name
                        && let Some(symbol) = self
                            .context
                            .resolved
                            .expression_symbol(self.context.dense_index, expr_handle)
                        && let Some(state_machine_id) =
                            self.context
                                .state_machine_for(self.source, self.active_spec, symbol)
                    {
                        let result_type = self.expression_value_type(expr_handle)?;
                        let source = self.origin_for_expression(expr_handle);
                        let span = self.context.syntax.expressions.source_span(expr_handle);
                        self.collected_calls.push(SideTableCallSite {
                            machine: self.machine_id,
                            path: name,
                            span,
                        });
                        let call_expr = Expression {
                            call_context: None,
                            kind: ExpressionKind::Call {
                                callee: CallTarget::Machine(state_machine_id),
                                required_contract: None,
                                static_reach_binding: None,
                                static_reach_arguments: Vec::new(),
                                forwarded_binders: Vec::new(),
                                proof_arguments: Vec::new(),
                                arguments: Vec::new(),
                                designated: None,
                            },
                            result: result_type,
                            source,
                        };
                        return Ok(Target::Value(call_expr));
                    }
                }
                let expr = self.lower_suspension_root(expr_handle)?;
                if expr.result.is_none()
                    && matches!(
                        &expr.kind,
                        ExpressionKind::Block {
                            statements,
                            value: None,
                        } if statements.is_empty()
                    )
                {
                    Ok(Target::Unit)
                } else {
                    Ok(Target::Value(self.wrap_returned_reference(expr)))
                }
            }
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
    fn shared_borrow_place(&mut self, target: ExpressionHandle, place: Expression) -> Expression {
        if matches!(
            place.kind,
            ExpressionKind::Slot(_)
                | ExpressionKind::Field { .. }
                | ExpressionKind::Index { .. }
                | ExpressionKind::ByteElement { .. }
                | ExpressionKind::Payload { .. }
                | ExpressionKind::SavedSubject(_)
                | ExpressionKind::Referent(_)
                | ExpressionKind::OwnedTemporary { .. }
                | ExpressionKind::Requalify(_)
                | ExpressionKind::Establish { .. }
                | ExpressionKind::RequireValueIndices { .. }
        ) {
            return place;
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
                value: Box::new(place),
                scalar_home,
            },
        }
    }

    fn lower_collection_index(&mut self, handle: ExpressionHandle) -> Checked<Expression> {
        let index = self.lower_expression(handle)?;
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
                kind: ExpressionKind::Cast(Box::new(index)),
                result: Some(index_type),
            });
        }
        Ok(index)
    }

    fn lower_expression_into(
        &mut self,
        handle: ExpressionHandle,
        destination: syntax_trees::types::TypeReferenceHandle,
        expected: Option<ValueType>,
        suspension_position: bool,
    ) -> Checked<Expression> {
        let source = self.origin_for_expression(handle);
        let node = self.context.syntax.expressions.expression(handle).clone();
        let result_type = if matches!(&node,ExpressionNode::Name{members,application} if members.len()>=2 || application.as_ref().is_some_and(|arguments|arguments.member.is_valid())) && expected.is_some_and(|ty|matches!(ty,ValueType::Scalar(ScalarType::Callable(_),_)) || matches!(ty,ValueType::Record(record,..) if self.context.finite_contracts.iter().any(|(known,_)|*known==record))){expected} else if let ExpressionNode::StructLiteral(literal) = &node
            && let Some(ValueType::Record(record_id, ..)) = expected
            && self
                .context
                .records
                .get(record_id)
                .is_some_and(|record| record.erased.iter().any(|field| field.value_parameter.is_some()))
        {
            let owner = self
                .context
                .type_reference_type(destination)
                .and_then(|ty| self.context.typed.type_pool.row(ty))
                .and_then(|row| self.context.item_for_symbol(row.data_first))
                .and_then(|handle| self.context.syntax.items.item(handle).as_data());
            if owner.is_none_or(|data| {
                data.name.as_str(self.context.syntax)
                    != literal.constructor_name.as_str(self.context.syntax)
            }) || (literal.application_type.is_valid()
                && matches!(
                    self.context
                        .syntax
                        .type_references
                        .type_reference(literal.application_type),
                    syntax_trees::types::TypeReferenceNode::Generic { .. }
                ))
            {
                return Err(refuse(
                    self.machine_id,
                    Construct::Machine,
                    Unserved::Expression("indexed constructor does not match its destination"),
                ));
            }
            expected
        } else if matches!(&node, ExpressionNode::Member(member) if self.package_receiver(member.receiver))
        {
            // The stored schema owns the binder. Only the receiver can open it.
            None
        } else if matches!(node, ExpressionNode::Call(_)) {
            self.expression_value_type(handle).ok().flatten()
        } else {
            self.expression_value_type(handle)?
        };

        // Stage 04 folded constants only short-circuit semantically required
        // constant sites (`const` item / generic parameter references and
        // compile-time data layout queries). Arbitrary runtime expressions
        // (`2u64 + 3u64`, constant blocks, constant array indexing, etc.) lower
        // to their real Psi operations so Stage 06 checks the unoptimized
        // program and optional folding belongs to `SparseConditionalConstantPropagation`.
        let suppress_const_fold = self.skip_top_level_const_fold;
        if suppress_const_fold {
            self.skip_top_level_const_fold = false;
        }
        if !suppress_const_fold
            && self.is_required_stage_05_const_site(handle, &node)
            && let Some(const_value) = self
                .context
                .effective_expression_const(self.active_spec, handle)
            && let Some(folded) = self.lower_prepared_const(const_value, result_type, source)?
        {
            return Ok(folded);
        }
        match node {
            ExpressionNode::Boolean(value) => Ok(Expression {
                call_context: None,
                kind: ExpressionKind::Boolean(value),
                result: Some(result_type.unwrap_or_else(|| ValueType::plain(ScalarType::Boolean))),
                source,
            }),
            ExpressionNode::Integer(literal) => {
                let target_type = result_type
                    .or_else(|| literal.landing().is_none().then_some(expected).flatten());
                if literal.landing().is_none()
                    && let Some(ValueType::Scalar(ScalarType::IeeeFloat(format), _)) = target_type
                    && let Some(ieee) = float_value_from_integer_literal(&literal, format)
                {
                    return Ok(Expression {
                        call_context: None,
                        kind: ExpressionKind::Float(ieee),
                        result: Some(ValueType::plain(ScalarType::IeeeFloat(format))),
                        source,
                    });
                }
                let effective_type = match target_type {
                    Some(ty)
                        if !(literal.is_negative()
                            && ty
                                .scalar()
                                .and_then(|scalar| scalar.as_integer())
                                .is_some_and(|int_type| {
                                    int_type.sign() == IntegerSign::Unsigned
                                })) =>
                    {
                        ty
                    }
                    _ => {
                        let sign = if literal.is_negative() {
                            IntegerSign::Signed
                        } else {
                            IntegerSign::Unsigned
                        };
                        let default_int = IntegerType::new(sign, 64).expect("i64/u64");
                        ValueType::plain(ScalarType::Integer(default_int))
                    }
                };
                let integer_value = integer_value_from_literal(&literal, effective_type)
                    .ok_or_else(|| {
                        refuse(
                            self.machine_id,
                            Construct::Machine,
                            Unserved::Expression("integer literal exceeds i128/u128 carrier"),
                        )
                    })?;
                if let ValueType::Scalar(scalar, qual) = effective_type
                    && !qual.is_none()
                {
                    return Ok(Expression {
                        call_context: None,
                        kind: ExpressionKind::Requalify(Box::new(Expression {
                            call_context: None,
                            kind: ExpressionKind::Integer(integer_value),
                            result: Some(ValueType::plain(scalar)),
                            source,
                        })),
                        result: Some(effective_type),
                        source,
                    });
                }
                Ok(Expression {
                    call_context: None,
                    kind: ExpressionKind::Integer(integer_value),
                    result: Some(effective_type),
                    source,
                })
            }
            ExpressionNode::Float(spelling) => {
                let literal = spelling.literal(self.context.syntax).ok_or_else(|| {
                    refuse(
                        self.machine_id,
                        Construct::Machine,
                        Unserved::Expression("invalid float literal spelling"),
                    )
                })?;
                let (format, ieee) = super::context::float_constant(
                    &literal,
                    result_type.and_then(ValueType::scalar),
                );
                Ok(Expression {
                    call_context: None,
                    kind: ExpressionKind::Float(ieee),
                    result: Some(ValueType::plain(ScalarType::IeeeFloat(format))),
                    source,
                })
            }
            ExpressionNode::UndeterminedNaN(float_format) => {
                let (format, ieee) = match float_format {
                    numeric_literals::FloatFormat::F32 => (
                        IeeeFloatFormat::Binary32,
                        IeeeFloatValue::Binary32(f32::NAN.to_bits()),
                    ),
                    numeric_literals::FloatFormat::F64 => (
                        IeeeFloatFormat::Binary64,
                        IeeeFloatValue::Binary64(f64::NAN.to_bits()),
                    ),
                };
                Ok(Expression {
                    call_context: None,
                    kind: ExpressionKind::Float(ieee),
                    result: Some(ValueType::plain(ScalarType::IeeeFloat(format))),
                    source,
                })
            }
            ExpressionNode::String(bytes) => {
                if let Some(ValueType::Record(record_id, _, _)) = result_type
                    && self
                        .context
                        .records
                        .get(record_id)
                        .is_some_and(|rec| matches!(rec.shape, StorageShape::FixedArray { .. }))
                {
                    let u8_int = IntegerType::new(IntegerSign::Unsigned, 8).expect("u8");
                    let u8_val_ty = ValueType::plain(ScalarType::Integer(u8_int));
                    let elements = bytes
                        .iter()
                        .map(|&byte| {
                            let int_val = IntegerValue::Unsigned(u128::from(byte));
                            Expression {
                                call_context: None,
                                kind: ExpressionKind::Integer(int_val),
                                result: Some(u8_val_ty),
                                source,
                            }
                        })
                        .collect();
                    return Ok(Expression {
                        call_context: None,
                        kind: ExpressionKind::Array { elements },
                        result: result_type,
                        source,
                    });
                }
                let effective_result = match result_type {
                    Some(ty) => Some(ty),
                    None => self.context.lower_type(
                        self.machine_id,
                        TypeId::STR,
                        self.spec_type_args,
                    )?,
                };
                Ok(Expression {
                    call_context: None,
                    kind: ExpressionKind::ByteLiteral(bytes.to_vec()),
                    result: effective_result,
                    source,
                })
            }
            ExpressionNode::ZeroValue(type_ref) => {
                let effective_result = match result_type {
                    Some(ty) => Some(ty),
                    None => {
                        if let Some(ty) = self.context.type_reference_type(type_ref) {
                            let concrete = substitute_generic_param_type(
                                self.context,
                                ty,
                                self.spec_type_args,
                            );
                            self.context.lower_type(
                                self.machine_id,
                                concrete,
                                self.spec_type_args,
                            )?
                        } else {
                            None
                        }
                    }
                };
                Ok(Expression {
                    call_context: None,
                    kind: ExpressionKind::Zero,
                    result: effective_result,
                    source,
                })
            }
            ExpressionNode::ArrayLiteral(elements_span) => {
                let element_handles: Vec<ExpressionHandle> = self
                    .context
                    .syntax
                    .expressions
                    .expression_handles(elements_span)
                    .to_vec();
                let expected_scalar_type = match result_type {
                    Some(ValueType::Record(record_id, _, _)) => self
                        .context
                        .records
                        .get(record_id)
                        .and_then(|record| match record.shape {
                            StorageShape::FixedArray { element, .. } => {
                                self.context.records.get(element)
                            }
                            _ => None,
                        })
                        .and_then(|elem_rec| match elem_rec.shape {
                            StorageShape::PrimitiveScalar {
                                scalar_type,
                                qualification,
                            } => Some(ValueType::Scalar(scalar_type, qualification)),
                            _ => None,
                        }),
                    _ => None,
                };
                let expected_element_record = match result_type {
                    Some(ValueType::Record(record_id, _, _)) => self
                        .context
                        .records
                        .get(record_id)
                        .and_then(|record| match record.shape {
                            StorageShape::FixedArray { element, .. } => {
                                let is_scalar = matches!(
                                    self.context.records.get(element).map(|rec| &rec.shape),
                                    Some(StorageShape::PrimitiveScalar { .. })
                                );
                                (!is_scalar).then_some(ValueType::record(element))
                            }
                            _ => None,
                        }),
                    _ => None,
                };
                let mut elements = Vec::with_capacity(element_handles.len());
                for element_handle in element_handles {
                    let mut elem = self.lower_expression(element_handle)?;
                    if matches!(
                        elem.kind,
                        ExpressionKind::Borrow { ref place, .. }
                            if matches!(
                                place.kind,
                                ExpressionKind::CollectionView { .. }
                                    | ExpressionKind::CollectionSubslice { .. }
                            )
                    ) && let ExpressionKind::Borrow { place, .. } = elem.kind
                    {
                        elem = *place;
                    }
                    if let Some(target_ty) = expected_element_record {
                        let elem_source = elem.source;
                        self.coerce_reference_field_value(&mut elem, target_ty, elem_source);
                    }
                    if let Some(target_ty) = expected_scalar_type
                        && elem.result != Some(target_ty)
                    {
                        let preserve_elem_qual = matches!(
                            (elem.result, target_ty),
                            (
                                Some(ValueType::Scalar(_, elem_qual)),
                                ValueType::Scalar(_, target_qual),
                            ) if !elem_qual.is_none() && target_qual.is_none()
                        );
                        if !preserve_elem_qual {
                            self.coerce_literal_expression(element_handle, &mut elem, target_ty);
                        }
                    }
                    elements.push(elem);
                }
                let effective_array_result = if let Some(ValueType::Scalar(scalar_type, qual)) =
                    elements.first().and_then(|elem| elem.result)
                    && !qual.is_none()
                    && elements
                        .iter()
                        .all(|elem| elem.result == Some(ValueType::Scalar(scalar_type, qual)))
                {
                    let elem_rec = self.context.intern_scalar_element_record(scalar_type, qual);
                    let arr_rec = self.context.intern_fixed_array_record(
                        elem_rec,
                        crate::body::Qualification::NONE,
                        elements.len() as u64,
                        terminal_psi::StructuralMultiplicity::Unrestricted,
                    );
                    Some(ValueType::record(arr_rec))
                } else {
                    result_type
                };
                Ok(Expression {
                    call_context: None,
                    kind: ExpressionKind::Array { elements },
                    result: effective_array_result,
                    source,
                })
            }
            ExpressionNode::Indexed(indexed) => {
                let raw_base = self.lower_expression(indexed.collection)?;
                let base = match raw_base.kind {
                    ExpressionKind::Borrow { place, .. } => *place,
                    _ => raw_base,
                };
                let Some(ValueType::Record(base_record_id, _, _)) = base.result else {
                    return Err(refuse(
                        self.machine_id,
                        Construct::Machine,
                        Unserved::Expression("indexing on non-collection base"),
                    ));
                };
                let (base, base_record_id) = self.project_record(base, base_record_id);
                let base_shape = self
                    .context
                    .records
                    .get(base_record_id)
                    .map(|record| record.shape.clone())
                    .ok_or_else(|| {
                        refuse(
                            self.machine_id,
                            Construct::Machine,
                            Unserved::Expression("missing record shape for indexed collection"),
                        )
                    })?;

                // Range indexing: `collection[start..end]` -> CollectionView (for FixedArray)
                // followed by CollectionSubslice when bounds are present.
                if let ExpressionNode::Range(range) =
                    *self.context.syntax.expressions.expression(indexed.index)
                {
                    let start = if range.start.is_valid() {
                        Some(Box::new(self.lower_collection_index(range.start)?))
                    } else {
                        None
                    };
                    let end = if range.end.is_valid() {
                        Some(Box::new(self.lower_collection_index(range.end)?))
                    } else {
                        None
                    };
                    let slice_result = match base_shape {
                        StorageShape::ByteSequence(
                            terminal_psi::ByteSequenceCarrier::BorrowedView { access: Some(_) },
                        )
                        | StorageShape::ElementView {
                            access: Some(_), ..
                        } => Some(ValueType::record(base_record_id)),
                        _ => result_type.or(Some(ValueType::record(base_record_id))),
                    };
                    let view_element_and_qual = match base_shape {
                        StorageShape::FixedArray {
                            element,
                            qualification,
                            ..
                        } => Some((element, qualification)),
                        StorageShape::ElementView {
                            element,
                            qualification,
                            ..
                        } if is_place_expression(&base) => Some((element, qualification)),
                        StorageShape::ByteSequence(_) if is_place_expression(&base) => {
                            Some((self.byte_element_record(), crate::body::Qualification::NONE))
                        }
                        _ => None,
                    };
                    let view_base = if let Some((element, qualification)) = view_element_and_qual {
                        let view_record = self.context.intern_collection_view_record(
                            element,
                            qualification,
                            terminal_psi::StructuralAccess::SharedBorrow,
                        );
                        let view_ty = Some(ValueType::record(view_record));
                        let view_expr = Expression {
                            call_context: None,
                            kind: ExpressionKind::CollectionView {
                                base: Box::new(self.shared_borrow_place(indexed.collection, base)),
                                access: language_core::ReferenceAccess::Shared,
                                element,
                                contract: None,
                            },
                            result: view_ty,
                            source,
                        };
                        if start.is_none() && end.is_none() {
                            return Ok(view_expr);
                        }
                        view_expr
                    } else {
                        base
                    };
                    let subslice_result = view_base.result.or(slice_result);
                    let contract = Box::new(default_range_contract());
                    return Ok(Expression {
                        call_context: None,
                        kind: ExpressionKind::CollectionSubslice {
                            base: Box::new(view_base),
                            start,
                            end,
                            contract,
                        },
                        result: subslice_result,
                        source,
                    });
                }

                let index = self.lower_collection_index(indexed.index)?;
                match base_shape {
                    StorageShape::ByteSequence(_) => {
                        let u8_scalar = ScalarType::Integer(
                            IntegerType::new(IntegerSign::Unsigned, 8).expect("u8"),
                        );
                        let element = self.context.intern_scalar_element_record(
                            u8_scalar,
                            crate::body::Qualification::NONE,
                        );
                        let contract = Box::new(default_index_contract(CollectionPrimitive::Read));
                        Ok(Expression {
                            call_context: None,
                            kind: ExpressionKind::ByteElement {
                                base: Box::new(base),
                                index: Box::new(index),
                                element,
                                contract,
                            },
                            result: result_type.or(Some(ValueType::plain(u8_scalar))),
                            source,
                        })
                    }
                    StorageShape::FixedArray {
                        element,
                        qualification,
                        length,
                    } => {
                        let base_elem =
                            element_value_type_for_record(self.context, element, qualification);
                        let elem_result = match (base_elem, result_type) {
                            (Some(base_ty), Some(rt @ ValueType::Scalar(_, qual)))
                                if qual != crate::body::Qualification::NONE
                                    && base_ty.erased() == rt.erased() =>
                            {
                                Some(rt)
                            }
                            (Some(base_ty), _) => Some(base_ty),
                            (None, rt) => rt,
                        };
                        let mut contract = default_index_contract(CollectionPrimitive::ReadArray);
                        if let terminal_psi::ArrayExtent::Literal(array_len) = length {
                            let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64");
                            contract.extent = ScalarTerm::integer_literal(
                                u64_ty,
                                bignum::BigInt::from(array_len),
                            )
                            .ok();
                        }
                        let contract = Box::new(contract);
                        Ok(Expression {
                            call_context: None,
                            kind: ExpressionKind::Index {
                                base: Box::new(base),
                                index: Box::new(index),
                                contract,
                            },
                            result: elem_result,
                            source,
                        })
                    }
                    StorageShape::ElementView {
                        element,
                        qualification,
                        ..
                    } => {
                        let base_elem =
                            element_value_type_for_record(self.context, element, qualification);
                        let elem_result = match (base_elem, result_type) {
                            (Some(base_ty), Some(rt @ ValueType::Scalar(_, qual)))
                                if qual != crate::body::Qualification::NONE
                                    && base_ty.erased() == rt.erased() =>
                            {
                                Some(rt)
                            }
                            (Some(base_ty), _) => Some(base_ty),
                            (None, rt) => rt,
                        };
                        let contract = Box::new(default_index_contract(CollectionPrimitive::Read));
                        Ok(Expression {
                            call_context: None,
                            kind: ExpressionKind::Index {
                                base: Box::new(base),
                                index: Box::new(index),
                                contract,
                            },
                            result: elem_result,
                            source,
                        })
                    }
                    _ => Err(refuse(
                        self.machine_id,
                        Construct::Machine,
                        Unserved::Expression("indexing on unsupported storage shape"),
                    )),
                }
            }
            ExpressionNode::SavedSubject(saved) => self
                .saved_subjects
                .iter()
                .rev()
                .find_map(|(capture, expr)| (*capture == saved.capture).then(|| expr.clone()))
                .ok_or_else(|| {
                    refuse(
                        self.machine_id,
                        Construct::Machine,
                        Unserved::Expression("unresolved SavedSubject capture"),
                    )
                }),
            ExpressionNode::Match(match_expr) => {
                self.lower_match_expression(match_expr, result_type, source)
            }
            ExpressionNode::Name { members, .. } => {
                if !self.evidence.held.is_empty()
                    && let [ident] = self
                        .context
                        .syntax
                        .expressions
                        .identifier_path_members(members)
                    && let Some(slot) = self.scope.lookup_name(ident.as_str(self.context.syntax))
                    && self.evidence.held.iter().any(|(held, _)| *held == slot)
                {
                    return Err(refuse(
                        self.machine_id,
                        Construct::Machine,
                        Unserved::Expression("runtime use of erased indexed evidence"),
                    ));
                }
                let symbol = self
                    .context
                    .effective_expression_symbol(self.active_spec, handle);
                if let Some(symbol_id) = symbol {
                    // 1. Local or formal slot bound by Stage 02 SymbolId.
                    if let Some(slot) = self.scope.lookup_symbol(symbol_id.raw()) {
                        if self.scope.markers.iter().any(|(bound, _)| *bound == slot) {
                            return Err(self.index_error());
                        }
                        if !self.erased_context && self.scope.is_erased(slot) {
                            return Err(crate::reject(
                                self.machine_id,
                                source,
                                "runtime use of an erased binding",
                            ));
                        }
                        let slot_type = self.scope.slots.get(slot).copied().or(result_type);
                        return Ok(Expression {
                            call_context: None,
                            kind: ExpressionKind::Slot(slot),
                            result: slot_type,
                            source,
                        });
                    }
                    // 2. Stage 04 folded declaration constant.
                    if let Some(const_value) =
                        self.context.prepared.symbol_const_value(symbol_id.raw())
                        && let Some(folded) =
                            self.lower_prepared_const(const_value, result_type, source)?
                    {
                        return Ok(folded);
                    }
                    // 2b. Unfolded `Item::Const` declaration fallback.
                    if let Some(item_handle) = self.context.item_for_symbol(symbol_id.raw())
                        && let syntax_trees::item::Item::Const(const_def) =
                            self.context.syntax.items.item(item_handle)
                    {
                        return self.lower_expression(const_def.value());
                    }
                }
                // 3. Fallback by written identifier name for formals/locals or nullary sum cases.
                let path = self
                    .context
                    .syntax
                    .expressions
                    .identifier_path_members(members);
                if path.len() == 2 {
                    let type_name = path[0].as_str(self.context.syntax);
                    let bound_name = path[1].as_str(self.context.syntax);
                    if let Some(bound_expr) =
                        builtin_integer_bound_expression(type_name, bound_name, result_type, source)
                    {
                        return Ok(bound_expr);
                    }
                }
                if path.len() == 1 {
                    let ident_name = path[0].as_str(self.context.syntax);
                    if ident_name == "self"
                        && let Some(ref substituted) = self.self_substitution
                    {
                        return Ok(substituted.clone());
                    }
                    if let Some(slot) = self.scope.lookup_name(ident_name) {
                        if self.scope.markers.iter().any(|(bound, _)| *bound == slot) {
                            return Err(self.index_error());
                        }
                        if !self.erased_context && self.scope.is_erased(slot) {
                            return Err(crate::reject(
                                self.machine_id,
                                source,
                                "runtime use of an erased binding",
                            ));
                        }
                        let slot_type = self.scope.slots.get(slot).copied().or(result_type);
                        return Ok(Expression {
                            call_context: None,
                            kind: ExpressionKind::Slot(slot),
                            result: slot_type,
                            source,
                        });
                    }
                    // 3b. Specialized `const` generic parameter (`machine f<const N: u64>`).
                    if let Some(const_expr) =
                        self.lookup_const_generic_param(ident_name, result_type, source)?
                    {
                        return Ok(const_expr);
                    }
                    // 3c. Named `Item::Const` fallback when Stage 02/04 didn't attach symbol_const_value.
                    if let Some(const_handle) = self.context.const_item_by_name(ident_name)
                        && let syntax_trees::item::Item::Const(const_def) =
                            self.context.syntax.items.item(const_handle)
                    {
                        return self.lower_expression(const_def.value());
                    }
                }
                if let Some(ValueType::Record(record_id, _, _)) = result_type
                    && let Some(record) = self.context.records.get(record_id)
                    && let StorageShape::Record(fields) = &record.shape
                    && fields.is_empty()
                {
                    return Ok(Expression {
                        call_context: None,
                        kind: ExpressionKind::Record {
                            mutable_omission: None,
                            fields: Vec::new(),
                            erased: Vec::new(),
                            package_witnesses: Vec::new(),
                        },
                        result: result_type,
                        source,
                    });
                }
                if let Some(ValueType::Record(record_id, _, _)) = result_type
                    && let Some(last_ident) = path.last()
                    && let Some(metadata) = self.context.record_metadata_for(record_id)
                    && let Some(case_index) = metadata
                        .case_names
                        .iter()
                        .position(|name| name == last_ident.as_str(self.context.syntax))
                {
                    return Ok(Expression {
                        call_context: None,
                        kind: ExpressionKind::Case {
                            mutable_omission: None,
                            case: case_index,
                            fields: Vec::new(),
                            erased: Vec::new(),
                        },
                        result: result_type,
                        source,
                    });
                }
                if let Some(ValueType::Record(record, _, _)) = expected.or(result_type)
                    && let Some((_, rows)) = self
                        .context
                        .finite_contracts
                        .iter()
                        .find(|(family, _)| *family == record)
                    && let Some(member) = symbol
                    && let Some(selected) = self.context.machine_source_for_symbol(member.raw())
                {
                    let mut fields = Vec::with_capacity(rows.len());
                    for (index, (value, contract)) in rows.clone().into_iter().enumerate() {
                        let mut targets=self.context.machine_plans.iter().filter_map(|plan|{
                            if plan.source!=selected || plan.state_index!=0{return None}
                            let [raw]=self.context.prepared.specialization_type_args(plan.spec_id?) else{return None};
                            let argument=prepared_source::side_table::decode_spec_const_value(*raw)?;
                            matches!(self.context.prepared.const_value(argument),Some(PreparedConstValue::Uint(actual)) if actual==value).then_some(plan.machine_id)
                        });
                        let Some(target) = targets.next().filter(|_| targets.next().is_none())
                        else {
                            return Err(refuse(
                                self.machine_id,
                                Construct::Machine,
                                Unserved::Call("missing or ambiguous constant family row"),
                            ));
                        };
                        let descriptor = self.context.intern_machine_descriptor(
                            target,
                            contract,
                            format!("family#{}::<{value}>", member.raw()),
                            None,
                        );
                        fields.push((
                            index,
                            Expression {
                                kind: ExpressionKind::MachineValue {
                                    contract,
                                    descriptor,
                                },
                                call_context: None,
                                source,
                                result: Some(ValueType::plain(ScalarType::Callable(contract))),
                            },
                        ));
                    }
                    return Ok(Expression {
                        kind: ExpressionKind::Record {
                            fields,
                            mutable_omission: None,
                            erased: Vec::new(),
                            package_witnesses: Vec::new(),
                        },
                        source,
                        call_context: None,
                        result: Some(ValueType::record(record)),
                    });
                }
                // 4. Machine value reference (`f` passed/stored as a callable value).
                let result_type = result_type.or(expected
                    .filter(|ty| matches!(ty, ValueType::Scalar(ScalarType::Callable(_), _))));
                if let Some(ValueType::Scalar(ScalarType::Callable(contract_id), _)) = result_type {
                    let target_machine =
                        symbol.and_then(|selected| self.context.selected_machine_id(selected));
                    if let Some(machine_id) = target_machine {
                        let app_name = path
                            .last()
                            .map(|ident| ident.as_str(self.context.syntax).to_owned())
                            .unwrap_or_else(|| format!("machine#{}", machine_id.get()));
                        let descriptor = self.context.intern_machine_descriptor(
                            machine_id,
                            contract_id,
                            app_name,
                            None,
                        );
                        return Ok(Expression {
                            call_context: None,
                            kind: ExpressionKind::MachineValue {
                                contract: contract_id,
                                descriptor,
                            },
                            result: result_type,
                            source,
                        });
                    }
                }
                let mut error = refuse(
                    self.machine_id,
                    Construct::Machine,
                    Unserved::Expression("unresolved identifier in side-table lowering"),
                );
                error.source_span = Some(self.context.syntax.expressions.source_span(handle));
                Err(error)
            }
            ExpressionNode::RequirementBinding(binding) => {
                let Some(ValueType::Scalar(ScalarType::Callable(contract_id), _)) = result_type
                else {
                    return Err(refuse(
                        self.machine_id,
                        Construct::Machine,
                        Unserved::Expression("requirement binding missing Callable contract type"),
                    ));
                };
                let requirement_name = binding.requirement.as_str(self.context.syntax).to_owned();
                let target_machine = self
                    .context
                    .effective_expression_symbol(self.active_spec, handle)
                    .and_then(|sym| self.context.machine_for_symbol(sym.raw()))
                    .or_else(|| {
                        binding
                            .machine
                            .is_valid()
                            .then(|| {
                                self.context
                                    .effective_expression_symbol(self.active_spec, binding.machine)
                                    .and_then(|sym| self.context.machine_for_symbol(sym.raw()))
                            })
                            .flatten()
                    })
                    .ok_or_else(|| {
                        refuse(
                            self.machine_id,
                            Construct::Machine,
                            Unserved::Expression("unresolved target machine in RequirementBinding"),
                        )
                    })?;
                let trait_name = binding.trait_name.as_str(self.context.syntax);
                let descriptor = self.context.intern_machine_descriptor(
                    target_machine,
                    contract_id,
                    format!("{trait_name}::{requirement_name}"),
                    Some(requirement_name),
                );
                Ok(Expression {
                    call_context: None,
                    kind: ExpressionKind::MachineValue {
                        contract: contract_id,
                        descriptor,
                    },
                    result: result_type,
                    source,
                })
            }
            ExpressionNode::Atomic(atomic) => {
                let place = self.lower_expression(atomic.value)?;
                let mut operands = Vec::new();
                if atomic.result.is_valid() {
                    operands.push(self.lower_expression(atomic.result)?);
                }
                let event = match atomic.ordering {
                    language_core::atomic::AtomicOrderingPlan::Load(ordering) => {
                        terminal_psi::AtomicAccessEvent::Load { ordering }
                    }
                    language_core::atomic::AtomicOrderingPlan::Store(ordering) => {
                        terminal_psi::AtomicAccessEvent::Store { value: 0, ordering }
                    }
                    language_core::atomic::AtomicOrderingPlan::ReadModifyWrite(ordering) => {
                        terminal_psi::AtomicAccessEvent::ReadModifyWrite {
                            operation: terminal_psi::AtomicReadModifyWrite::FetchAdd,
                            operand: 0,
                            ordering,
                        }
                    }
                    language_core::atomic::AtomicOrderingPlan::Swap(ordering) => {
                        terminal_psi::AtomicAccessEvent::Swap { value: 0, ordering }
                    }
                    language_core::atomic::AtomicOrderingPlan::CompareExchange {
                        success,
                        failure,
                    } => terminal_psi::AtomicAccessEvent::CompareExchange {
                        expected: 0,
                        replacement: operands.len().saturating_sub(1),
                        success,
                        failure,
                    },
                    language_core::atomic::AtomicOrderingPlan::CompareExchangeOnce {
                        success,
                        failure,
                    } => {
                        let observation = match atomic.result_custody {
                            language_core::atomic::AtomicExpressionResultCustody::Exchange(
                                language_core::atomic::AtomicCompareExchangeOutcomeIdentity::AtomicTryExchangeOnceOutcome,
                            ) => language_core::atomic::AtomicCompareExchangeObservationAxis::NonObserving,
                            _ => language_core::atomic::AtomicCompareExchangeObservationAxis::Observing,
                        };
                        terminal_psi::AtomicAccessEvent::CompareExchangeOnce {
                            custody: language_core::atomic::AtomicCompareExchangeOnceResultCustody::for_observation(
                                observation,
                            ),
                            expected: 0,
                            replacement: operands.len().saturating_sub(1),
                            success,
                            failure,
                        }
                    }
                };
                Ok(Expression {
                    call_context: None,
                    kind: ExpressionKind::Atomic(AtomicOperation::Access(AtomicAccess {
                        place: Box::new(place),
                        event,
                        operands,
                        result: atomic.result_custody,
                        installs: None,
                    })),
                    result: result_type,
                    source,
                })
            }
            ExpressionNode::Binary(binary) => {
                if matches!(
                    binary.operator,
                    BinaryOperator::Equal | BinaryOperator::NotEqual
                ) && let Some(folded) = self.try_lower_type_equality_binary(
                    binary.operator,
                    binary.left,
                    binary.right,
                    source,
                ) {
                    return Ok(folded);
                }
                let is_value_binary = !matches!(
                    binary.operator,
                    BinaryOperator::And
                        | BinaryOperator::Or
                        | BinaryOperator::Equal
                        | BinaryOperator::NotEqual
                        | BinaryOperator::Less
                        | BinaryOperator::LessOrEqual
                        | BinaryOperator::Greater
                        | BinaryOperator::GreaterOrEqual
                );
                let expected_scalar = if is_value_binary {
                    result_type.or(expected).and_then(|ty| match ty {
                        ValueType::Scalar(scalar, _) => Some(ValueType::plain(scalar)),
                        _ => None,
                    })
                } else {
                    None
                };
                let is_shift = matches!(
                    binary.operator,
                    BinaryOperator::ShiftLeft | BinaryOperator::ShiftRight
                );
                let mut left = self.lower_expression_into(
                    binary.left,
                    Default::default(),
                    expected_scalar,
                    false,
                )?;
                let mut right = self.lower_expression_into(
                    binary.right,
                    Default::default(),
                    if is_shift { None } else { expected_scalar },
                    false,
                )?;
                if let Some(target_ty) = expected_scalar {
                    let is_untyped_literal = |expr_handle: ExpressionHandle| match self
                        .context
                        .syntax
                        .expressions
                        .expression(expr_handle)
                    {
                        ExpressionNode::Integer(lit) => lit.landing().is_none(),
                        ExpressionNode::Float(spelling) => spelling
                            .literal(self.context.syntax)
                            .is_some_and(|lit| lit.landing().is_none()),
                        _ => false,
                    };
                    if is_untyped_literal(binary.left) && left.result != Some(target_ty) {
                        self.coerce_literal_expression(binary.left, &mut left, target_ty);
                    }
                    if !is_shift
                        && is_untyped_literal(binary.right)
                        && right.result != Some(target_ty)
                    {
                        self.coerce_literal_expression(binary.right, &mut right, target_ty);
                    }
                }
                // Short-circuit folding is only sound when the left operand is a
                // compile-time boolean constant (for example from `T == u64` type
                // equality). Folding `lhs || true` or `lhs && false` would discard
                // side effects, traps, or obligations in `lhs`, and folding
                // `lhs || false` / `lhs && true` is an unrequested optimization.
                if binary.operator == BinaryOperator::Or {
                    if matches!(left.kind, ExpressionKind::Boolean(true)) {
                        return Ok(Expression {
                            call_context: None,
                            kind: ExpressionKind::Boolean(true),
                            result: Some(ValueType::plain(ScalarType::Boolean)),
                            source,
                        });
                    }
                    if matches!(left.kind, ExpressionKind::Boolean(false)) {
                        return Ok(right);
                    }
                } else if binary.operator == BinaryOperator::And {
                    if matches!(left.kind, ExpressionKind::Boolean(false)) {
                        return Ok(Expression {
                            call_context: None,
                            kind: ExpressionKind::Boolean(false),
                            result: Some(ValueType::plain(ScalarType::Boolean)),
                            source,
                        });
                    }
                    if matches!(left.kind, ExpressionKind::Boolean(true)) {
                        return Ok(right);
                    }
                }
                // When expanding domain predicates (`self <= 10`), untyped integer literals
                // inherit the peer operand's integer carrier type instead of defaulting to `u64`.
                if !matches!(
                    binary.operator,
                    BinaryOperator::ShiftLeft | BinaryOperator::ShiftRight
                ) {
                    if let (
                        ExpressionNode::Integer(literal),
                        Some(peer_ty @ ValueType::Scalar(peer_scalar @ ScalarType::Integer(_), _)),
                    ) = (
                        self.context.syntax.expressions.expression(binary.right),
                        left.result,
                    ) && right.result != Some(ValueType::plain(peer_scalar))
                        && let Some(coerced) = integer_value_from_literal(literal, peer_ty)
                    {
                        right.kind = ExpressionKind::Integer(coerced);
                        right.result = Some(ValueType::plain(peer_scalar));
                    } else if let (
                        ExpressionNode::Integer(literal),
                        Some(peer_ty @ ValueType::Scalar(peer_scalar @ ScalarType::Integer(_), _)),
                    ) = (
                        self.context.syntax.expressions.expression(binary.left),
                        right.result,
                    ) && left.result != Some(ValueType::plain(peer_scalar))
                        && let Some(coerced) = integer_value_from_literal(literal, peer_ty)
                    {
                        left.kind = ExpressionKind::Integer(coerced);
                        left.result = Some(ValueType::plain(peer_scalar));
                    } else if let (
                        ExpressionNode::Integer(literal),
                        Some(ValueType::Scalar(ScalarType::IeeeFloat(peer_fmt), _)),
                    ) = (
                        self.context.syntax.expressions.expression(binary.right),
                        left.result,
                    ) && literal.landing().is_none()
                        && right.result != Some(ValueType::plain(ScalarType::IeeeFloat(peer_fmt)))
                        && let Some(ieee) = float_value_from_integer_literal(literal, peer_fmt)
                    {
                        right.kind = ExpressionKind::Float(ieee);
                        right.result = Some(ValueType::plain(ScalarType::IeeeFloat(peer_fmt)));
                    } else if let (
                        ExpressionNode::Integer(literal),
                        Some(ValueType::Scalar(ScalarType::IeeeFloat(peer_fmt), _)),
                    ) = (
                        self.context.syntax.expressions.expression(binary.left),
                        right.result,
                    ) && literal.landing().is_none()
                        && left.result != Some(ValueType::plain(ScalarType::IeeeFloat(peer_fmt)))
                        && let Some(ieee) = float_value_from_integer_literal(literal, peer_fmt)
                    {
                        left.kind = ExpressionKind::Float(ieee);
                        left.result = Some(ValueType::plain(ScalarType::IeeeFloat(peer_fmt)));
                    } else if let (
                        ExpressionNode::Float(spelling),
                        Some(peer_ty @ ValueType::Scalar(ScalarType::IeeeFloat(peer_fmt), _)),
                    ) = (
                        self.context.syntax.expressions.expression(binary.right),
                        left.result,
                    ) && right.result != Some(peer_ty)
                        && let Some(literal) = spelling.literal(self.context.syntax)
                        && literal.landing().is_none()
                    {
                        let (_, ieee) = super::context::float_constant(
                            &literal,
                            Some(ScalarType::IeeeFloat(peer_fmt)),
                        );
                        right.kind = ExpressionKind::Float(ieee);
                        right.result = Some(ValueType::plain(ScalarType::IeeeFloat(peer_fmt)));
                    } else if let (
                        ExpressionNode::Float(spelling),
                        Some(peer_ty @ ValueType::Scalar(ScalarType::IeeeFloat(peer_fmt), _)),
                    ) = (
                        self.context.syntax.expressions.expression(binary.left),
                        right.result,
                    ) && left.result != Some(peer_ty)
                        && let Some(literal) = spelling.literal(self.context.syntax)
                        && literal.landing().is_none()
                    {
                        let (_, ieee) = super::context::float_constant(
                            &literal,
                            Some(ScalarType::IeeeFloat(peer_fmt)),
                        );
                        left.kind = ExpressionKind::Float(ieee);
                        left.result = Some(ValueType::plain(ScalarType::IeeeFloat(peer_fmt)));
                    }
                }
                match binary.operator {
                    BinaryOperator::And => Ok(Expression {
                        call_context: None,
                        kind: ExpressionKind::ShortCircuit {
                            conjunction: true,
                            left: Box::new(left),
                            right: Box::new(right),
                        },
                        result: Some(ValueType::plain(ScalarType::Boolean)),
                        source,
                    }),
                    BinaryOperator::Or => Ok(Expression {
                        call_context: None,
                        kind: ExpressionKind::ShortCircuit {
                            conjunction: false,
                            left: Box::new(left),
                            right: Box::new(right),
                        },
                        result: Some(ValueType::plain(ScalarType::Boolean)),
                        source,
                    }),
                    other => {
                        // Custom operator machine overload (e.g. `machine == f64::Marked::same`).
                        let left_domain = self.expression_semantic_domain(binary.left, &left);
                        let right_domain = self.expression_semantic_domain(binary.right, &right);
                        let custom_operator_target = self
                            .context
                            .resolve_call_target(
                                self.source,
                                self.boundary_call_site_scope(),
                                handle,
                                ExpressionHandle::default(),
                                result_type,
                            )
                            .or_else(|| {
                                let left_ty = left.result?;
                                let right_ty = right.result?;
                                self.context
                                    .resolve_operator_machine(
                                        self.machine_id,
                                        other,
                                        left_ty,
                                        right_ty,
                                        left_domain,
                                        right_domain,
                                        self.signatures,
                                    )
                                    .map(ResolvedSideTableCall::Machine)
                            });
                        if let Some(resolved_target) = custom_operator_target {
                            let callee = match resolved_target {
                                ResolvedSideTableCall::Machine(machine_id) => {
                                    CallTarget::Machine(machine_id)
                                }
                                ResolvedSideTableCall::Boundary(boundary_id) => {
                                    CallTarget::Boundary {
                                        boundary: boundary_id,
                                        installed_interrupt: None,
                                    }
                                }
                            };
                            let call_result = if lower_binary_operator(other).is_comparison() {
                                Some(ValueType::plain(ScalarType::Boolean))
                            } else {
                                result_type.or(left.result)
                            };
                            return Ok(Expression {
                                call_context: None,
                                kind: ExpressionKind::Call {
                                    callee,
                                    required_contract: None,
                                    static_reach_binding: None,
                                    static_reach_arguments: Vec::new(),
                                    forwarded_binders: Vec::new(),
                                    proof_arguments: Vec::new(),
                                    arguments: vec![left, right],
                                    designated: None,
                                },
                                result: call_result,
                                source,
                            });
                        }
                        if let (
                            Some(ValueType::Scalar(ScalarType::IeeeFloat(left_fmt), _)),
                            Some(ValueType::Scalar(ScalarType::IeeeFloat(right_fmt), _)),
                        ) = (left.result, right.result)
                            && left_fmt == right_fmt
                        {
                            let float_op_name = match other {
                                BinaryOperator::Add => Some(("Float::add", false)),
                                BinaryOperator::Subtract => Some(("Float::subtract", false)),
                                BinaryOperator::Multiply => Some(("Float::multiply", false)),
                                BinaryOperator::Divide => Some(("Float::divide", false)),
                                BinaryOperator::Equal => Some(("Float::equal", true)),
                                BinaryOperator::NotEqual => Some(("Float::not_equal", true)),
                                BinaryOperator::Less => Some(("Float::less", true)),
                                BinaryOperator::LessOrEqual => Some(("Float::less_or_equal", true)),
                                BinaryOperator::Greater => Some(("Float::greater", true)),
                                BinaryOperator::GreaterOrEqual => {
                                    Some(("Float::greater_or_equal", true))
                                }
                                _ => None,
                            };
                            if let Some((op_name, is_comparison)) = float_op_name
                                && let Some(operation) =
                                    language_core::float_operations::canonical_exact_entry(op_name)
                            {
                                let float_ty = ValueType::plain(ScalarType::IeeeFloat(left_fmt));
                                let boundary_id = self.context.intern_float_binary_boundary(
                                    operation,
                                    left_fmt,
                                    is_comparison,
                                );
                                let call_result = if is_comparison {
                                    Some(ValueType::plain(ScalarType::Boolean))
                                } else {
                                    Some(float_ty)
                                };
                                return Ok(Expression {
                                    call_context: None,
                                    kind: ExpressionKind::Call {
                                        callee: CallTarget::Boundary {
                                            boundary: boundary_id,
                                            installed_interrupt: None,
                                        },
                                        required_contract: None,
                                        static_reach_binding: None,
                                        static_reach_arguments: Vec::new(),
                                        forwarded_binders: Vec::new(),
                                        proof_arguments: Vec::new(),
                                        arguments: vec![left, right],
                                        designated: None,
                                    },
                                    result: call_result,
                                    source,
                                });
                            }
                        }
                        let strict_op = lower_binary_operator(other);
                        if strict_op.is_comparison() {
                            // Comparisons inspect raw scalar values; keeping a pure numeric-policy
                            // qualification (`Wrapping` / `Saturating`, no predicate domains) on a
                            // nested arithmetic operand (`cursor + lag < 32`) forces `operations.rs`
                            // to insert a `Jump` block parameter via `establish_predicates`, hiding
                            // the arithmetic expression identity from Stage 06 comparison proofs.
                            for operand in [&mut left, &mut right] {
                                if matches!(operand.kind, ExpressionKind::Strict { .. })
                                    && let Some(ValueType::Scalar(scalar, qual)) = operand.result
                                    && qual.policy.is_some()
                                    && qual.domains.is_empty()
                                {
                                    operand.result = Some(ValueType::plain(scalar));
                                }
                            }
                        }
                        let is_bitwise = matches!(
                            strict_op,
                            Strict::BitwiseAnd | Strict::BitwiseOr | Strict::BitwiseXor
                        );
                        let operand_policy = if strict_op.is_comparison() {
                            None
                        } else {
                            left.result
                                .and_then(|ty| match ty {
                                    ValueType::Scalar(_, qual) => qual.policy,
                                    _ => None,
                                })
                                .or_else(|| {
                                    right.result.and_then(|ty| match ty {
                                        ValueType::Scalar(_, qual) => qual.policy,
                                        _ => None,
                                    })
                                })
                        };
                        let policy = if is_bitwise {
                            None
                        } else {
                            Policy::of_domain(binary.policy).or(operand_policy)
                        };
                        let effective_result = if strict_op.is_comparison() {
                            Some(ValueType::plain(ScalarType::Boolean))
                        } else {
                            let base =
                                if matches!(strict_op, Strict::ShiftLeft | Strict::ShiftRight) {
                                    left.result.or(result_type).or(expected_scalar)
                                } else {
                                    result_type.or(expected_scalar).or(left.result)
                                };
                            if let (Some(base_ty), Some(pol)) = (base, operand_policy) {
                                base_ty.qualified(crate::body::Qualification::of_policy(pol))
                            } else {
                                base
                            }
                        };
                        Ok(Expression {
                            call_context: None,
                            kind: ExpressionKind::Strict {
                                operation: strict_op,
                                policy,
                                left: Box::new(left),
                                right: Box::new(right),
                            },
                            result: effective_result,
                            source,
                        })
                    }
                }
            }
            ExpressionNode::Unary(unary) => {
                let operand = self.lower_expression(unary.operand)?;
                let kind = match unary.operator {
                    UnaryOperator::LogicalNot => ExpressionKind::Not(Box::new(operand)),
                    UnaryOperator::BitwiseNot => ExpressionKind::BitwiseNot(Box::new(operand)),
                    UnaryOperator::Dereference => {
                        if let ExpressionKind::Slot(slot) = operand.kind
                            && self.scope.is_borrowed(slot)
                        {
                            return Ok(operand);
                        }
                        ExpressionKind::Referent(Box::new(operand))
                    }
                };
                Ok(Expression {
                    call_context: None,
                    kind,
                    result: result_type,
                    source,
                })
            }
            ExpressionNode::Cast(cast) => {
                if !cast.semantic_domain_arguments.is_empty()
                    && let Some(name) = self
                        .context
                        .syntax
                        .expressions
                        .identifier_path_members(cast.semantic_domain)
                        .last()
                    && self
                        .context
                        .domain_definition_by_name(name.as_str(self.context.syntax))
                        .is_some_and(|domain| {
                            domain.facts.is_empty()
                                && self
                                    .context
                                    .syntax
                                    .items
                                    .type_parameters(domain.type_parameters)
                                    .iter()
                                    .any(|param| {
                                        matches!(
                                            param.kind,
                                            syntax_trees::item::TypeParameterKind::Const { .. }
                                        )
                                    })
                        })
                {
                    return self.remove_marker(&cast);
                }
                if let Some(access) = cast.form.recast_access() {
                    return self.recast_reference(cast.value, result_type, access, source);
                }
                let mut operand = self.lower_expression(cast.value)?;
                if !matches!(cast.form, language_core::cast_form::CastForm::Entry(_))
                    && cast.semantic_domain.is_empty()
                    && let Some(ValueType::Record(operand_record, _, _)) = operand.result
                    && let Some(ValueType::Record(target_record, _, _)) = result_type
                    && operand_record == target_record
                {
                    return Ok(operand);
                }
                if let language_core::cast_form::CastForm::Entry(entry) = cast.form
                    && let Some(ValueType::Record(carrier, mut qualification, regions)) =
                        operand.result
                    && let Some(domain) = self
                        .context
                        .resolved
                        .expression_symbol(self.context.dense_index, handle)
                    && let Some(instance) = {
                        let nominal_carrier =
                            match self.context.records.get(carrier).map(|row| &row.shape) {
                                Some(StorageShape::Reference { referent, .. }) => *referent,
                                _ => carrier,
                            };
                        self.context.nominal_instance(
                            self.machine_id,
                            nominal_carrier,
                            domain,
                            cast.semantic_domain_arguments,
                            self.spec_type_args,
                        )?
                    }
                {
                    qualification.domains = match entry.kind {
                        language_core::cast_form::CastEntryKind::Add => {
                            qualification.domains.with(instance)
                        }
                        language_core::cast_form::CastEntryKind::Remove => {
                            qualification.domains.without(instance)
                        }
                        language_core::cast_form::CastEntryKind::Keep => qualification
                            .domains
                            .contains(instance)
                            .then_some(qualification.domains),
                    }
                    .ok_or_else(|| self.index_error())?;
                    let result = Some(ValueType::Record(carrier, qualification, regions));
                    // Requalify the descriptor, not the owned backing place.
                    if let ExpressionKind::Borrow { access, .. } = &operand.kind {
                        if *access != language_core::ReferenceAccess::Shared
                            || entry.kind != language_core::cast_form::CastEntryKind::Remove
                        {
                            return Err(self.index_error());
                        }
                        let backing = operand.result.ok_or_else(|| self.index_error())?;
                        let descriptor = self.context.intern_reference_record(
                            self.machine_id,
                            backing,
                            terminal_psi::StructuralAccess::SharedBorrow,
                        )?;
                        operand.result = Some(ValueType::Record(
                            descriptor,
                            backing.qualification(),
                            regions,
                        ));
                        let parent = Expression {
                            call_context: None,
                            kind: ExpressionKind::Requalify(Box::new(operand)),
                            result: Some(ValueType::Record(descriptor, qualification, regions)),
                            source,
                        };
                        let place = Expression {
                            call_context: None,
                            kind: ExpressionKind::Referent(Box::new(parent)),
                            result,
                            source,
                        };
                        return Ok(Expression {
                            call_context: None,
                            kind: ExpressionKind::Borrow {
                                access: language_core::ReferenceAccess::Shared,
                                place: Box::new(place),
                                home: None,
                                window: None,
                            },
                            result,
                            source,
                        });
                    }
                    return Ok(Expression {
                        call_context: None,
                        kind: ExpressionKind::Requalify(Box::new(operand)),
                        result,
                        source,
                    });
                }
                let target_type = match result_type {
                    Some(ty) => Some(ty),
                    None => {
                        if let Some(ty) = self.context.type_reference_type(cast.target_type) {
                            let concrete = substitute_generic_param_type(
                                self.context,
                                ty,
                                self.spec_type_args,
                            );
                            self.context.lower_type(
                                self.machine_id,
                                concrete,
                                self.spec_type_args,
                            )?
                        } else {
                            None
                        }
                    }
                };
                if operand.result.and_then(ValueType::scalar) == Some(ScalarType::Boolean)
                    && matches!(
                        target_type.and_then(ValueType::scalar),
                        Some(ScalarType::Integer(_))
                    )
                {
                    // A single guard evaluates even an effectful operand once. The resulting
                    // u1 goes through ordinary widening or checked conversion (including i1).
                    let bit = ValueType::plain(ScalarType::Integer(
                        IntegerType::new(IntegerSign::Unsigned, 1).expect("u1"),
                    ));
                    let literal = |value| Expression {
                        call_context: None,
                        kind: ExpressionKind::Integer(IntegerValue::Unsigned(value)),
                        result: Some(bit),
                        source,
                    };
                    operand = Expression {
                        call_context: None,
                        kind: ExpressionKind::Match {
                            subjects: Vec::new(),
                            arms: vec![(Selector::Guard(operand), literal(1))],
                            default: Some(Box::new(literal(0))),
                        },
                        result: Some(bit),
                        source,
                    };
                }
                let (kind, effective_result) = if let Some(policy) = Policy::of_domain(cast.domain)
                {
                    let qualified_result = target_type
                        .or(operand.result)
                        .and_then(|ty| ty.qualified(crate::body::Qualification::of_policy(policy)));
                    if let Some(ValueType::Scalar(target_scalar, _)) = qualified_result
                        && operand.result.and_then(ValueType::scalar) != Some(target_scalar)
                    {
                        self.coerce_literal_expression(
                            cast.value,
                            &mut operand,
                            ValueType::plain(target_scalar),
                        );
                        if operand.result.and_then(ValueType::scalar) != Some(target_scalar) {
                            operand = Expression {
                                call_context: None,
                                kind: ExpressionKind::Cast(Box::new(operand)),
                                result: Some(ValueType::plain(target_scalar)),
                                source,
                            };
                        }
                    }
                    (
                        ExpressionKind::Requalify(Box::new(operand)),
                        qualified_result,
                    )
                } else if !cast.target_type.is_valid()
                    || !cast.semantic_domain.is_empty()
                    || target_type == operand.result
                {
                    if let Some(entry) = cast.form.entry()
                        && !cast.semantic_domain.is_empty()
                    {
                        use language_core::cast_form::CastEntryKind;
                        let path = self
                            .context
                            .syntax
                            .expressions
                            .identifier_path_members(cast.semantic_domain);
                        let raw = path
                            .iter()
                            .map(|part| part.as_str(self.context.syntax))
                            .collect::<Vec<_>>()
                            .join("::");
                        let raw = raw.as_str();
                        let carrier_for_access = operand.result.map(|ty| match ty {
                            ValueType::Record(record, qual, regions) => {
                                if let Some(StorageShape::Reference { referent, .. }) =
                                    self.context.records.get(record).map(|row| &row.shape)
                                {
                                    ValueType::Record(*referent, qual, regions)
                                } else {
                                    ty
                                }
                            }
                            other => other,
                        });
                        let definition = self
                            .context
                            .resolved
                            .expression_symbol(self.context.dense_index, handle)
                            .and_then(|symbol| self.context.item_for_symbol(symbol.raw()))
                            .and_then(|item| match self.context.syntax.items.item(item) {
                                syntax_trees::item::Item::Domain(domain) => Some(domain),
                                _ => None,
                            })
                            .or_else(|| match carrier_for_access {
                                Some(ty) => super::access::carrier_domain(self.context, ty, raw),
                                None => self.context.domain_definition_by_name(raw),
                            });
                        let name = definition.map_or(raw, |definition| {
                            definition.name.as_str(self.context.syntax)
                        });
                        let routed = match definition {
                            Some(definition) => super::access::application_for_definition(
                                self.context,
                                self.machine_id,
                                definition,
                                carrier_for_access,
                                entry.kind != CastEntryKind::Remove,
                            )?,
                            None => crate::body::DomainSet::EMPTY,
                        };
                        // A structural predicate can constrain a value without an
                        // issuance route. It still needs a checked arrival.
                        if routed.is_empty()
                            && entry.kind == CastEntryKind::Add
                            && let Some(domain) = definition
                            && !domain.facts.is_empty()
                            && domain.type_parameters.is_empty()
                            && let Some(carrier @ ValueType::Record(record, ..)) = operand.result
                            && matches!(
                                self.context.records.get(record).map(|row| &row.shape),
                                Some(StorageShape::FixedArray { .. } | StorageShape::Record(_))
                            )
                        {
                            let predicate = super::contracts::domain_predicate(
                                self.context,
                                self.machine_id,
                                domain,
                                carrier,
                            )?;
                            let label = match (
                                self.context.records.get(record).map(|row| &row.shape),
                                self.context
                                    .syntax
                                    .type_references
                                    .type_reference(domain.target_type),
                            ) {
                                (
                                    Some(StorageShape::FixedArray {
                                        length: terminal_psi::ArrayExtent::Literal(length),
                                        ..
                                    }),
                                    syntax_trees::types::TypeReferenceNode::FixedArray {
                                        element_type,
                                        ..
                                    },
                                ) => format!(
                                    "[{}; {length}]",
                                    self.context.format_schema_type_reference(*element_type)
                                ),
                                _ => self
                                    .context
                                    .format_schema_type_reference(domain.target_type),
                            };
                            let statement = super::contracts::format_domain_membership_statement(
                                self.context,
                                Some(domain),
                                Some(&label),
                                name,
                                &[],
                            );
                            return Ok(Expression {
                                call_context: None,
                                kind: ExpressionKind::Establish {
                                    operand: Box::new(operand),
                                    clauses: vec![predicate],
                                    const_values: Vec::new(),
                                    stated: terminal_check_tables::program::EstablishedCondition::DomainMembership(statement),
                                },
                                result: Some(carrier),
                                source,
                            });
                        }
                        if !routed.is_empty() {
                            if !cast.semantic_domain_arguments.is_empty()
                                && !definition.is_some_and(|definition| {
                                    super::access::generic_type_domain_matches(
                                        self.context,
                                        definition,
                                        cast.semantic_domain_arguments.len(),
                                    )
                                })
                            {
                                return Err(super::access::unsupported(self.machine_id));
                            }
                            let carrier = operand
                                .result
                                .ok_or_else(|| super::access::unsupported(self.machine_id))?;
                            let mut qualification = carrier.qualification();
                            let refinement = if entry.kind == CastEntryKind::Add
                                && let Some(child) = definition
                                && super::access::refinement_parent(
                                    self.context,
                                    self.machine_id,
                                    child,
                                )?
                                .is_some()
                            {
                                Some(child)
                            } else {
                                None
                            };
                            for domain in routed.members() {
                                qualification.domains = match entry.kind {
                                    CastEntryKind::Keep
                                        if qualification.domains.contains(domain) =>
                                    {
                                        Some(qualification.domains)
                                    }
                                    CastEntryKind::Keep => None,
                                    CastEntryKind::Remove => qualification.domains.without(domain),
                                    CastEntryKind::Add
                                        if !qualification.domains.contains(domain)
                                            && super::access::has_no_issuers(
                                                self.context,
                                                domain,
                                            ) =>
                                    {
                                        return Err(refuse(
                                            self.machine_id,
                                            Construct::Machine,
                                            Unserved::Contract(
                                                "access policy permits no source issuer",
                                            ),
                                        ));
                                    }
                                    // Adding a child can retain an existing ancestor.
                                    // A duplicate direct addition still fails closed.
                                    CastEntryKind::Add
                                        if qualification.domains.contains(domain)
                                            && refinement.is_some_and(|child| {
                                                super::access::domain_symbol(self.context, child)
                                                    .is_some_and(|symbol| {
                                                        symbol != domain.identity.0
                                                    })
                                            }) =>
                                    {
                                        Some(qualification.domains)
                                    }
                                    CastEntryKind::Add => qualification.domains.with(domain),
                                }
                                .ok_or_else(|| super::access::unsupported(self.machine_id))?;
                            }
                            let result = carrier
                                .qualified(qualification)
                                .ok_or_else(|| super::access::unsupported(self.machine_id))?;
                            if result == carrier && refinement.is_none() {
                                return Ok(operand);
                            }
                            let mut effective_result = result;
                            // Domain casts on borrowed slots reborrow the descriptor, never read the backing.
                            let access = match operand.kind {
                                ExpressionKind::Slot(slot)
                                    if entry.kind == CastEntryKind::Remove =>
                                {
                                    self.scope.borrowed_access(slot)
                                }
                                ExpressionKind::Borrow {
                                    access: language_core::ReferenceAccess::Shared,
                                    ..
                                } => Some(language_core::ReferenceAccess::Shared),
                                ExpressionKind::Borrow { .. } => {
                                    return Err(refuse(
                                        self.machine_id,
                                        Construct::Machine,
                                        Unserved::Contract(
                                            "a shared requalification must preserve the referent's issued domains",
                                        ),
                                    ));
                                }
                                _ => None,
                            };
                            if let Some(access) = access
                                && let ValueType::Record(carrier_record, _, regions) = carrier
                                && !matches!(
                                    self.context
                                        .records
                                        .get(carrier_record)
                                        .map(|row| &row.shape),
                                    Some(StorageShape::Reference { .. })
                                )
                            {
                                let descriptor = self.context.intern_reference_record(
                                    self.machine_id,
                                    carrier,
                                    crate::lower::places::borrowed_access(access),
                                )?;
                                let held =
                                    ValueType::Record(descriptor, carrier.qualification(), regions);
                                if !self.coerce_reference_field_value(&mut operand, held, source) {
                                    return Err(super::access::unsupported(self.machine_id));
                                }
                                effective_result =
                                    ValueType::Record(descriptor, qualification, regions);
                            }
                            let clauses = match (entry.kind, carrier) {
                                (CastEntryKind::Add, _) if let Some(child) = refinement => {
                                    let predicate = super::contracts::domain_predicate(
                                        self.context,
                                        self.machine_id,
                                        child,
                                        result,
                                    )?;
                                    (predicate != semantic_vocabulary::Proposition::Truth)
                                        .then_some(vec![predicate])
                                }
                                (CastEntryKind::Add, ValueType::Scalar(scalar, _)) => {
                                    self.lower_domain_entry_clauses_for_cast(&cast, scalar)?
                                }
                                (CastEntryKind::Add, ValueType::Record(_, _, _)) => {
                                    let mut structural_clauses = Vec::new();
                                    for domain in routed.members() {
                                        if let Some(item_handle) =
                                            self.context.item_for_symbol(domain.identity.0)
                                            && let syntax_trees::item::Item::Domain(definition) =
                                                self.context.syntax.items.item(item_handle)
                                        {
                                            let predicate = super::contracts::domain_predicate(
                                                self.context,
                                                self.machine_id,
                                                definition,
                                                carrier.erased(),
                                            )?;
                                            if predicate != semantic_vocabulary::Proposition::Truth
                                            {
                                                structural_clauses.push(predicate);
                                            }
                                        }
                                    }
                                    (!structural_clauses.is_empty()).then_some(structural_clauses)
                                }
                                _ => None,
                            };
                            let kind = match clauses {
                                Some(clauses) => {
                                    let carrier_label = match carrier {
                                        ValueType::Scalar(scalar, _) => Some(
                                            super::contracts::format_scalar_carrier_name(scalar),
                                        ),
                                        _ => None,
                                    };
                                    let const_args = self
                                        .context
                                        .literal_arguments(cast.semantic_domain_arguments)
                                        .map(|args| {
                                            args.into_iter()
                                                .map(|v| v.to_string())
                                                .collect::<Vec<_>>()
                                        })
                                        .unwrap_or_default();
                                    let stated_domain =
                                        super::contracts::format_domain_membership_statement(
                                            self.context,
                                            definition,
                                            carrier_label.as_deref(),
                                            name,
                                            &const_args,
                                        );
                                    ExpressionKind::Establish {
                                        operand: Box::new(operand),
                                        clauses,
                                        const_values: Vec::new(),
                                        stated: terminal_check_tables::program::EstablishedCondition::DomainMembership(
                                            stated_domain,
                                        ),
                                    }
                                }
                                None => ExpressionKind::Requalify(Box::new(operand)),
                            };
                            return Ok(Expression {
                                call_context: None,
                                kind,
                                result: Some(effective_result),
                                source,
                            });
                        }
                    }
                    // Domain entry cast (`as +Domain`) must establish the domain's predicates
                    // on the operand so Stage 06 proves or refuses membership (wiki/spec/language/domains.md).
                    if matches!(
                        cast.form,
                        language_core::cast_form::CastForm::Entry(entry)
                            if entry.kind == language_core::cast_form::CastEntryKind::Add
                    ) && !cast.semantic_domain.is_empty()
                    {
                        if let Some(target_scalar) = target_type.and_then(ValueType::scalar)
                            && operand.result.and_then(ValueType::scalar) != Some(target_scalar)
                        {
                            self.coerce_literal_expression(
                                cast.value,
                                &mut operand,
                                ValueType::plain(target_scalar),
                            );
                        }
                        if let Some(scalar_type) = operand.result.and_then(ValueType::scalar)
                            && let Some(clauses) =
                                self.lower_domain_entry_clauses_for_cast(&cast, scalar_type)?
                        {
                            let domain_name = self
                                .context
                                .syntax
                                .expressions
                                .identifier_path_members(cast.semantic_domain)
                                .last()
                                .map(|ident| ident.as_str(self.context.syntax))
                                .unwrap_or_default();
                            let definition = operand
                                .result
                                .and_then(|carrier| {
                                    super::access::carrier_domain(
                                        self.context,
                                        carrier,
                                        domain_name,
                                    )
                                })
                                .or_else(|| self.context.domain_definition_by_name(domain_name));
                            let effective = if let Some(application) =
                                self.cast_application(&cast, scalar_type)
                            {
                                let Some(ValueType::Scalar(_, mut qualification)) = operand.result
                                else {
                                    unreachable!()
                                };
                                qualification.domains = qualification
                                    .domains
                                    .with(application.instance)
                                    .ok_or_else(|| {
                                        crate::reject(
                                            self.machine_id,
                                            source,
                                            "invalid domain addition",
                                        )
                                    })?;
                                Some(ValueType::Scalar(scalar_type, qualification))
                            } else {
                                operand.result
                            };
                            let domain_def = definition
                                .or_else(|| self.context.domain_definition_by_name(domain_name));
                            let carrier_label =
                                super::contracts::format_scalar_carrier_name(scalar_type);
                            let const_args = self
                                .context
                                .literal_arguments(cast.semantic_domain_arguments)
                                .map(|args| {
                                    args.into_iter().map(|v| v.to_string()).collect::<Vec<_>>()
                                })
                                .unwrap_or_default();
                            let stated_domain =
                                super::contracts::format_domain_membership_statement(
                                    self.context,
                                    domain_def,
                                    Some(&carrier_label),
                                    domain_name,
                                    &const_args,
                                );
                            return Ok(Expression {
                                call_context: None,
                                kind: ExpressionKind::Establish {
                                    operand: Box::new(operand),
                                    clauses,
                                    const_values: Vec::new(),
                                    stated: terminal_check_tables::program::EstablishedCondition::DomainMembership(
                                        stated_domain,
                                    ),
                                },
                                result: effective,
                                source,
                            });
                        }
                    }
                    // Policy domain entry/exit (`as +Wrapping`, `as -Wrapping`, etc.) requalifies
                    // the integer carrier with the matching arithmetic policy.
                    if !cast.semantic_domain.is_empty() {
                        let semantic_policy = self
                            .context
                            .resolved
                            .expression_symbol(self.context.dense_index, handle)
                            .and_then(|symbol| self.context.policy_for_symbol(symbol.raw()));
                        if let Some(pol) = semantic_policy {
                            let new_qual = match cast.form {
                                language_core::cast_form::CastForm::Entry(entry)
                                    if entry.kind
                                        == language_core::cast_form::CastEntryKind::Add =>
                                {
                                    crate::body::Qualification::of_policy(pol)
                                }
                                _ => crate::body::Qualification::NONE,
                            };
                            let qualified = target_type
                                .or(operand.result)
                                .and_then(|ty| ty.qualified(new_qual));
                            if let Some(ValueType::Scalar(target_scalar, _)) = qualified
                                && operand.result.and_then(ValueType::scalar) != Some(target_scalar)
                            {
                                self.coerce_literal_expression(
                                    cast.value,
                                    &mut operand,
                                    ValueType::plain(target_scalar),
                                );
                                if operand.result.and_then(ValueType::scalar) != Some(target_scalar)
                                {
                                    operand = Expression {
                                        call_context: None,
                                        kind: ExpressionKind::Cast(Box::new(operand)),
                                        result: Some(ValueType::plain(target_scalar)),
                                        source,
                                    };
                                }
                            }
                            return Ok(Expression {
                                call_context: None,
                                kind: ExpressionKind::Requalify(Box::new(operand)),
                                result: qualified,
                                source,
                            });
                        }
                    }
                    if let language_core::cast_form::CastForm::Entry(entry) = cast.form
                        && entry.kind == language_core::cast_form::CastEntryKind::Remove
                        && let Some(ValueType::Scalar(scalar, mut qualification)) = operand.result
                        && !qualification.domains.is_empty()
                    {
                        qualification.domains = self
                            .cast_application(&cast, scalar)
                            .and_then(|application| {
                                qualification.domains.without(application.instance)
                            })
                            .ok_or_else(|| {
                                crate::reject(
                                    self.machine_id,
                                    source,
                                    "domain removal must match the exact application",
                                )
                            })?;
                        return Ok(Expression {
                            call_context: None,
                            kind: ExpressionKind::Requalify(Box::new(operand)),
                            result: Some(ValueType::Scalar(scalar, qualification)),
                            source,
                        });
                    }
                    // Domain exit cast (`as -Domain`), predicate-free domain entry, or identity
                    // carrier cast preserves the carrier value.
                    return Ok(operand);
                } else if let (Some(from_scalar), Some(to_scalar)) = (
                    operand.result.and_then(ValueType::scalar),
                    target_type.and_then(ValueType::scalar),
                ) && from_scalar == to_scalar
                {
                    // Same scalar carrier with different qualification (e.g. `x as u64` where
                    // `x: u64 in Wrapping`) requalifies without an integer width conversion.
                    (ExpressionKind::Requalify(Box::new(operand)), target_type)
                } else if let (Some(from_scalar), Some(to_scalar)) = (
                    operand.result.and_then(ValueType::scalar),
                    target_type.and_then(ValueType::scalar),
                ) && (matches!(from_scalar, ScalarType::IeeeFloat(_))
                    || matches!(to_scalar, ScalarType::IeeeFloat(_)))
                {
                    use numerics::arithmetic::ArithmeticDomain;
                    use numerics::intrinsics::{NumericIntrinsic, NumericType};
                    let float_num_ty = |fmt: IeeeFloatFormat| match fmt {
                        IeeeFloatFormat::Binary32 => NumericType::F32,
                        IeeeFloatFormat::Binary64 => NumericType::F64,
                    };
                    let (meaning, established_operand) = match (from_scalar, to_scalar) {
                        (ScalarType::Integer(from_int), ScalarType::IeeeFloat(to_fmt)) => {
                            let carrier = semantic_vocabulary::fixed_integer_type(from_int).ok();
                            let meaning = carrier.map(|int_carrier| NumericIntrinsic::Conversion {
                                source: NumericType::Integer(int_carrier),
                                target: float_num_ty(to_fmt),
                                domain: ArithmeticDomain::Exact,
                            });
                            let source_term = ScalarTerm::value(
                                semantic_vocabulary::ValueId::new(1)
                                    .expect("fixed predicate formal"),
                                ScalarType::Integer(from_int),
                            );
                            let established = Expression {
                                call_context: None,
                                kind: ExpressionKind::Establish {
                                    operand: Box::new(operand),
                                    clauses: vec![Proposition::IntegerIeeeFloatExact {
                                        source: source_term,
                                        target: to_fmt,
                                    }],
                                    const_values: Vec::new(),
                                    stated: terminal_check_tables::program::EstablishedCondition::ExactRepresentation(
                                        format!(
                                            "the integer value is exactly representable in {}",
                                            match to_fmt {
                                                IeeeFloatFormat::Binary32 => "f32",
                                                IeeeFloatFormat::Binary64 => "f64",
                                            }
                                        ),
                                    ),
                                },
                                result: Some(ValueType::plain(from_scalar)),
                                source,
                            };
                            (meaning, established)
                        }
                        (ScalarType::IeeeFloat(from_fmt), ScalarType::Integer(to_int)) => {
                            let carrier = semantic_vocabulary::fixed_integer_type(to_int).ok();
                            let meaning = carrier.map(|int_carrier| NumericIntrinsic::Conversion {
                                source: float_num_ty(from_fmt),
                                target: NumericType::Integer(int_carrier),
                                domain: ArithmeticDomain::Exact,
                            });
                            let source_term = ScalarTerm::value(
                                semantic_vocabulary::ValueId::new(1)
                                    .expect("fixed predicate formal"),
                                ScalarType::IeeeFloat(from_fmt),
                            );
                            let established = Expression {
                                call_context: None,
                                kind: ExpressionKind::Establish {
                                    operand: Box::new(operand),
                                    clauses: vec![Proposition::IeeeFloatIntegerExact {
                                        source: source_term,
                                        target: to_int,
                                    }],
                                    const_values: Vec::new(),
                                    stated: terminal_check_tables::program::EstablishedCondition::ExactRepresentation(
                                        "the float value is exactly representable in the target integer".to_owned(),
                                    ),
                                },
                                result: Some(ValueType::plain(from_scalar)),
                                source,
                            };
                            (meaning, established)
                        }
                        (ScalarType::IeeeFloat(from_fmt), ScalarType::IeeeFloat(to_fmt)) => {
                            let meaning = Some(NumericIntrinsic::Conversion {
                                source: float_num_ty(from_fmt),
                                target: float_num_ty(to_fmt),
                                domain: ArithmeticDomain::Exact,
                            });
                            (meaning, operand)
                        }
                        _ => (None, operand),
                    };
                    if let Some(intrinsic) = meaning
                        && let Ok(declaration) =
                            terminal_semantics::numeric_primitives::float_declaration(intrinsic)
                        && let Some(boundary) =
                            self.context
                                .numeric_conversion(declaration, from_scalar, to_scalar)
                    {
                        let callee = CallTarget::Boundary {
                            boundary,
                            installed_interrupt: None,
                        };
                        return Ok(Expression {
                            call_context: None,
                            kind: ExpressionKind::Call {
                                callee,
                                arguments: vec![established_operand],
                                proof_arguments: Vec::new(),
                                required_contract: None,
                                static_reach_binding: None,
                                static_reach_arguments: Vec::new(),
                                forwarded_binders: Vec::new(),
                                designated: None,
                            },
                            result: target_type,
                            source,
                        });
                    }
                    (
                        ExpressionKind::Cast(Box::new(established_operand)),
                        target_type,
                    )
                } else {
                    (ExpressionKind::Cast(Box::new(operand)), target_type)
                };
                Ok(Expression {
                    call_context: None,
                    kind,
                    result: effective_result,
                    source,
                })
            }
            ExpressionNode::Call(call) => {
                if let Some(theorem_expr) = self.try_lower_theorem_param_call(&call, source)? {
                    return Ok(theorem_expr);
                }
                if let Some(quotient_expr) =
                    self.try_lower_quotient_lift_call(&call, result_type, source)?
                {
                    return Ok(quotient_expr);
                }
                if let Some(operation) =
                    self.context
                        .core_observation(self.machine_id, handle, &call)?
                {
                    return self.lower_core_observation(operation, &call, source);
                }
                if let Some(layout_expr) =
                    self.try_lower_data_layout_query(handle, &call, source)?
                {
                    return Ok(layout_expr);
                }
                if let Some(code_layout_expr) = self.try_lower_native_code_layout_query(
                    handle,
                    &call,
                    result_type,
                    expected,
                    source,
                )? {
                    return Ok(code_layout_expr);
                }
                if let Some(feature) =
                    self.context
                        .cpu_feature_query(self.machine_id, handle, &call)?
                {
                    return Ok(Expression {
                        call_context: None,
                        kind: match self.context.target.cpu_support(feature) {
                            Some(value) => ExpressionKind::Boolean(value),
                            None => ExpressionKind::CpuSupports(feature),
                        },
                        result: result_type,
                        source,
                    });
                }
                if let Some(expression) = self.access_operation(&call, expected, source)? {
                    return Ok(expression);
                }
                if let Some(atomic_expr) =
                    self.try_lower_atomic_call(handle, &call, result_type, source)?
                {
                    return Ok(atomic_expr);
                }
                if let Some(loc_expr) =
                    self.try_lower_storage_location_call(handle, &call, result_type, source)?
                {
                    return Ok(loc_expr);
                }
                if let Some(activation_expr) = self.try_lower_activation_claim_call(
                    handle,
                    &call,
                    result_type,
                    expected,
                    source,
                )? {
                    return Ok(activation_expr);
                }
                if let Some(native_borrow_expr) =
                    self.try_lower_native_borrow_call(handle, &call, result_type, expected, source)?
                {
                    return Ok(native_borrow_expr);
                }
                if let Some(build_expr) = super::build_ops::try_lower_designated_build_expression(
                    self,
                    handle,
                    &call,
                    result_type,
                    source,
                )? {
                    return Ok(build_expr);
                }
                let target_name = call.target.as_str(self.context.syntax).to_owned();
                let call_path = extract_call_path(self.context, call.receiver, &target_name);
                let call_span = self.context.syntax.expressions.source_span(handle);

                // A runtime machine value is an indirect call even when a free
                // machine shares its name. Keep it on the ordinary expression
                // path below, including the callable's own invocation contract.
                let local_callable =
                    !call.receiver.is_valid() && self.is_local_callable(call.callee);
                let mut selected_constant = false;
                let mut receiver_consumed_by_callable_field = false;
                let callee = if !local_callable
                    && let Some(resolved_target) = self.context.resolve_call_target(
                        self.source,
                        self.boundary_call_site_scope(),
                        handle,
                        call.callee,
                        result_type,
                    ) {
                    match resolved_target {
                        ResolvedSideTableCall::Machine(machine_id) => {
                            if let Some(detail) =
                                self.context.direct_boundary_call_error(machine_id)
                            {
                                return Err(crate::reject(self.machine_id, source, detail));
                            }
                            self.context.check_reflect_schema_visibility(
                                self.machine_id,
                                self.source,
                                machine_id,
                                source,
                            )?;
                            if let Some(schema_bytes) = self
                                .context
                                .build_reflect_schema_bytes(self.source, machine_id)
                            {
                                let schema_result = result_type.or_else(|| {
                                    self.signatures.get(machine_id).and_then(|s| s.result)
                                });
                                let storage_type = match schema_result {
                                    Some(ValueType::Record(rec_id, _, _)) => {
                                        self.context.records.get(rec_id).and_then(|rec| match &rec
                                            .shape
                                        {
                                            StorageShape::Record(fields) => {
                                                fields.first().map(|f| f.value_type)
                                            }
                                            _ => None,
                                        })
                                    }
                                    _ => None,
                                };
                                let storage_type = match storage_type {
                                    Some(ty) => Some(ty),
                                    None => self.context.lower_type(
                                        self.machine_id,
                                        TypeId::STR,
                                        self.spec_type_args,
                                    )?,
                                };
                                let storage_expr = Expression {
                                    call_context: None,
                                    kind: ExpressionKind::ByteLiteral(schema_bytes),
                                    result: storage_type,
                                    source,
                                };
                                return Ok(Expression {
                                    call_context: None,
                                    kind: ExpressionKind::Record {
                                        mutable_omission: None,
                                        package_witnesses: Vec::new(),
                                        fields: vec![(0, storage_expr)],
                                        erased: Vec::new(),
                                    },
                                    result: schema_result,
                                    source,
                                });
                            }
                            CallTarget::Machine(machine_id)
                        }
                        ResolvedSideTableCall::Boundary(boundary_id) => CallTarget::Boundary {
                            boundary: boundary_id,
                            installed_interrupt: None,
                        },
                    }
                } else if !local_callable
                    && let Some(boundary_id) =
                        self.try_lower_generic_boundary_call(handle, &call)?
                {
                    CallTarget::Boundary {
                        boundary: boundary_id,
                        installed_interrupt: None,
                    }
                } else if !local_callable
                    && let Some(machine_id) =
                        self.resolve_enclosing_static_callback_param(handle, call.callee)
                {
                    CallTarget::Machine(machine_id)
                } else if call.receiver.is_valid()
                    && !call.target_is_static
                    && !target_name.is_empty()
                {
                    // Callable field call (`record.run(args)` where `run` has Callable type).
                    let raw_recv = self.lower_expression(call.receiver)?;
                    let base_recv = match raw_recv.kind {
                        ExpressionKind::Borrow { place, .. } => *place,
                        _ => raw_recv,
                    };
                    let Some(ValueType::Record(recv_rec_id, _, _)) = base_recv.result else {
                        let mut error = refuse(
                            self.machine_id,
                            Construct::Machine,
                            Unserved::Call("unresolved call target in PreparedSideTable"),
                        );
                        error.source_span = source.span();
                        return Err(error);
                    };
                    let Some(field_index) =
                        self.context
                            .record_metadata_for(recv_rec_id)
                            .and_then(|meta| {
                                meta.field_names
                                    .iter()
                                    .position(|name| name == &target_name)
                            })
                    else {
                        let mut error = refuse(
                            self.machine_id,
                            Construct::Machine,
                            Unserved::Call("unresolved call target in PreparedSideTable"),
                        );
                        error.source_span = source.span();
                        return Err(error);
                    };
                    let Some(field_ty) = self
                        .context
                        .records
                        .get(recv_rec_id)
                        .and_then(|rec| rec.fields().get(field_index))
                        .map(|field| field.value_type)
                    else {
                        let mut error = refuse(
                            self.machine_id,
                            Construct::Machine,
                            Unserved::Call("unresolved call target in PreparedSideTable"),
                        );
                        error.source_span = source.span();
                        return Err(error);
                    };
                    let field_source = self.origin_for_expression(call.callee);
                    let field_ty =
                        self.opened_field(recv_rec_id, &base_recv, field_ty, field_source)?;
                    let ValueType::Scalar(ScalarType::Callable(contract), _) = field_ty else {
                        let mut error = refuse(
                            self.machine_id,
                            Construct::Machine,
                            Unserved::Call("unresolved call target in PreparedSideTable"),
                        );
                        error.source_span = source.span();
                        return Err(error);
                    };
                    receiver_consumed_by_callable_field = true;
                    CallTarget::Selected {
                        callable: Box::new(Expression {
                            call_context: None,
                            kind: ExpressionKind::Field {
                                base: Box::new(base_recv),
                                field: field_index,
                            },
                            result: Some(field_ty),
                            source: field_source,
                        }),
                        contract,
                    }
                } else if call.callee.is_valid() {
                    // Dynamic callable / closure call (`callee(args)` where callee has Callable type).
                    let mut callable_expr = self.lower_expression(call.callee)?;
                    if let Some(ValueType::Record(record, _, _)) = callable_expr.result
                        && let Some((_, rows)) = self
                            .context
                            .finite_contracts
                            .iter()
                            .find(|(family, _)| *family == record)
                    {
                        let arguments = if !call.machine_arguments.is_empty() {
                            &call.machine_arguments[..]
                        } else if let ExpressionNode::Name {
                            application: Some(application),
                            ..
                        } = self.context.syntax.expressions.expression(call.callee)
                        {
                            &application.arguments[..]
                        } else {
                            &[]
                        };
                        let selected = match arguments {
                            [argument] => argument
                                .const_literal
                                .as_ref()
                                .and_then(|literal| literal.value_u64()),
                            _ => None,
                        };
                        if selected.is_none()
                            && let [argument] = arguments
                            && argument.const_literal.is_none()
                            && let Some(signature) = self.context.family_signature(record)
                            && let [parameter] = self.context.syntax.items.type_parameters(
                                self.context
                                    .syntax
                                    .items
                                    .state_signature(signature)
                                    .type_parameters,
                            )
                        {
                            let name = parameter.name.as_str(self.context.syntax);
                            return Err(crate::reject(
                                self.machine_id,
                                source,
                                format!(
                                    "cannot pass a runtime value to `const` finite-family parameter `{name}`"
                                ),
                            ));
                        }
                        let Some((field, (_, contract))) = rows
                            .iter()
                            .enumerate()
                            .find(|(_, (value, _))| Some(*value) == selected)
                        else {
                            return Err(refuse(
                                self.machine_id,
                                Construct::Machine,
                                Unserved::Call("constant family row outside declared domain"),
                            ));
                        };
                        callable_expr = Expression {
                            kind: ExpressionKind::Field {
                                base: Box::new(callable_expr),
                                field,
                            },
                            call_context: None,
                            result: Some(ValueType::plain(ScalarType::Callable(*contract))),
                            source,
                        };
                        selected_constant = true;
                    }
                    let Some(ValueType::Scalar(ScalarType::Callable(contract), _)) =
                        callable_expr.result
                    else {
                        let mut error = refuse(
                            self.machine_id,
                            Construct::Machine,
                            Unserved::Call("unresolved call target in PreparedSideTable"),
                        );
                        error.source_span = source.span();
                        return Err(error);
                    };
                    CallTarget::Selected {
                        callable: Box::new(callable_expr),
                        contract,
                    }
                } else {
                    let mut error = refuse(
                        self.machine_id,
                        Construct::Machine,
                        Unserved::Call("unresolved call target in PreparedSideTable"),
                    );
                    error.source_span = source.span();
                    return Err(error);
                };

                self.collected_calls.push(SideTableCallSite {
                    machine: self.machine_id,
                    path: call_path,
                    span: call_span,
                });

                let callee_sig_info: Option<(
                    Vec<ValueType>,
                    Vec<(usize, language_core::ReferenceAccess)>,
                )> = match &callee {
                    CallTarget::Machine(target_id) => self.signatures.get(*target_id).map(|sig| {
                        (
                            sig.parameters.clone(),
                            sig.borrowed
                                .iter()
                                .map(|item| (item.position, item.access))
                                .collect(),
                        )
                    }),
                    CallTarget::Boundary { boundary, .. } => {
                        self.context.boundaries.row(*boundary).map(|row| {
                            (
                                row.signature.parameters.clone(),
                                row.signature
                                    .borrowed
                                    .iter()
                                    .map(|item| (item.position, item.access))
                                    .collect(),
                            )
                        })
                    }
                    CallTarget::Selected { contract, .. } => {
                        self.context.callables.contracts.get(*contract).map(|c| {
                            (
                                c.signature.parameters.clone(),
                                c.signature
                                    .borrowed
                                    .iter()
                                    .map(|item| (item.position, item.access))
                                    .collect(),
                            )
                        })
                    }
                };

                let mut arguments = Vec::new();
                let mut call_arg_texts = Vec::new();
                if call.receiver.is_valid()
                    && !call.target_is_static
                    && !receiver_consumed_by_callable_field
                {
                    let syntax = self.context.syntax;
                    let recv_text = syntax
                        .expressions
                        .expression(call.receiver)
                        .display_name(syntax);
                    let recv_expr = self.lower_expression(call.receiver)?;
                    let adapted = self.adapt_call_argument(
                        call.receiver,
                        recv_expr,
                        0,
                        callee_sig_info.as_ref(),
                    );
                    if matches!(adapted.kind, ExpressionKind::Borrow { .. }) {
                        let loan_span = adapted.source.span().unwrap_or(call_span);
                        self.names.push_loan(loan_span, 0, &recv_text);
                    }
                    call_arg_texts.push(recv_text);
                    arguments.push(adapted);
                }
                let arg_handles: Vec<ExpressionHandle> = self
                    .context
                    .syntax
                    .expressions
                    .expression_handles(call.arguments)
                    .to_vec();
                for arg_handle in arg_handles {
                    let arg_pos = arguments.len();
                    call_arg_texts.push(
                        self.context
                            .syntax
                            .expressions
                            .expression(arg_handle)
                            .display_name(self.context.syntax),
                    );
                    if let CallTarget::Machine(target_id) = callee
                        && let Some(slot) = self.evidence.argument(
                            self.context,
                            self.scope,
                            self.machine_id,
                            target_id,
                            &call,
                            arg_pos,
                            arg_handle,
                        )?
                    {
                        arguments.push(Expression {
                            call_context: None,
                            kind: ExpressionKind::Slot(slot),
                            result: Some(ValueType::plain(ScalarType::Boolean)),
                            source: self.origin_for_expression(arg_handle),
                        });
                        continue;
                    }
                    let expected = callee_sig_info
                        .as_ref()
                        .and_then(|(parameters, _)| parameters.get(arg_pos))
                        .copied();
                    let arg_is_erased = match callee {
                        CallTarget::Machine(target_id) => self
                            .signatures
                            .get(target_id)
                            .is_some_and(|sig| sig.is_erased(arg_pos)),
                        _ => false,
                    };
                    let saved_erased_context = self.erased_context;
                    if arg_is_erased {
                        self.erased_context = true;
                    }
                    let lowered_arg =
                        self.lower_expression_into(arg_handle, Default::default(), expected, false);
                    self.erased_context = saved_erased_context;
                    let arg_expr = lowered_arg?;
                    if selected_constant && arg_expr.result != expected {
                        if let (Some(required), Some(actual)) = (expected, arg_expr.result)
                            && let Some(detail) =
                                self.context.const_argument_mismatch(required, actual)
                        {
                            return Err(crate::reject(self.machine_id, arg_expr.source, detail));
                        }
                        return Err(refuse(
                            self.machine_id,
                            Construct::Machine,
                            Unserved::Call("argument type disagrees with specialized family row"),
                        ));
                    }
                    let mut pushed_qualified_generic = false;
                    if let Some(actual) = arg_expr.result
                        && !actual.qualification().domains.is_empty()
                        && let CallTarget::Machine(target) = callee
                        && let Some(plan) = self
                            .context
                            .machine_plans
                            .iter()
                            .find(|plan| plan.machine_id == target)
                        && let Some(declaration) = self.context.machine_decl(plan.source)
                        && !declaration.type_parameters.is_empty()
                        && let Some(&state) = self
                            .context
                            .syntax
                            .items
                            .state_handles(declaration.states)
                            .get(plan.state_index)
                        && let Some(&formal) = self
                            .context
                            .syntax
                            .items
                            .state_parameters(self.context.syntax.items.state(state).parameters)
                            .get(arg_pos)
                        && let reference = self
                            .context
                            .syntax
                            .items
                            .state_parameter(formal)
                            .type_reference
                        && reference.is_valid()
                        && let syntax_trees::types::TypeReferenceNode::Named(name) = self
                            .context
                            .syntax
                            .type_references
                            .type_reference(reference)
                        && self
                            .context
                            .syntax
                            .items
                            .type_parameters(declaration.type_parameters)
                            .iter()
                            .any(|parameter| {
                                parameter.name.as_str(self.context.syntax)
                                    == name.as_str(self.context.syntax)
                            })
                    {
                        self.context
                            .qualified_arguments
                            .push((target, arg_pos, actual));
                        pushed_qualified_generic = true;
                    }
                    if !pushed_qualified_generic
                        && let Some(ValueType::Record(expected_record, expected_qual, _)) = expected
                        && let Some(ValueType::Record(actual_record, actual_qual, _)) =
                            arg_expr.result
                        && expected_record == actual_record
                        && expected_qual.domains != actual_qual.domains
                    {
                        let carrier = self
                            .context
                            .records
                            .get(expected_record)
                            .map(|record| {
                                record
                                    .identity
                                    .split('@')
                                    .next()
                                    .unwrap_or("value")
                                    .to_owned()
                            })
                            .unwrap_or_else(|| "value".to_owned());
                        let body_owner = &self.names.machine;
                        let detail = match (
                            actual_qual.domains.is_empty(),
                            expected_qual.domains.is_empty(),
                        ) {
                            (true, false) => format!(
                                "this value's type carries no domain and the parameter it is passed for declares {} while reading the body of `{body_owner}`",
                                self.context
                                    .format_domain_set(expected_qual.domains, &carrier),
                            ),
                            (false, true) => format!(
                                "this value's type carries {} and the parameter it is passed for declares no domain while reading the body of `{body_owner}`",
                                self.context
                                    .format_domain_set(actual_qual.domains, &carrier),
                            ),
                            _ => format!(
                                "this value's type carries {} and the parameter it is passed for declares {} while reading the body of `{body_owner}`",
                                self.context
                                    .format_domain_set(actual_qual.domains, &carrier),
                                self.context
                                    .format_domain_set(expected_qual.domains, &carrier),
                            ),
                        };
                        return Err(crate::reject(self.machine_id, arg_expr.source, detail));
                    }
                    let adapted = self.adapt_call_argument(
                        arg_handle,
                        arg_expr,
                        arg_pos,
                        callee_sig_info.as_ref(),
                    );
                    if matches!(adapted.kind, ExpressionKind::Borrow { .. }) {
                        let syntax = self.context.syntax;
                        let lender = syntax
                            .expressions
                            .expression(arg_handle)
                            .display_name(syntax);
                        let loan_span = adapted.source.span().unwrap_or(call_span);
                        self.names.push_loan(loan_span, arg_pos, &lender);
                    }
                    arguments.push(adapted);
                }
                // Runtime value-generic arguments are appended below before recording call names.
                if let Some((parameters, _)) = &callee_sig_info {
                    for (argument, parameter) in arguments.iter().zip(parameters) {
                        if let (
                            Some(ValueType::Record(actual, actual_qual, _)),
                            ValueType::Record(expected, expected_qual, _),
                        ) = (argument.result, *parameter)
                        {
                            if actual != expected
                                && self.context.conflicting_applications(actual, expected)
                            {
                                return Err(crate::reject(
                                    self.machine_id,
                                    argument.source,
                                    "call argument differs from the parameter's generic application",
                                ));
                            }
                            if actual == expected
                                && !expected_qual.domains.is_empty()
                                && actual_qual.domains != expected_qual.domains
                            {
                                let body_owner = &self.names.machine;
                                let detail = if actual_qual.domains.is_empty() {
                                    format!(
                                        "this value's type carries no domain and the parameter it is passed for declares {} while reading the body of `{body_owner}`",
                                        self.context
                                            .format_domain_set(expected_qual.domains, "value"),
                                    )
                                } else {
                                    format!(
                                        "this value's type carries {} and the parameter it is passed for declares {} while reading the body of `{body_owner}`",
                                        self.context
                                            .format_domain_set(actual_qual.domains, "value"),
                                        self.context
                                            .format_domain_set(expected_qual.domains, "value"),
                                    )
                                };
                                return Err(crate::reject(
                                    self.machine_id,
                                    argument.source,
                                    detail,
                                ));
                            }
                        }
                    }
                }
                if let CallTarget::Machine(target_id) = callee
                    && let Some(target_plan) = self
                        .context
                        .machine_plans
                        .iter()
                        .find(|plan| plan.machine_id == target_id)
                    && let Some(target_decl) = self.context.machine_decl(target_plan.source)
                    && let Some(&state_handle) = self
                        .context
                        .syntax
                        .items
                        .state_handles(target_decl.states)
                        .get(target_plan.state_index)
                {
                    let state = self.context.syntax.items.state(state_handle);
                    let formal_handles: Vec<_> = self
                        .context
                        .syntax
                        .items
                        .state_parameters(state.parameters)
                        .iter()
                        .copied()
                        .filter(|&handle| {
                            self.context.syntax.items.state_parameter(handle).relevance
                                != language_core::BindingRelevance::Erased
                        })
                        .collect();
                    for (argument, formal_handle) in arguments.iter().zip(formal_handles) {
                        let formal = self.context.syntax.items.state_parameter(formal_handle);
                        let Some(expected_domain) = self
                            .context
                            .semantic_domain_for_type_reference(formal.type_reference)
                        else {
                            continue;
                        };
                        let mut unwrapped = argument;
                        loop {
                            match &unwrapped.kind {
                                ExpressionKind::Borrow { place, .. } => unwrapped = place,
                                ExpressionKind::Referent(inner) => unwrapped = inner,
                                _ => break,
                            }
                        }
                        let known_actual = match &unwrapped.kind {
                            ExpressionKind::Call {
                                callee: CallTarget::Selected { contract, .. },
                                ..
                            } => self
                                .context
                                .contract_signatures
                                .get(contract.get())
                                .copied()
                                .map(|sig_handle| {
                                    let ret = self
                                        .context
                                        .syntax
                                        .items
                                        .state_signature(sig_handle)
                                        .return_type;
                                    self.context.semantic_domain_for_type_reference(ret)
                                }),
                            _ => None,
                        };
                        if let Some(actual_domain) = known_actual
                            && actual_domain != Some(expected_domain)
                        {
                            let carrier = super::contracts::carrier_name_for_type_reference(
                                self.context,
                                formal.type_reference,
                            )
                            .unwrap_or_else(|| "value".to_owned());
                            let expected_name = self
                                .context
                                .qualified_domain_name(expected_domain.raw(), &carrier);
                            let body_owner = &self.names.machine;
                            let detail = match actual_domain {
                                None => format!(
                                    "this value's type carries no domain and the parameter it is passed for declares `{expected_name}` while reading the body of `{body_owner}`"
                                ),
                                Some(actual_symbol) => {
                                    let actual_name = self
                                        .context
                                        .qualified_domain_name(actual_symbol.raw(), &carrier);
                                    format!(
                                        "this value's type carries `{actual_name}` and the parameter it is passed for declares `{expected_name}` while reading the body of `{body_owner}`"
                                    )
                                }
                            };
                            return Err(crate::reject(self.machine_id, argument.source, detail));
                        }
                    }
                }
                let callee_result_type = match &callee {
                    CallTarget::Machine(target_id) => {
                        self.signatures.get(*target_id).and_then(|sig| sig.result)
                    }
                    CallTarget::Boundary { boundary, .. } => self
                        .context
                        .boundaries
                        .row(*boundary)
                        .and_then(|row| row.signature.result),
                    CallTarget::Selected { contract, .. } => self
                        .context
                        .callables
                        .contracts
                        .get(*contract)
                        .and_then(|c| c.signature.result),
                };
                // Append runtime `TypeParameterKind::Value` arguments (e.g. `read_at::<count>(items)`,
                // `read_at::<held.count>(items)`, or `selected::<width>(source)`) matching the
                // trailing runtime formals appended in `declarations.rs::lower_machine_signature`
                // and `context.rs` `TypeKind::Machine`.
                if let CallTarget::Selected { .. } = &callee
                    && !selected_constant
                {
                    let static_args: Vec<syntax_trees::expression::StaticMachineArgument> =
                        if !call.machine_arguments.is_empty() {
                            call.machine_arguments.to_vec()
                        } else if call.callee.is_valid()
                            && let ExpressionNode::Name {
                                application: Some(application),
                                ..
                            } = self.context.syntax.expressions.expression(call.callee)
                        {
                            application.arguments.to_vec()
                        } else {
                            Vec::new()
                        };
                    for static_arg in &static_args {
                        let expected_ty = callee_sig_info
                            .as_ref()
                            .and_then(|(params, _)| params.get(arguments.len()).copied());
                        let lowered_val =
                            self.lower_runtime_value_static_arg(static_arg, expected_ty, source)?;
                        call_arg_texts.push(self.static_argument_display_name(static_arg));
                        arguments.push(lowered_val);
                    }
                }
                if let CallTarget::Boundary { boundary, .. } = callee
                    && let Some(sig_handle) = self
                        .context
                        .lowered_requirements
                        .iter()
                        .find(|row| row.boundary == boundary)
                        .map(|row| row.requirement.signature)
                {
                    let state_sig = self.context.syntax.items.state_signature(sig_handle);
                    let target_tparams = self
                        .context
                        .syntax
                        .items
                        .type_parameters(state_sig.type_parameters);
                    let static_args: Vec<syntax_trees::expression::StaticMachineArgument> =
                        if !call.machine_arguments.is_empty() {
                            call.machine_arguments.to_vec()
                        } else if call.callee.is_valid()
                            && let ExpressionNode::Name {
                                application: Some(application),
                                ..
                            } = self.context.syntax.expressions.expression(call.callee)
                        {
                            application.arguments.to_vec()
                        } else {
                            Vec::new()
                        };
                    for (tp_index, tparam) in target_tparams.iter().enumerate() {
                        if !matches!(
                            tparam.kind,
                            syntax_trees::item::TypeParameterKind::Value { .. }
                        ) {
                            continue;
                        }
                        let expected_ty = callee_sig_info
                            .as_ref()
                            .and_then(|(params, _)| params.get(arguments.len()).copied());
                        let Some(static_arg) = static_args.get(tp_index) else {
                            return Err(refuse(
                                self.machine_id,
                                Construct::Machine,
                                Unserved::Call("missing runtime value generic argument at call"),
                            ));
                        };
                        let lowered_val =
                            self.lower_runtime_value_static_arg(static_arg, expected_ty, source)?;
                        call_arg_texts.push(self.static_argument_display_name(static_arg));
                        arguments.push(lowered_val);
                    }
                }
                let mut proof_arguments: Vec<crate::body::ProofSupply> = Vec::new();
                if let CallTarget::Machine(target_id) = callee
                    && let Some(target_plan) = self
                        .context
                        .machine_plans
                        .iter()
                        .find(|plan| plan.machine_id == target_id)
                    && let Some(target_decl) = self.context.machine_decl(target_plan.source)
                {
                    let target_tparams = self
                        .context
                        .syntax
                        .items
                        .type_parameters(target_decl.type_parameters);
                    let static_args: Vec<syntax_trees::expression::StaticMachineArgument> =
                        if !call.machine_arguments.is_empty() {
                            call.machine_arguments.to_vec()
                        } else if call.callee.is_valid()
                            && let ExpressionNode::Name {
                                application: Some(application),
                                ..
                            } = self.context.syntax.expressions.expression(call.callee)
                        {
                            application.arguments.to_vec()
                        } else {
                            Vec::new()
                        };
                    for (tp_index, tparam) in target_tparams.iter().enumerate() {
                        if !matches!(
                            tparam.kind,
                            syntax_trees::item::TypeParameterKind::Value { .. }
                        ) {
                            continue;
                        }
                        let Some(static_arg) = static_args.get(tp_index) else {
                            return Err(refuse(
                                self.machine_id,
                                Construct::Machine,
                                Unserved::Call("missing runtime value generic argument at call"),
                            ));
                        };
                        if super::contracts::is_theorem_type_parameter(self.context, tparam) {
                            let proof_source = self.resolve_theorem_static_arg(static_arg)?;
                            proof_arguments.push(crate::body::ProofSupply {
                                source: proof_source,
                                instantiation: Vec::new(),
                            });
                            continue;
                        }
                        let expected_ty = callee_sig_info
                            .as_ref()
                            .and_then(|(params, _)| params.get(arguments.len()).copied());
                        let lowered_val =
                            self.lower_runtime_value_static_arg(static_arg, expected_ty, source)?;
                        call_arg_texts.push(self.static_argument_display_name(static_arg));
                        arguments.push(lowered_val);
                    }
                }
                if matches!(callee, CallTarget::Boundary { .. }) {
                    let name = if call.callee.is_valid() {
                        self.context
                            .syntax
                            .expressions
                            .expression(call.callee)
                            .display_name(self.context.syntax)
                    } else {
                        target_name.clone()
                    };
                    self.names.push_callee(call_span, &name);
                }
                if !call_arg_texts.is_empty() {
                    self.names.push_call(call_span, &call_arg_texts);
                }
                if let CallTarget::Machine(target) = callee
                    && self
                        .context
                        .indexed
                        .theorems
                        .iter()
                        .any(|row| row.0 == target)
                {
                    return Ok(Expression {
                        call_context: None,
                        kind: ExpressionKind::TheoremApplication {
                            source: terminal_psi::TheoremSource::Named(target),
                            arguments,
                            fields: Vec::new(),
                            sums: Vec::new(),
                            instantiation: Vec::new(),
                        },
                        result: None,
                        source,
                    });
                }
                let mut expression = Expression {
                    call_context: None,
                    kind: ExpressionKind::Call {
                        callee,
                        required_contract: None,
                        static_reach_binding: None,
                        static_reach_arguments: Vec::new(),
                        forwarded_binders: Vec::new(),
                        proof_arguments,
                        arguments,
                        designated: None,
                    },
                    result: callee_result_type.or(result_type),
                    source,
                };
                crate::lower::operational::retain(
                    &mut expression,
                    call.operational_acknowledgement,
                    suspension_position,
                );
                Ok(expression)
            }
            ExpressionNode::StructLiteral(literal) => {
                let Some(ValueType::Record(record_id, _, _)) = result_type else {
                    return Err(refuse(
                        self.machine_id,
                        Construct::Machine,
                        Unserved::Expression("struct literal missing Record result type"),
                    ));
                };
                let metadata = self
                    .context
                    .record_metadata_for(record_id)
                    .ok_or_else(|| {
                        refuse(
                            self.machine_id,
                            Construct::Machine,
                            Unserved::Expression("missing metadata for RecordType"),
                        )
                    })?
                    .clone();
                let literal_fields = self
                    .context
                    .syntax
                    .expressions
                    .struct_fields(literal.fields)
                    .to_vec();

                if !metadata.case_names.is_empty() {
                    // Sum case construction: `Choice::B { v: 10 }`
                    let ctor_name = literal.constructor_name.as_str(self.context.syntax);
                    let symbol = self
                        .context
                        .effective_expression_symbol(self.active_spec, handle);
                    let case_index = self
                        .context
                        .case_index(record_id, symbol, ctor_name)
                        .ok_or_else(|| {
                            refuse(
                                self.machine_id,
                                Construct::Machine,
                                Unserved::Expression("unknown sum case in struct literal"),
                            )
                        })?;
                    let case_field_types: Vec<Option<ValueType>> = self
                        .context
                        .records
                        .get(record_id)
                        .and_then(|rec| match &rec.shape {
                            StorageShape::Sum(cases) => cases.get(case_index),
                            _ => None,
                        })
                        .map(|case_ty| {
                            case_ty
                                .fields
                                .iter()
                                .map(|field| Some(field.value_type))
                                .collect()
                        })
                        .unwrap_or_default();
                    let erased = self.record_witnesses(
                        record_id,
                        Some(case_index),
                        destination,
                        Some(&literal_fields),
                        source,
                    )?;
                    let payload_names = &metadata.case_field_names[case_index];
                    let mut fields = Vec::with_capacity(literal_fields.len());
                    for (ordinal, field) in literal_fields.iter().enumerate() {
                        let field_name = field.name.as_str(self.context.syntax);
                        if self.is_erased_field(record_id, Some(case_index), field_name) {
                            continue;
                        }
                        let field_index = payload_names
                            .iter()
                            .position(|name| name == field_name)
                            .or_else(|| erased.is_empty().then_some(ordinal))
                            .ok_or_else(|| {
                                refuse(
                                    self.machine_id,
                                    Construct::Machine,
                                    Unserved::Expression("unknown field in erased constructor"),
                                )
                            })?;
                        let mut value = self.lower_expression(field.value)?;
                        if let Some(Some(expected_ty)) = case_field_types.get(field_index)
                            && !self.coerce_reference_field_value(&mut value, *expected_ty, source)
                            && value.result != Some(*expected_ty)
                        {
                            self.coerce_literal_expression(field.value, &mut value, *expected_ty);
                        }
                        fields.push((field_index, value));
                    }
                    let authored_count = fields.len();
                    let has_omissions = authored_count < case_field_types.len();
                    let mutable_omission = if literal.zero_omitted_fields && has_omissions {
                        for (field_index, expected) in case_field_types.iter().enumerate() {
                            if fields.iter().any(|(present, _)| *present == field_index) {
                                continue;
                            }
                            if let Some(expected_ty) = *expected
                                && self.type_has_zero_representation(expected_ty)
                            {
                                fields.push((
                                    field_index,
                                    self.zero_default_expression(expected_ty, source),
                                ));
                            }
                        }
                        Some(authored_count)
                    } else {
                        None
                    };
                    Ok(Expression {
                        call_context: None,
                        kind: ExpressionKind::Case {
                            mutable_omission,
                            case: case_index,
                            fields,
                            erased,
                        },
                        result: result_type,
                        source,
                    })
                } else {
                    // Record construction: `Point { x: 1, y: 2 }` or nominal trait record
                    // construction: `Increment { apply: next }`.
                    let erased = self.record_witnesses(
                        record_id,
                        None,
                        destination,
                        Some(&literal_fields),
                        source,
                    )?;
                    let target_trait_name = self
                        .context
                        .trait_name_for_record(record_id)
                        .map(str::to_owned);
                    let record_field_types: Vec<Option<ValueType>> = self
                        .context
                        .records
                        .get(record_id)
                        .map(|rec| {
                            rec.fields()
                                .iter()
                                .map(|field| Some(field.value_type))
                                .collect()
                        })
                        .unwrap_or_default();
                    let mut fields = Vec::with_capacity(literal_fields.len());
                    for (ordinal, field) in literal_fields.iter().enumerate() {
                        let field_name = field.name.as_str(self.context.syntax);
                        if self.is_erased_field(record_id, None, field_name) {
                            continue;
                        }
                        let field_index = metadata
                            .field_names
                            .iter()
                            .position(|name| name == field_name)
                            .or_else(|| erased.is_empty().then_some(ordinal))
                            .ok_or_else(|| {
                                refuse(
                                    self.machine_id,
                                    Construct::Machine,
                                    Unserved::Expression("unknown field in erased constructor"),
                                )
                            })?;
                        // Fail-closed nominal trait check: a callable field projected from
                        // another nominal trait (`Other { apply: source.apply }`) must not be
                        // rebound to a different trait, and a named machine must satisfy the
                        // target trait requirement.
                        if let Some(ref target_trait) = target_trait_name {
                            match self.context.syntax.expressions.expression(field.value) {
                                ExpressionNode::Member(member) => {
                                    let recv_expr = self.lower_expression(member.receiver)?;
                                    let recv_base = match recv_expr.kind {
                                        ExpressionKind::Borrow { place, .. } => *place,
                                        _ => recv_expr,
                                    };
                                    if let Some(ValueType::Record(src_rec_id, _, _)) =
                                        recv_base.result
                                        && let Some(src_trait) =
                                            self.context.trait_name_for_record(src_rec_id)
                                        && src_trait != target_trait
                                    {
                                        return Err(crate::reject(
                                            self.machine_id,
                                            self.origin_for_expression(field.value),
                                            format!(
                                                "cannot rebind nominal trait callable to another trait: this value has the machine contract `{src_trait}::{field_name}` but the field it initializes requires `{target_trait}::{field_name}`"
                                            ),
                                        ));
                                    }
                                }
                                ExpressionNode::Name { .. } => {
                                    let target_machine = self
                                        .context
                                        .effective_expression_symbol(self.active_spec, field.value)
                                        .and_then(|selected| {
                                            self.context.selected_machine_id(selected)
                                        });
                                    if let Some(target_machine_id) = target_machine
                                        && let Some(target_plan) = self
                                            .context
                                            .machine_plans
                                            .iter()
                                            .find(|p| p.machine_id == target_machine_id)
                                        && let Some(target_decl) =
                                            self.context.machine_decl(target_plan.source)
                                    {
                                        let satisfies_target = self
                                            .context
                                            .syntax
                                            .items
                                            .satisfies_clauses(target_decl.satisfies)
                                            .iter()
                                            .any(|clause| {
                                                clause.trait_name.as_str(self.context.syntax)
                                                    == target_trait
                                                    && clause.requirement.as_ref().is_none_or(
                                                        |req| {
                                                            req.as_str(self.context.syntax)
                                                                == field_name
                                                        },
                                                    )
                                            });
                                        if !satisfies_target {
                                            return Err(refuse(
                                                self.machine_id,
                                                Construct::Machine,
                                                Unserved::Expression(
                                                    "machine does not satisfy target trait requirement",
                                                ),
                                            ));
                                        }
                                    }
                                }
                                _ => {}
                            }
                        }
                        let mut value = self.lower_expression(field.value)?;
                        let target_dest = if literal.application_type.is_valid() {
                            literal.application_type
                        } else {
                            destination
                        };
                        self.check_record_field_lifetime(
                            record_id,
                            target_dest,
                            field_name,
                            &value,
                        )?;
                        if let Some(Some(expected_ty)) = record_field_types.get(field_index)
                            && !self.coerce_reference_field_value(&mut value, *expected_ty, source)
                            && value.result != Some(*expected_ty)
                        {
                            self.coerce_literal_expression(field.value, &mut value, *expected_ty);
                        }
                        fields.push((field_index, value));
                    }
                    let authored_count = fields.len();
                    let has_omissions = authored_count < record_field_types.len();
                    let mutable_omission = if literal.zero_omitted_fields && has_omissions {
                        for (field_index, expected) in record_field_types.iter().enumerate() {
                            if fields.iter().any(|(present, _)| *present == field_index) {
                                continue;
                            }
                            if let Some(expected_ty) = *expected
                                && self.type_has_zero_representation(expected_ty)
                            {
                                fields.push((
                                    field_index,
                                    self.zero_default_expression(expected_ty, source),
                                ));
                            }
                        }
                        Some(authored_count)
                    } else {
                        None
                    };
                    let package_witnesses =
                        self.package_arguments(record_id, &mut fields, source)?;
                    Ok(Expression {
                        call_context: None,
                        kind: ExpressionKind::Record {
                            mutable_omission,
                            package_witnesses,
                            fields,
                            erased,
                        },
                        result: result_type,
                        source,
                    })
                }
            }
            ExpressionNode::Member(member) => {
                if let Some(ValueType::Scalar(ScalarType::Callable(contract), _)) =
                    result_type.or(expected)
                    && let Some(symbol) = self
                        .context
                        .effective_expression_symbol(self.active_spec, handle)
                    && let Some(target) = self.context.selected_machine_id(symbol)
                {
                    let descriptor = self.context.intern_machine_descriptor(
                        target,
                        contract,
                        member.member.as_str(self.context.syntax).to_owned(),
                        None,
                    );
                    return Ok(Expression {
                        call_context: None,
                        kind: ExpressionKind::MachineValue {
                            contract,
                            descriptor,
                        },
                        result: Some(ValueType::plain(ScalarType::Callable(contract))),
                        source,
                    });
                }
                if let Some(folded_query) =
                    self.try_fold_integer_query_member(&member, result_type, source)?
                {
                    return Ok(folded_query);
                }
                if let ExpressionNode::Name { members, .. } =
                    self.context.syntax.expressions.expression(member.receiver)
                    && let [recv_ident] = self
                        .context
                        .syntax
                        .expressions
                        .identifier_path_members(*members)
                {
                    let recv_name = recv_ident.as_str(self.context.syntax);
                    let member_name = member.member.as_str(self.context.syntax);
                    let param_names = self.effective_type_parameter_names();
                    if let Some(ordinal) = param_names.iter().position(|&n| n == recv_name)
                        && let Some(&raw_arg) = self.spec_type_args.get(ordinal)
                        && let Some(const_id) =
                            prepared_source::side_table::decode_spec_const_value(raw_arg)
                        && let Some(field_val) = self
                            .context
                            .prepared
                            .const_record_field(const_id, member_name)
                        && let Some(expr) =
                            self.lower_prepared_const(field_val, result_type, source)?
                    {
                        return Ok(expr);
                    }
                }
                let raw_base = self.lower_expression(member.receiver)?;
                let base = match raw_base.kind {
                    ExpressionKind::Borrow { place, .. } => *place,
                    _ => raw_base,
                };
                let Some(ValueType::Record(raw_record_id, _, _)) = base.result else {
                    return Err(refuse(
                        self.machine_id,
                        Construct::Machine,
                        Unserved::Expression("member access on non-record receiver"),
                    ));
                };
                let (base, record_id) = self.project_record(base, raw_record_id);
                let member_name = member.member.as_str(self.context.syntax).to_owned();
                if let Some(record_row) = self.context.records.get(record_id)
                    && matches!(
                        record_row.shape,
                        StorageShape::FixedArray { .. }
                            | StorageShape::ElementView { .. }
                            | StorageShape::ByteSequence(_)
                    )
                    && let Some(measure) =
                        crate::declaration_selection::CollectionMeasure::from_authored_spelling(
                            if member_name == "len" {
                                "length"
                            } else {
                                member_name.as_str()
                            },
                        )
                {
                    let len_type = result_type.unwrap_or_else(|| {
                        ValueType::plain(ScalarType::Integer(
                            IntegerType::new(IntegerSign::Unsigned, 64).expect("u64"),
                        ))
                    });
                    return Ok(Expression {
                        call_context: None,
                        kind: ExpressionKind::CollectionMeasure {
                            base: Box::new(base),
                            measure,
                        },
                        result: Some(len_type),
                        source,
                    });
                }

                let metadata = self.context.record_metadata_for(record_id).ok_or_else(|| {
                    refuse(
                        self.machine_id,
                        Construct::Machine,
                        Unserved::Expression("missing record metadata for member access"),
                    )
                })?;

                // Sum variant payload projection (`SavedSubject.field` with `case_variant`).
                if member.case_variant.is_some()
                    || (metadata.field_names.is_empty() && !metadata.case_names.is_empty())
                {
                    let case_index = if let Some(variant_ident) = &member.case_variant {
                        let raw_variant = variant_ident.as_str(self.context.syntax);
                        self.context
                            .case_index(record_id, None, raw_variant)
                            .ok_or_else(|| {
                                refuse(
                                    self.machine_id,
                                    Construct::Machine,
                                    Unserved::Expression(
                                        "unknown sum case_variant on member access",
                                    ),
                                )
                            })?
                    } else if let ExpressionNode::SavedSubject(saved) =
                        self.context.syntax.expressions.expression(member.receiver)
                        && saved.pattern_head.is_valid()
                    {
                        self.resolve_case_index(record_id, saved.pattern_head)?
                    } else if let Some(active_case) = self.active_dispatch_case
                        && metadata
                            .case_field_names
                            .get(active_case)
                            .is_some_and(|fields| fields.iter().any(|name| name == &member_name))
                    {
                        active_case
                    } else {
                        metadata
                            .case_field_names
                            .iter()
                            .position(|fields| fields.iter().any(|name| name == &member_name))
                            .ok_or_else(|| {
                                refuse(
                                    self.machine_id,
                                    Construct::Machine,
                                    Unserved::Expression(
                                        "unknown sum payload field on member access",
                                    ),
                                )
                            })?
                    };
                    let field_index = if let Some(position) = member.position {
                        position as usize
                    } else {
                        metadata
                            .case_field_names
                            .get(case_index)
                            .and_then(|fields| fields.iter().position(|name| name == &member_name))
                            .ok_or_else(|| {
                                refuse(
                                    self.machine_id,
                                    Construct::Machine,
                                    Unserved::Expression("unknown payload field name on sum case"),
                                )
                            })?
                    };
                    let effective_result = self
                        .context
                        .records
                        .get(record_id)
                        .and_then(|record| match &record.shape {
                            StorageShape::Sum(cases) => cases.get(case_index),
                            _ => None,
                        })
                        .and_then(|case_type| case_type.fields.get(field_index))
                        .map(|field| field.value_type)
                        .or(result_type);
                    return Ok(Expression {
                        call_context: None,
                        kind: ExpressionKind::Payload {
                            base: Box::new(base),
                            case: case_index,
                            field: field_index,
                        },
                        result: effective_result,
                        source,
                    });
                }

                let field_index = if let Some(position) = member.position {
                    position as usize
                } else {
                    metadata
                        .field_names
                        .iter()
                        .position(|name| name == &member_name)
                        .ok_or_else(|| {
                            refuse(
                                self.machine_id,
                                Construct::Machine,
                                Unserved::Expression("unknown field name on record"),
                            )
                        })?
                };
                let effective_result = self
                    .context
                    .records
                    .get(record_id)
                    .and_then(|record| record.fields().get(field_index))
                    .map(|field| field.value_type)
                    .map(|stored| self.opened_field(record_id, &base, stored, source))
                    .transpose()?
                    .or(result_type);
                Ok(Expression {
                    call_context: None,
                    kind: ExpressionKind::Field {
                        base: Box::new(base),
                        field: field_index,
                    },
                    result: effective_result,
                    source,
                })
            }
            ExpressionNode::Borrow(borrow) => {
                let mut place = self.lower_expression(borrow.target)?;
                if matches!(
                    place.kind,
                    ExpressionKind::CollectionSubslice { .. }
                        | ExpressionKind::CollectionView { .. }
                ) {
                    let structural_access = match borrow.access {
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
                    let view = match &mut place {
                        Expression {
                            kind: ExpressionKind::CollectionSubslice { base, .. },
                            ..
                        } => base.as_mut(),
                        whole => whole,
                    };
                    if let ExpressionKind::CollectionView {
                        base,
                        access,
                        element,
                        ..
                    } = &mut view.kind
                    {
                        if borrow.access != language_core::ReferenceAccess::Shared
                            && matches!(base.kind, ExpressionKind::OwnedTemporary { .. })
                        {
                            return Err(crate::reject(
                                self.machine_id,
                                source,
                                "an exclusive slice requires writable backing storage",
                            ));
                        }
                        *access = borrow.access;
                        let view_rec = self.context.intern_collection_view_record(
                            *element,
                            crate::body::Qualification::NONE,
                            structural_access,
                        );
                        view.result = Some(ValueType::record(view_rec));
                        place.result = view.result;
                    } else if let Some(ty) = result_type {
                        place.result = Some(ty);
                    }
                    if borrow.access != language_core::ReferenceAccess::Shared {
                        let place_result = place.result;
                        return Ok(Expression {
                            call_context: None,
                            kind: ExpressionKind::Borrow {
                                access: borrow.access,
                                place: Box::new(place),
                                home: None,
                                window: None,
                            },
                            result: place_result,
                            source,
                        });
                    }
                    return Ok(place);
                }
                if borrow.access == language_core::ReferenceAccess::Shared {
                    place = self.shared_borrow_place(borrow.target, place);
                }
                let place_result = place.result;
                let home = if matches!(place.kind, ExpressionKind::Slot(_))
                    && let Some(ValueType::Scalar(scalar, qualification)) = place_result
                {
                    Some(self.context.scalar_home_identity(scalar, qualification))
                } else {
                    None
                };
                Ok(Expression {
                    call_context: None,
                    kind: ExpressionKind::Borrow {
                        access: borrow.access,
                        place: Box::new(place),
                        home,
                        window: None,
                    },
                    result: place_result
                        .filter(|ty| !ty.qualification().domains.is_empty())
                        .or(result_type)
                        .or(place_result),
                    source,
                })
            }
            ExpressionNode::Block(block) => {
                let prev_block_floor = self.block_floor.replace(self.scope.slot_count());
                let block_result = (|| -> Checked<Expression> {
                    let block_stmt_handles: Vec<StatementHandle> = self
                        .context
                        .syntax
                        .statements
                        .block_statements(block.statements)
                        .to_vec();
                    let mut block_statements = Vec::with_capacity(block_stmt_handles.len());
                    let mut diverged = false;
                    for stmt_handle in block_stmt_handles {
                        if diverged {
                            return Err(refuse(
                                self.machine_id,
                                Construct::Machine,
                                Unserved::Statement(
                                    "unreachable trailing statement after diverging crash or transition in block",
                                ),
                            ));
                        }
                        let before_len = block_statements.len();
                        self.lower_statement(stmt_handle, false, &mut block_statements)?;
                        if block_statements[before_len..].iter().any(|stmt| {
                            matches!(
                                stmt,
                                Statement::Arm {
                                    guard: ArmGuard::Always,
                                    ..
                                }
                            )
                        }) {
                            diverged = true;
                        }
                    }
                    let value = if block.tail.is_valid() {
                        if diverged {
                            return Err(refuse(
                                self.machine_id,
                                Construct::Machine,
                                Unserved::Statement(
                                    "unreachable trailing value after diverging crash or transition in block",
                                ),
                            ));
                        }
                        Some(Box::new(self.lower_expression(block.tail)?))
                    } else {
                        None
                    };
                    let effective_result = value
                        .as_deref()
                        .and_then(|tail| self.normal_result(block.tail, tail))
                        .or(result_type);
                    Ok(Expression {
                        call_context: None,
                        kind: ExpressionKind::Block {
                            statements: block_statements,
                            value,
                        },
                        result: effective_result,
                        source,
                    })
                })();
                self.block_floor = prev_block_floor;
                block_result
            }
            ExpressionNode::Membership(membership) => {
                let members = self
                    .context
                    .syntax
                    .expressions
                    .identifier_path_members(membership.domain);
                self.lower_membership(
                    self.context
                        .effective_expression_symbol(self.active_spec, handle),
                    membership.value,
                    members,
                    !membership.domain_arguments.is_empty(),
                    source,
                )
            }
            _ => Err(refuse(
                self.machine_id,
                Construct::Machine,
                Unserved::Expression("expression variant not yet lowered on side-table path"),
            )),
        }
    }

    // Written expressions and proof facts own their paths in different arenas.
    // Once resolved, the subject and predicate have identical executable semantics.
    fn lower_membership(
        &mut self,
        symbol: Option<symbol_resolved_trees::side_table::SymbolId>,
        value: ExpressionHandle,
        members: &[syntax_trees::identifier::Identifier],
        has_arguments: bool,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        if has_arguments {
            return Err(refuse(
                self.machine_id,
                Construct::Machine,
                Unserved::Expression("unresolved membership arguments"),
            ));
        }
        let syntax = self.context.syntax;
        let subject = self.lower_expression(value)?;
        let path = members
            .iter()
            .map(|member| member.as_str(syntax))
            .collect::<Vec<_>>()
            .join("::");
        if let Some(ValueType::Record(record, _, _)) = subject.result {
            let target_record = match self.context.records.get(record).map(|entry| &entry.shape) {
                Some(StorageShape::Reference { referent, .. }) => *referent,
                _ => record,
            };
            if let Some(case) = self.context.case_index(target_record, symbol, &path) {
                let (projected_subject, _) = self.project_record(subject, record);
                return Ok(Expression {
                    call_context: None,
                    kind: ExpressionKind::IsCase {
                        subject: Box::new(projected_subject),
                        case,
                    },
                    result: Some(ValueType::plain(ScalarType::Boolean)),
                    source,
                });
            }
        }
        if let Some(predicate) = self.lower_domain_membership_predicate(subject, &path, source)? {
            return Ok(predicate);
        }
        if self.context.is_declared_domain_name(&path) {
            // Built-in arithmetic policies impose no value predicate.
            return Ok(Expression {
                call_context: None,
                kind: ExpressionKind::Boolean(true),
                result: Some(ValueType::plain(ScalarType::Boolean)),
                source,
            });
        }
        Err(refuse(
            self.machine_id,
            Construct::Machine,
            Unserved::Expression("unknown sum case or domain in membership expression"),
        ))
    }

    fn lower_domain_membership_predicate(
        &mut self,
        subject: Expression,
        domain_name: &str,
        source: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        let Some(domain_def) = self.context.domain_definition_by_name(domain_name) else {
            return Ok(None);
        };
        if let Some(access_policy) = domain_def.access_policy.as_deref()
            && !self.access_policy_is_unrestricted(access_policy)
        {
            return Err(crate::reject(
                self.machine_id,
                source,
                "this executable membership test requires retained authorized provenance: the tested operand has no retained issuance on at least one incoming path",
            ));
        }
        let syntax = self.context.syntax;
        let domain_facts = syntax.items.proof_facts(domain_def.facts);
        if domain_facts.is_empty() {
            if domain_def.access_policy.is_none() {
                return Err(refuse(
                    self.machine_id,
                    Construct::Machine,
                    Unserved::Expression("nominal domain membership without lowered carrier facts"),
                ));
            }
            return Ok(Some(Expression {
                call_context: None,
                kind: ExpressionKind::Boolean(true),
                result: Some(ValueType::plain(ScalarType::Boolean)),
                source,
            }));
        }
        let name = domain_def.name.as_str(syntax);
        if self.active_domains.contains(&name) || self.active_domains.len() >= 64 {
            return Err(refuse(
                self.machine_id,
                Construct::Machine,
                Unserved::Expression("recursive or excessive domain membership expansion"),
            ));
        }
        self.active_domains.push(name);
        let previous_self = self.self_substitution.replace(subject);
        let predicate = domain_facts.iter().try_fold(None, |combined, fact| {
            let predicate = match fact {
                syntax_trees::item::ProofFact::Expression(expression) => {
                    self.lower_expression(*expression)?
                }
                syntax_trees::item::ProofFact::Membership(inner) => self.lower_membership(
                    syntax
                        .items
                        .identifier_path_members(inner.domain)
                        .last()
                        .and_then(|member| self.context.proof_symbol(member.source_span())),
                    inner.value,
                    syntax.items.identifier_path_members(inner.domain),
                    !inner.domain_arguments.is_empty(),
                    source,
                )?,
            };
            Ok(conjoin_optional_expr(combined, Some(predicate), source))
        });
        self.self_substitution = previous_self;
        self.active_domains.pop();
        predicate
    }

    // Preserve the callee's declared result for termination checking. An
    // expression coerced from an empty type supplies no value to a block or join.
    fn normal_result(&self, handle: ExpressionHandle, value: &Expression) -> Option<ValueType> {
        let result = value.result?;
        let coercion = self
            .context
            .dense_index
            .expression_slot(handle)
            .and_then(|slot| self.context.typed.coercion_for_expression(slot));
        match coercion.map(|entry| entry.kind) {
            Some(typed_trees::side_table::CoercionKind::NeverToExpected) => None,
            _ => Some(result),
        }
    }

    fn lower_match_arm(
        &mut self,
        handle: ExpressionHandle,
        inferred_result: &mut Option<ValueType>,
    ) -> Checked<Expression> {
        let value = self.lower_expression(handle)?;
        if inferred_result.is_none() {
            *inferred_result = self.normal_result(handle, &value);
        }
        Ok(value)
    }

    fn complementary_boolean_patterns(&self, first: MatchPattern, second: MatchPattern) -> bool {
        let (MatchPattern::Value(first), MatchPattern::Value(second)) = (first, second) else {
            return false;
        };
        let expressions = &self.context.syntax.expressions;
        matches!(
            (
                expressions.expression(first),
                expressions.expression(second)
            ),
            (
                ExpressionNode::Boolean(true),
                ExpressionNode::Boolean(false)
            ) | (
                ExpressionNode::Boolean(false),
                ExpressionNode::Boolean(true)
            )
        )
    }

    fn lower_match_expression(
        &mut self,
        match_expr: syntax_trees::expression::TableMatchExpression,
        result_type: Option<ValueType>,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        let capture_handles: Vec<Handle<MatchSubjectCapture>> = self
            .context
            .syntax
            .expressions
            .match_captures(match_expr)
            .to_vec();
        let arm_rows = self
            .context
            .syntax
            .expressions
            .match_arms(match_expr.arms)
            .to_vec();

        let saved_subjects_checkpoint = self.saved_subjects.len();
        let mut lowered_subjects = Vec::with_capacity(capture_handles.len());
        for capture_handle in &capture_handles {
            let subject_handle = self
                .context
                .syntax
                .expressions
                .match_subject(*capture_handle)
                .subject;
            let operand = MatchOperand {
                capture: arena::Handle::from_parts(
                    capture_handle.arena_index(),
                    capture_handle.generation(),
                ),
                value: self.lower_expression(subject_handle)?,
            };
            self.saved_subjects
                .push((*capture_handle, saved_match_subject(&operand)));
            lowered_subjects.push(operand);
        }

        let mut arms = Vec::new();
        let mut default = None;
        let mut inferred_result: Option<ValueType> = None;

        if lowered_subjects.is_empty() {
            // Subjectless match: `{ cond1 -> v1, cond2 -> v2, _ -> fallback }`
            for arm in &arm_rows {
                let arm_value = self.lower_match_arm(arm.value, &mut inferred_result)?;
                if arm.guard.is_valid() {
                    let guard_expr = self.lower_expression(arm.guard)?;
                    arms.push((Selector::Guard(guard_expr), arm_value));
                } else {
                    default = Some(Box::new(arm_value));
                }
            }
        } else if let [operand] = lowered_subjects.as_slice() {
            let subject_expr = saved_match_subject(operand);
            let sum_record_id = match subject_expr.result {
                Some(ValueType::Record(record_id, _, _))
                    if self
                        .context
                        .record_metadata_for(record_id)
                        .is_some_and(|meta| !meta.case_names.is_empty()) =>
                {
                    Some(record_id)
                }
                _ => None,
            };
            let mut named_domain_excluded = false;
            let mut written_cases = Vec::new();

            // The first literal's failure establishes its complement without
            // reasoning about the arithmetic that produced the saved Boolean.
            let expressions = &self.context.syntax.expressions;
            let exhaustive_bool_pair = if let [first, second] = arm_rows.as_slice()
                && !first.guard.is_valid()
                && !second.guard.is_valid()
                && subject_expr.result == Some(ValueType::plain(ScalarType::Boolean))
                && let [first_pattern] = expressions.match_patterns(first.patterns)
                && let [second_pattern] = expressions.match_patterns(second.patterns)
            {
                self.complementary_boolean_patterns(*first_pattern, *second_pattern)
            } else {
                false
            };
            for (arm_index, arm) in arm_rows.iter().enumerate() {
                let arm_origin = SourceOrigin::of(arm.source_span);
                let first_pattern = self
                    .context
                    .syntax
                    .expressions
                    .match_patterns(arm.patterns)
                    .first()
                    .copied();
                match first_pattern {
                    None | Some(MatchPattern::Wildcard) => {
                        let arm_value = self.lower_match_arm(arm.value, &mut inferred_result)?;
                        if arm.guard.is_valid() {
                            let guard_expr = self.lower_expression(arm.guard)?;
                            arms.push((Selector::Guard(guard_expr), arm_value));
                        } else {
                            default = Some(Box::new(arm_value));
                        }
                    }
                    Some(MatchPattern::Value(pattern_expr)) => {
                        if let Some(record_id) = sum_record_id {
                            let case_index = self.resolve_case_index(record_id, pattern_expr)?;
                            if !self.spec_type_args.is_empty() {
                                written_cases.push(case_index);
                            }
                            match self.sum_case_exclusion(record_id, &operand.value, case_index) {
                                SumCaseExclusion::DefaultDomain => continue,
                                SumCaseExclusion::NamedDomain => {
                                    named_domain_excluded = true;
                                    continue;
                                }
                                SumCaseExclusion::Live => {}
                            }
                            let prev_active_case = self.active_dispatch_case.replace(case_index);
                            let arm_result =
                                (|| -> Checked<(Option<Box<Expression>>, Expression)> {
                                    let arm_value =
                                        self.lower_match_arm(arm.value, &mut inferred_result)?;
                                    let condition = if arm.guard.is_valid() {
                                        Some(Box::new(self.lower_expression(arm.guard)?))
                                    } else {
                                        None
                                    };
                                    Ok((condition, arm_value))
                                })();
                            self.active_dispatch_case = prev_active_case;
                            let (condition, arm_value) = arm_result?;
                            arms.push((
                                Selector::Case(CaseSelector {
                                    case: case_index,
                                    condition,
                                }),
                                arm_value,
                            ));
                        } else if let syntax_trees::expression::ExpressionNode::Name {
                            members, ..
                        } = *self.context.syntax.expressions.expression(pattern_expr)
                            && let Some(domain_name) = self
                                .context
                                .syntax
                                .expressions
                                .identifier_path_members(members)
                                .last()
                                .map(|ident| ident.as_str(self.context.syntax).to_owned())
                            && let Some(domain_pred) = self.lower_domain_membership_predicate(
                                subject_expr.clone(),
                                &domain_name,
                                arm_origin,
                            )?
                        {
                            let selector_guard = if arm.guard.is_valid() {
                                let guard_expr = self.lower_expression(arm.guard)?;
                                Expression {
                                    call_context: None,
                                    kind: ExpressionKind::ShortCircuit {
                                        conjunction: true,
                                        left: Box::new(domain_pred),
                                        right: Box::new(guard_expr),
                                    },
                                    result: Some(ValueType::plain(ScalarType::Boolean)),
                                    source: arm_origin,
                                }
                            } else {
                                domain_pred
                            };
                            let arm_value =
                                self.lower_match_arm(arm.value, &mut inferred_result)?;
                            arms.push((Selector::Guard(selector_guard), arm_value));
                        } else {
                            let arm_value =
                                self.lower_match_arm(arm.value, &mut inferred_result)?;
                            let pattern_val = self.lower_expression(pattern_expr)?;
                            if arm.guard.is_valid() {
                                let guard_expr = self.lower_expression(arm.guard)?;
                                let eq_expr = Expression {
                                    call_context: None,
                                    kind: ExpressionKind::Strict {
                                        operation: Strict::Equal,
                                        policy: None,
                                        left: Box::new(subject_expr.clone()),
                                        right: Box::new(pattern_val),
                                    },
                                    result: Some(ValueType::plain(ScalarType::Boolean)),
                                    source: arm_origin,
                                };
                                let combined = Expression {
                                    call_context: None,
                                    kind: ExpressionKind::ShortCircuit {
                                        conjunction: true,
                                        left: Box::new(eq_expr),
                                        right: Box::new(guard_expr),
                                    },
                                    result: Some(ValueType::plain(ScalarType::Boolean)),
                                    source: arm_origin,
                                };
                                arms.push((Selector::Guard(combined), arm_value));
                            } else if exhaustive_bool_pair && arm_index == 1 {
                                default = Some(Box::new(arm_value));
                            } else {
                                arms.push((Selector::Value(pattern_val), arm_value));
                            }
                        }
                    }
                    Some(MatchPattern::Destructure(destructure))
                        if !destructure.head.is_valid()
                            && destructure.subject_binding.is_valid() =>
                    {
                        let saved_name_len = self.scope.name_slots.len();
                        let saved_sym_len = self.scope.symbol_slots.len();
                        let binding_stmt = self
                            .bind_irrefutable_subject(destructure.subject_binding, &subject_expr)?;
                        let lowered_arm = (|| -> Checked<(Option<Expression>, Expression)> {
                            let cond_after_pat =
                                self.combine_optional_guards(None, destructure.guard, arm_origin)?;
                            let final_cond = self.combine_optional_guards(
                                cond_after_pat,
                                arm.guard,
                                arm_origin,
                            )?;
                            let raw_arm_value =
                                self.lower_match_arm(arm.value, &mut inferred_result)?;
                            Ok((final_cond, raw_arm_value))
                        })();
                        self.scope.name_slots.truncate(saved_name_len);
                        self.scope.symbol_slots.truncate(saved_sym_len);
                        let (final_cond, raw_arm_value) = lowered_arm?;
                        let arm_value = if let Some(stmt) = binding_stmt {
                            let val_result = raw_arm_value.result;
                            Expression {
                                call_context: None,
                                kind: ExpressionKind::Block {
                                    statements: vec![stmt],
                                    value: Some(Box::new(raw_arm_value)),
                                },
                                result: val_result,
                                source: arm_origin,
                            }
                        } else {
                            raw_arm_value
                        };
                        if let Some(guard_expr) = final_cond {
                            arms.push((Selector::Guard(guard_expr), arm_value));
                        } else {
                            default = Some(Box::new(arm_value));
                        }
                    }
                    Some(MatchPattern::Destructure(destructure)) => {
                        if let Some(record_id) = sum_record_id {
                            let case_index =
                                self.resolve_case_index(record_id, destructure.head)?;
                            if !self.spec_type_args.is_empty() {
                                written_cases.push(case_index);
                            }
                            match self.sum_case_exclusion(record_id, &operand.value, case_index) {
                                SumCaseExclusion::DefaultDomain => continue,
                                SumCaseExclusion::NamedDomain => {
                                    named_domain_excluded = true;
                                    continue;
                                }
                                SumCaseExclusion::Live => {}
                            }
                            let saved_name_len = self.scope.name_slots.len();
                            let saved_sym_len = self.scope.symbol_slots.len();
                            let emit_bindings = self.destructure_arm_needs_explicit_bindings(
                                destructure,
                                arm.value,
                                arm.guard,
                            );
                            let (field_bindings, field_cond) = self.lower_destructure_fields(
                                record_id,
                                case_index,
                                &subject_expr,
                                destructure,
                                arm_origin,
                                emit_bindings,
                            )?;
                            let prev_active_case = self.active_dispatch_case.replace(case_index);
                            let lowered_arm = (|| -> Checked<(Option<Expression>, Expression)> {
                                let cond_after_pat = self.combine_optional_guards(
                                    field_cond,
                                    destructure.guard,
                                    arm_origin,
                                )?;
                                let final_cond = self.combine_optional_guards(
                                    cond_after_pat,
                                    arm.guard,
                                    arm_origin,
                                )?;
                                let raw_arm_value =
                                    self.lower_match_arm(arm.value, &mut inferred_result)?;
                                Ok((final_cond, raw_arm_value))
                            })();
                            self.active_dispatch_case = prev_active_case;
                            self.scope.name_slots.truncate(saved_name_len);
                            self.scope.symbol_slots.truncate(saved_sym_len);
                            let (final_cond, raw_arm_value) = lowered_arm?;
                            let arm_value = if field_bindings.is_empty() {
                                raw_arm_value
                            } else {
                                let val_result = raw_arm_value.result;
                                Expression {
                                    call_context: None,
                                    kind: ExpressionKind::Block {
                                        statements: field_bindings,
                                        value: Some(Box::new(raw_arm_value)),
                                    },
                                    result: val_result,
                                    source: arm_origin,
                                }
                            };
                            arms.push((
                                Selector::Case(CaseSelector {
                                    case: case_index,
                                    condition: final_cond.map(Box::new),
                                }),
                                arm_value,
                            ));
                        } else if let Some(ValueType::Record(record_id, _, _)) = subject_expr.result
                            && self
                                .context
                                .records
                                .get(record_id)
                                .is_some_and(|rec| matches!(rec.shape, StorageShape::Record(_)))
                        {
                            let saved_name_len = self.scope.name_slots.len();
                            let saved_sym_len = self.scope.symbol_slots.len();
                            let (field_bindings, field_cond) = self.lower_destructure_fields(
                                record_id,
                                0,
                                &subject_expr,
                                destructure,
                                arm_origin,
                                false,
                            )?;
                            let cond_after_pat = self.combine_optional_guards(
                                field_cond,
                                destructure.guard,
                                arm_origin,
                            )?;
                            let final_cond = self.combine_optional_guards(
                                cond_after_pat,
                                arm.guard,
                                arm_origin,
                            )?;
                            let raw_arm_value =
                                self.lower_match_arm(arm.value, &mut inferred_result)?;
                            self.scope.name_slots.truncate(saved_name_len);
                            self.scope.symbol_slots.truncate(saved_sym_len);
                            let arm_value = if field_bindings.is_empty() {
                                raw_arm_value
                            } else {
                                let val_result = raw_arm_value.result;
                                Expression {
                                    call_context: None,
                                    kind: ExpressionKind::Block {
                                        statements: field_bindings,
                                        value: Some(Box::new(raw_arm_value)),
                                    },
                                    result: val_result,
                                    source: arm_origin,
                                }
                            };
                            if let Some(cond) = final_cond {
                                arms.push((Selector::Guard(cond), arm_value));
                            } else if default.is_none() {
                                default = Some(Box::new(arm_value));
                            }
                        } else {
                            self.saved_subjects.truncate(saved_subjects_checkpoint);
                            return Err(refuse(
                                self.machine_id,
                                Construct::Machine,
                                Unserved::Expression("destructure match arm on non-sum subject"),
                            ));
                        }
                    }
                }
            }
            if default.is_none()
                && let Some(record) = sum_record_id
            {
                let subject = expressions.match_subject(capture_handles[0]).subject;
                self.check_generic_coverage(
                    subject,
                    &operand.value,
                    record,
                    written_cases.into_iter(),
                    source,
                )?;
            }
            let has_mixed_case_and_non_case = arms
                .iter()
                .any(|(selector, _)| matches!(selector, Selector::Case(_)))
                && arms
                    .iter()
                    .any(|(selector, _)| !matches!(selector, Selector::Case(_)));
            if named_domain_excluded || has_mixed_case_and_non_case {
                for (selector, arm_value) in &mut arms {
                    if let Selector::Case(case_sel) = selector {
                        let case_test = Expression {
                            call_context: None,
                            kind: ExpressionKind::IsCase {
                                subject: Box::new(subject_expr.clone()),
                                case: case_sel.case,
                            },
                            result: Some(ValueType::plain(ScalarType::Boolean)),
                            source: arm_value.source,
                        };
                        let guard_expr = match case_sel.condition.take() {
                            Some(extra) => Expression {
                                call_context: None,
                                kind: ExpressionKind::ShortCircuit {
                                    conjunction: true,
                                    left: Box::new(case_test),
                                    right: extra,
                                },
                                result: Some(ValueType::plain(ScalarType::Boolean)),
                                source: arm_value.source,
                            },
                            None => case_test,
                        };
                        *selector = Selector::Guard(guard_expr);
                    }
                }
            }
        } else {
            // Multi-subject match: combine per-subject pattern checks and payload bindings
            // into `Selector::Guard` arms (all-wildcard arms lower to `default`).
            for arm in &arm_rows {
                let arm_origin = SourceOrigin::of(arm.source_span);
                let arm_patterns: Vec<MatchPattern> = self
                    .context
                    .syntax
                    .expressions
                    .match_patterns(arm.patterns)
                    .to_vec();
                let saved_name_len = self.scope.name_slots.len();
                let saved_sym_len = self.scope.symbol_slots.len();
                let mut arm_bindings = Vec::new();
                let mut arm_cond: Option<Expression> = None;

                for (subject_index, &pattern) in arm_patterns.iter().enumerate() {
                    let Some(operand) = lowered_subjects.get(subject_index) else {
                        break;
                    };
                    let (bindings, pat_cond) = self.lower_subject_pattern_check(
                        &saved_match_subject(operand),
                        pattern,
                        arm.value,
                        arm.guard,
                        arm_origin,
                    )?;
                    arm_bindings.extend(bindings);
                    arm_cond = conjoin_optional_expr(arm_cond, pat_cond, arm_origin);
                }
                arm_cond = self.combine_optional_guards(arm_cond, arm.guard, arm_origin)?;
                let raw_arm_value = self.lower_match_arm(arm.value, &mut inferred_result)?;
                self.scope.name_slots.truncate(saved_name_len);
                self.scope.symbol_slots.truncate(saved_sym_len);

                let arm_value = if arm_bindings.is_empty() {
                    raw_arm_value
                } else {
                    let val_result = raw_arm_value.result;
                    Expression {
                        call_context: None,
                        kind: ExpressionKind::Block {
                            statements: arm_bindings,
                            value: Some(Box::new(raw_arm_value)),
                        },
                        result: val_result,
                        source: arm_origin,
                    }
                };
                match arm_cond {
                    Some(cond_expr) => arms.push((Selector::Guard(cond_expr), arm_value)),
                    None => default = Some(Box::new(arm_value)),
                }
            }
        }

        self.saved_subjects.truncate(saved_subjects_checkpoint);
        fn unwrap_slice_view_borrow(expr: Expression) -> Expression {
            if matches!(
                expr.kind,
                ExpressionKind::Borrow { ref place, .. }
                    if matches!(
                        place.kind,
                        ExpressionKind::CollectionView { .. }
                            | ExpressionKind::CollectionSubslice { .. }
                    )
            ) && let ExpressionKind::Borrow { place, .. } = expr.kind
            {
                *place
            } else {
                expr
            }
        }
        for (_, arm_value) in &mut arms {
            let taken = std::mem::replace(
                arm_value,
                Expression {
                    call_context: None,
                    kind: ExpressionKind::Boolean(false),
                    result: None,
                    source,
                },
            );
            *arm_value = unwrap_slice_view_borrow(taken);
        }
        if let Some(default_box) = default.take() {
            default = Some(Box::new(unwrap_slice_view_borrow(*default_box)));
        }
        let borrow_arm_access = arms
            .iter()
            .map(|(_, val)| val)
            .chain(default.as_deref())
            .find_map(|val| match &val.kind {
                ExpressionKind::Borrow { access, .. } => Some(*access),
                ExpressionKind::Block {
                    value: Some(inner), ..
                } => match &inner.kind {
                    ExpressionKind::Borrow { access, .. } => Some(*access),
                    _ => None,
                },
                _ => None,
            });
        if let Some(borrow_access) = borrow_arm_access
            && let Some(referent_ty) = inferred_result.or(result_type)
        {
            let is_view_or_ref = matches!(
                referent_ty,
                ValueType::Record(rec_id, _, _)
                    if matches!(
                        self.context.records.get(rec_id).map(|rec| &rec.shape),
                        Some(
                            StorageShape::ByteSequence(_)
                                | StorageShape::ElementView { .. }
                                | StorageShape::Reference { .. }
                        )
                    )
            );
            if !is_view_or_ref {
                let structural_access = match borrow_access {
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
                let ref_rec_id = self.context.intern_reference_record(
                    self.machine_id,
                    referent_ty,
                    structural_access,
                )?;
                let ref_ty = ValueType::record(ref_rec_id);
                for (_, arm_val) in &mut arms {
                    if let ExpressionKind::Block {
                        value: Some(inner), ..
                    } = &mut arm_val.kind
                    {
                        self.coerce_reference_field_value(inner, ref_ty, inner.source);
                        arm_val.result = Some(ref_ty);
                    } else {
                        self.coerce_reference_field_value(arm_val, ref_ty, arm_val.source);
                    }
                }
                if let Some(default_val) = default.as_deref_mut() {
                    if let ExpressionKind::Block {
                        value: Some(inner), ..
                    } = &mut default_val.kind
                    {
                        self.coerce_reference_field_value(inner, ref_ty, inner.source);
                        default_val.result = Some(ref_ty);
                    } else {
                        self.coerce_reference_field_value(default_val, ref_ty, default_val.source);
                    }
                }
                inferred_result = Some(ref_ty);
            }
        }
        Ok(Expression {
            call_context: None,
            kind: ExpressionKind::Match {
                subjects: lowered_subjects,
                arms,
                default,
            },
            result: inferred_result.or(result_type),
            source,
        })
    }

    fn sum_case_exclusion(
        &self,
        record_id: semantic_vocabulary::StructuralTypeId,
        subject_expr: &Expression,
        case_index: usize,
    ) -> SumCaseExclusion {
        let Some(record) = self.context.records.get(record_id) else {
            return SumCaseExclusion::Live;
        };
        let Some(case_id) = record.cases().get(case_index).map(|variant| variant.id) else {
            return SumCaseExclusion::Live;
        };
        if let Some(self_place) = crate::body::self_place()
            && terminal_semantics::inhabitation::predicates_exclude_case(
                &record.requires,
                self_place,
                case_id,
            )
        {
            return SumCaseExclusion::DefaultDomain;
        }
        if let ExpressionKind::Slot(slot) = subject_expr.kind
            && let Some(sig) = self.signatures.get(self.machine_id)
            && slot < sig.parameters.len()
        {
            let mut structural_lane = 0u64;
            for (param_index, param_ty) in sig.parameters.iter().enumerate() {
                if matches!(param_ty, ValueType::Record(..)) {
                    structural_lane += 1;
                    if param_index == slot {
                        if let Some(param_place) =
                            semantic_vocabulary::PlaceId::new(structural_lane)
                            && terminal_semantics::inhabitation::predicates_exclude_case(
                                &sig.requires,
                                param_place,
                                case_id,
                            )
                        {
                            return SumCaseExclusion::NamedDomain;
                        }
                        break;
                    }
                }
            }
        }
        SumCaseExclusion::Live
    }

    fn lower_destructure_fields(
        &mut self,
        record_id: semantic_vocabulary::StructuralTypeId,
        case_index: usize,
        subject_expr: &Expression,
        destructure: TableDestructurePattern,
        arm_origin: SourceOrigin,
        emit_bindings: bool,
    ) -> Checked<(Vec<Statement>, Option<Expression>)> {
        let match_fields = self
            .context
            .syntax
            .expressions
            .match_fields(destructure.fields)
            .to_vec();
        if match_fields.is_empty() {
            return Ok((Vec::new(), None));
        }
        let payload_names = self
            .context
            .record_metadata_for(record_id)
            .and_then(|meta| meta.case_field_names.get(case_index))
            .map(<[String]>::to_vec)
            .unwrap_or_default();
        let payload_types: Vec<ValueType> = self
            .context
            .records
            .get(record_id)
            .and_then(|record| match &record.shape {
                StorageShape::Sum(cases) => cases.get(case_index),
                _ => None,
            })
            .map(|case_type| {
                case_type
                    .fields
                    .iter()
                    .map(|field| field.value_type)
                    .collect()
            })
            .unwrap_or_default();

        let mut bindings = Vec::new();
        let mut condition: Option<Expression> = None;

        for (ordinal, field) in match_fields.iter().enumerate() {
            let member_name = field.member.as_str(self.context.syntax);
            let field_index = if !member_name.is_empty() {
                payload_names
                    .iter()
                    .position(|name| name == member_name)
                    .unwrap_or(ordinal)
            } else {
                ordinal
            };
            let field_type = payload_types.get(field_index).copied();
            let payload_expr = Expression {
                call_context: None,
                kind: ExpressionKind::Payload {
                    base: Box::new(subject_expr.clone()),
                    case: case_index,
                    field: field_index,
                },
                result: field_type,
                source: arm_origin,
            };
            match &field.action {
                MatchFieldAction::Bind(ident) => {
                    if emit_bindings {
                        let binding_name = ident.as_str(self.context.syntax).to_owned();
                        let Some(value_type) = field_type else {
                            return Err(refuse(
                                self.machine_id,
                                Construct::Machine,
                                Unserved::Expression(
                                    "destructure payload binding missing field type",
                                ),
                            ));
                        };
                        let slot = self.scope.push_local(value_type, None, binding_name);
                        bindings.push(Statement::Bind {
                            slot,
                            value: payload_expr,
                        });
                    }
                }
                MatchFieldAction::Equal(eq_handle) => {
                    let rhs = self.lower_expression(*eq_handle)?;
                    let eq_expr = Expression {
                        call_context: None,
                        kind: ExpressionKind::Strict {
                            operation: Strict::Equal,
                            policy: None,
                            left: Box::new(payload_expr),
                            right: Box::new(rhs),
                        },
                        result: Some(ValueType::plain(ScalarType::Boolean)),
                        source: arm_origin,
                    };
                    condition = Some(match condition {
                        None => eq_expr,
                        Some(existing) => Expression {
                            call_context: None,
                            kind: ExpressionKind::ShortCircuit {
                                conjunction: true,
                                left: Box::new(existing),
                                right: Box::new(eq_expr),
                            },
                            result: Some(ValueType::plain(ScalarType::Boolean)),
                            source: arm_origin,
                        },
                    });
                }
                MatchFieldAction::Waive => {}
            }
        }
        Ok((bindings, condition))
    }

    fn destructure_arm_needs_explicit_bindings(
        &self,
        destructure: TableDestructurePattern,
        arm_value: ExpressionHandle,
        arm_guard: ExpressionHandle,
    ) -> bool {
        let syntax = self.context.syntax;
        let match_fields = syntax.expressions.match_fields(destructure.fields);
        let mut bound_names: Vec<&str> = Vec::new();
        for field in match_fields {
            if let MatchFieldAction::Bind(ident) = &field.action {
                bound_names.push(ident.as_str(syntax));
            }
        }
        if bound_names.is_empty() {
            return false;
        }
        let mut expr_stack: Vec<ExpressionHandle> = Vec::new();
        for root in [arm_value, arm_guard, destructure.guard] {
            if root.is_valid() {
                expr_stack.push(root);
            }
        }
        let mut stmt_stack: Vec<StatementHandle> = Vec::new();
        while !expr_stack.is_empty() || !stmt_stack.is_empty() {
            if let Some(expr) = expr_stack.pop() {
                if !expr.is_valid() {
                    continue;
                }
                match syntax.expressions.expression(expr) {
                    ExpressionNode::Name { members, .. } => {
                        let idents = syntax.expressions.identifier_path_members(*members);
                        if idents.len() == 1
                            && self
                                .context
                                .resolved
                                .expression_symbol(self.context.dense_index, expr)
                                .is_none()
                            && bound_names.contains(&idents[0].as_str(syntax))
                        {
                            return true;
                        }
                    }
                    ExpressionNode::Borrow(borrow) => expr_stack.push(borrow.target),
                    ExpressionNode::Binary(bin) => {
                        expr_stack.push(bin.left);
                        expr_stack.push(bin.right);
                    }
                    ExpressionNode::Unary(unary) => expr_stack.push(unary.operand),
                    ExpressionNode::Cast(cast) => expr_stack.push(cast.value),
                    ExpressionNode::Call(call) => {
                        expr_stack.push(call.receiver);
                        expr_stack.push(call.callee);
                        expr_stack.extend_from_slice(
                            syntax.expressions.expression_handles(call.arguments),
                        );
                    }
                    ExpressionNode::Member(member) => expr_stack.push(member.receiver),
                    ExpressionNode::Indexed(indexed) => {
                        expr_stack.push(indexed.collection);
                        expr_stack.push(indexed.index);
                    }
                    ExpressionNode::ArrayLiteral(elements) => {
                        expr_stack
                            .extend_from_slice(syntax.expressions.expression_handles(*elements));
                    }
                    ExpressionNode::StructLiteral(lit) => {
                        for field in syntax.expressions.struct_fields(lit.fields) {
                            expr_stack.push(field.value);
                        }
                    }
                    ExpressionNode::Block(block) => {
                        stmt_stack.extend_from_slice(
                            syntax.statements.block_statements(block.statements),
                        );
                        expr_stack.push(block.tail);
                    }
                    ExpressionNode::Match(match_expr) => {
                        for &capture_handle in syntax.expressions.match_captures(*match_expr) {
                            expr_stack
                                .push(syntax.expressions.match_subject(capture_handle).subject);
                        }
                        for nested_arm in syntax.expressions.match_arms(match_expr.arms) {
                            expr_stack.push(nested_arm.guard);
                            expr_stack.push(nested_arm.value);
                        }
                    }
                    ExpressionNode::Membership(membership) => expr_stack.push(membership.value),
                    ExpressionNode::Range(range) => {
                        expr_stack.push(range.start);
                        expr_stack.push(range.end);
                    }
                    _ => {}
                }
            } else if let Some(stmt) = stmt_stack.pop() {
                if !stmt.is_valid() {
                    continue;
                }
                match syntax.statements.statement(stmt) {
                    StatementNode::LocalData(local) => expr_stack.push(local.initial_value),
                    StatementNode::Assignment(assign) => {
                        expr_stack.push(assign.target);
                        expr_stack.push(assign.value);
                    }
                    StatementNode::Call(call) => expr_stack.push(call.expression),
                    StatementNode::ProofOutputBindingStatement(proof_stmt) => {
                        expr_stack.push(proof_stmt.call);
                    }
                    StatementNode::Expression(expr) => expr_stack.push(*expr),
                    StatementNode::Transition(transition) => {
                        if let TransitionGuardNode::When(expr) = transition.guard {
                            expr_stack.push(expr);
                        }
                        if transition.target.is_valid()
                            && let Some(expr) = syntax
                                .statements
                                .transition_target(transition.target)
                                .expression()
                        {
                            expr_stack.push(expr);
                        }
                    }
                    StatementNode::Dispatch(dispatch_handle) => {
                        let dispatch = syntax.statements.dispatch(*dispatch_handle);
                        expr_stack.extend_from_slice(
                            syntax.statements.expression_handles(dispatch.subjects),
                        );
                        for arm in &dispatch.arms {
                            if let TransitionGuardNode::When(expr) = arm.guard {
                                expr_stack.push(expr);
                            }
                            if arm.target.is_valid()
                                && let Some(expr) =
                                    syntax.statements.transition_target(arm.target).expression()
                            {
                                expr_stack.push(expr);
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        false
    }

    fn lower_subject_pattern_check(
        &mut self,
        subject_expr: &Expression,
        pattern: MatchPattern,
        arm_value: ExpressionHandle,
        arm_guard: ExpressionHandle,
        arm_origin: SourceOrigin,
    ) -> Checked<(Vec<Statement>, Option<Expression>)> {
        let sum_record_id = match subject_expr.result {
            Some(ValueType::Record(record_id, _, _))
                if self
                    .context
                    .record_metadata_for(record_id)
                    .is_some_and(|meta| !meta.case_names.is_empty()) =>
            {
                Some(record_id)
            }
            _ => None,
        };
        match pattern {
            MatchPattern::Wildcard => Ok((Vec::new(), None)),
            MatchPattern::Value(pattern_expr) => {
                if let Some(record_id) = sum_record_id {
                    let case_index = self.resolve_case_index(record_id, pattern_expr)?;
                    Ok((
                        Vec::new(),
                        Some(Expression {
                            call_context: None,
                            kind: ExpressionKind::IsCase {
                                subject: Box::new(subject_expr.clone()),
                                case: case_index,
                            },
                            result: Some(ValueType::plain(ScalarType::Boolean)),
                            source: arm_origin,
                        }),
                    ))
                } else {
                    let rhs = self.lower_expression(pattern_expr)?;
                    Ok((
                        Vec::new(),
                        Some(Expression {
                            call_context: None,
                            kind: ExpressionKind::Strict {
                                operation: Strict::Equal,
                                policy: None,
                                left: Box::new(subject_expr.clone()),
                                right: Box::new(rhs),
                            },
                            result: Some(ValueType::plain(ScalarType::Boolean)),
                            source: arm_origin,
                        }),
                    ))
                }
            }
            MatchPattern::Destructure(destructure)
                if !destructure.head.is_valid() && destructure.subject_binding.is_valid() =>
            {
                let binding_stmt =
                    self.bind_irrefutable_subject(destructure.subject_binding, subject_expr)?;
                let combined = self.combine_optional_guards(None, destructure.guard, arm_origin)?;
                let combined = self.combine_optional_guards(combined, arm_guard, arm_origin)?;
                Ok((binding_stmt.into_iter().collect(), combined))
            }
            MatchPattern::Destructure(destructure) => {
                let Some(record_id) = sum_record_id else {
                    return Err(refuse(
                        self.machine_id,
                        Construct::Machine,
                        Unserved::Expression("destructure pattern on non-sum subject"),
                    ));
                };
                let case_index = self.resolve_case_index(record_id, destructure.head)?;
                let is_case = Expression {
                    call_context: None,
                    kind: ExpressionKind::IsCase {
                        subject: Box::new(subject_expr.clone()),
                        case: case_index,
                    },
                    result: Some(ValueType::plain(ScalarType::Boolean)),
                    source: arm_origin,
                };
                let emit_bindings =
                    self.destructure_arm_needs_explicit_bindings(destructure, arm_value, arm_guard);
                let (bindings, field_cond) = self.lower_destructure_fields(
                    record_id,
                    case_index,
                    subject_expr,
                    destructure,
                    arm_origin,
                    emit_bindings,
                )?;
                let with_fields = conjoin_optional_expr(Some(is_case), field_cond, arm_origin);
                let combined =
                    self.combine_optional_guards(with_fields, destructure.guard, arm_origin)?;
                Ok((bindings, combined))
            }
        }
    }

    fn combine_optional_guards(
        &mut self,
        existing: Option<Expression>,
        guard_handle: ExpressionHandle,
        origin: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        if !guard_handle.is_valid() {
            return Ok(existing);
        }
        let next = self.lower_expression(guard_handle)?;
        Ok(Some(match existing {
            None => next,
            Some(prev) => Expression {
                call_context: None,
                kind: ExpressionKind::ShortCircuit {
                    conjunction: true,
                    left: Box::new(prev),
                    right: Box::new(next),
                },
                result: Some(ValueType::plain(ScalarType::Boolean)),
                source: origin,
            },
        }))
    }

    fn effective_type_parameter_names(&self) -> Vec<&str> {
        self.effective_type_parameters()
            .into_iter()
            .map(|param| param.name.as_str(self.context.syntax))
            .collect()
    }
    fn effective_type_parameters(&self) -> Vec<&syntax_trees::item::TypeParameter> {
        let mut names = Vec::new();
        match self.source {
            MachineSource::TraitDefault { index, .. } => {
                let default = &self.context.defaults[index];
                if let syntax_trees::item::Item::Trait(definition) =
                    self.context.syntax.items.item(default.trait_item)
                {
                    for params in [definition.type_parameters, default.machine.type_parameters] {
                        names.extend(self.context.syntax.items.type_parameters(params).iter());
                    }
                }
            }
            MachineSource::ConformanceMember {
                conformance_item, ..
            } => {
                if let syntax_trees::item::Item::Conformance(conformance) =
                    self.context.syntax.items.item(conformance_item)
                {
                    for param in self
                        .context
                        .syntax
                        .items
                        .type_parameters(conformance.type_parameters)
                    {
                        names.push(param);
                    }
                }
                if let Some(machine_decl) = self.context.machine_decl(self.source) {
                    for param in self
                        .context
                        .syntax
                        .items
                        .type_parameters(machine_decl.type_parameters)
                    {
                        names.push(param);
                    }
                }
            }
            MachineSource::Item(item_handle) => {
                if let Some(machine_decl) = self.context.machine_decl(self.source) {
                    for param in self
                        .context
                        .syntax
                        .items
                        .type_parameters(machine_decl.type_parameters)
                    {
                        names.push(param);
                    }
                }
                if names.is_empty() && !self.spec_type_args.is_empty() {
                    // Nested machine inside a generic enclosing machine inherits its parent's
                    // type parameters when specialized.
                    fn contains_nested(
                        syntax: &syntax_trees::SyntaxTrees,
                        machine: &syntax_trees::item::Machine,
                        target: syntax_trees::item::ItemHandle,
                    ) -> bool {
                        for nested in machine.nested_machines.handles() {
                            if nested == target {
                                return true;
                            }
                            if let syntax_trees::item::Item::Machine(nested_decl) =
                                syntax.items.item(nested)
                                && contains_nested(syntax, nested_decl, target)
                            {
                                return true;
                            }
                        }
                        false
                    }
                    for &top_handle in self.context.syntax.root_item_handles() {
                        if let syntax_trees::item::Item::Machine(parent_decl) =
                            self.context.syntax.items.item(top_handle)
                            && !parent_decl.type_parameters.is_empty()
                            && contains_nested(self.context.syntax, parent_decl, item_handle)
                        {
                            for param in self
                                .context
                                .syntax
                                .items
                                .type_parameters(parent_decl.type_parameters)
                            {
                                names.push(param);
                            }
                            return names;
                        }
                    }
                }
            }
        }
        names
    }

    fn is_local_callable(&self, callee: ExpressionHandle) -> bool {
        if !callee.is_valid() {
            return false;
        }
        let syntax = self.context.syntax;
        let ExpressionNode::Name { members, .. } = syntax.expressions.expression(callee) else {
            return false;
        };
        let [name] = syntax.expressions.identifier_path_members(*members) else {
            return false;
        };
        let slot = self
            .context
            .effective_expression_symbol(self.active_spec, callee)
            .and_then(|symbol| self.scope.lookup_symbol(symbol.raw()))
            // Parameters are bound in the current state's lexical scope.
            .or_else(|| self.scope.lookup_name(name.as_str(syntax)));
        matches!(
            slot.and_then(|slot| self.scope.slot_type(slot)),
            Some(ValueType::Scalar(ScalarType::Callable(_), _))
        )
    }

    fn try_lower_generic_boundary_call(
        &mut self,
        handle: ExpressionHandle,
        call: &syntax_trees::expression::TableCallExpression,
    ) -> Checked<Option<semantic_vocabulary::BoundaryMachineId>> {
        let symbol = self
            .context
            .effective_expression_symbol(self.active_spec, handle)
            .or_else(|| {
                call.callee
                    .is_valid()
                    .then(|| {
                        self.context
                            .effective_expression_symbol(self.active_spec, call.callee)
                    })
                    .flatten()
            });
        let Some(symbol) = symbol else {
            return Ok(None);
        };
        let Some(item_handle) = self.context.item_for_symbol(symbol.raw()) else {
            return Ok(None);
        };
        let syntax_trees::declarations::Item::Machine(machine_decl) =
            self.context.syntax.items.item(item_handle)
        else {
            return Ok(None);
        };
        if !machine_decl.boundary || machine_decl.type_parameters.is_empty() {
            return Ok(None);
        }
        let caller_tparams: Vec<&str> = match self.source {
            MachineSource::ConformanceMember {
                conformance_item, ..
            } => match self.context.syntax.items.item(conformance_item) {
                syntax_trees::declarations::Item::Conformance(conf) => self
                    .context
                    .syntax
                    .items
                    .type_parameters(conf.type_parameters)
                    .iter()
                    .map(|tp| tp.name.as_str(self.context.syntax))
                    .collect(),
                _ => Vec::new(),
            },
            _ => self
                .context
                .machine_decl(self.source)
                .map(|decl| {
                    let span = self.context.effective_machine_type_parameters(decl);
                    self.context
                        .syntax
                        .items
                        .type_parameters(span)
                        .iter()
                        .map(|tp| tp.name.as_str(self.context.syntax))
                        .collect()
                })
                .unwrap_or_default(),
        };
        let mut resolved_args = Vec::with_capacity(call.machine_arguments.len());
        for arg in call.machine_arguments.iter() {
            if let [single] = arg.path.as_ref()
                && arg.application.is_none()
                && let Some(pos) = caller_tparams
                    .iter()
                    .position(|&name| name == single.as_str(self.context.syntax))
                && let Some(&concrete) = self.spec_type_args.get(pos)
            {
                resolved_args.push(concrete);
            } else if arg.type_reference.is_valid()
                && let Some(ty) = self.context.type_reference_type(arg.type_reference)
            {
                resolved_args.push(ty.raw());
            } else {
                return Ok(None);
            }
        }
        if resolved_args.len()
            != self
                .context
                .syntax
                .items
                .type_parameters(machine_decl.type_parameters)
                .len()
        {
            return Ok(None);
        }
        let boundary = super::declarations::register_specialized_boundary_machine(
            self.context,
            self.machine_id,
            symbol.raw(),
            machine_decl,
            &resolved_args,
        )?;
        Ok(Some(boundary))
    }

    fn resolve_enclosing_static_callback_param(
        &self,
        expression: ExpressionHandle,
        callee: ExpressionHandle,
    ) -> Option<MachineId> {
        let selected = self
            .context
            .resolved
            .expression_symbol(self.context.dense_index, expression)
            .or_else(|| {
                callee
                    .is_valid()
                    .then(|| {
                        self.context
                            .resolved
                            .expression_symbol(self.context.dense_index, callee)
                    })
                    .flatten()
            })?;
        let ordinal = self.effective_type_parameters().iter().position(|param| {
            self.context
                .resolved
                .parameter_symbol(param.name.source_span())
                == Some(selected)
        })?;
        self.context
            .callback_machine(*self.spec_type_args.get(ordinal)?, self.spec_type_args)
    }

    fn is_erased_field(
        &self,
        record_id: semantic_vocabulary::StructuralTypeId,
        case: Option<usize>,
        name: &str,
    ) -> bool {
        self.context.records.get(record_id).is_some_and(|record| {
            record.erased.iter().any(|field| {
                field.value_parameter.is_none() && field.case == case && field.identity == name
            })
        })
    }

    /// A value index comes from the application at the destination, while a
    /// written erased field comes from the literal. Both use declaration IDs.
    fn record_witnesses(
        &mut self,
        record_id: semantic_vocabulary::StructuralTypeId,
        case: Option<usize>,
        destination: syntax_trees::types::TypeReferenceHandle,
        literal: Option<&[syntax_trees::expression::TableStructLiteralField]>,
        source: SourceOrigin,
    ) -> Checked<Vec<(semantic_vocabulary::StructuralFieldId, Expression)>> {
        use syntax_trees::types::TypeReferenceNode;
        let machine_id = self.machine_id;
        let invalid = || {
            refuse(
                machine_id,
                Construct::Machine,
                Unserved::Expression("missing or invalid erased constructor argument"),
            )
        };
        let record = self.context.records.get(record_id).ok_or_else(invalid)?;
        if record.erased.is_empty() {
            return Ok(Vec::new());
        }
        let syntax = self.context.syntax;
        let mut witnesses = Vec::with_capacity(record.erased.len());
        for position in 0..record.erased.len() {
            let field = &self
                .context
                .records
                .get(record_id)
                .ok_or_else(invalid)?
                .erased[position];
            if field.case != case {
                continue;
            }
            let (id, expected) = (field.id, field.value_type);
            let handle = if let Some(index) = field.value_parameter {
                if !destination.is_valid() {
                    return Err(refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Expression("value index needs a destination application"),
                    ));
                }
                let TypeReferenceNode::Generic { arguments, .. } =
                    syntax.type_references.type_reference(destination)
                else {
                    return Err(invalid());
                };
                let owner = self
                    .context
                    .type_reference_type(destination)
                    .and_then(|ty| self.context.typed.type_pool.row(ty))
                    .and_then(|row| self.context.item_for_symbol(row.data_first))
                    .ok_or_else(invalid)?;
                let syntax_trees::item::Item::Data(data) = syntax.items.item(owner) else {
                    return Err(invalid());
                };
                let parameters = syntax.items.type_parameters(data.type_parameters);
                let arguments = syntax.type_references.type_reference_handles(*arguments);
                if arguments.len() != parameters.len() {
                    return Err(invalid());
                }
                if self
                    .context
                    .record_metadata_for(record_id)
                    .and_then(|metadata| metadata.owner)
                    .and_then(|symbol| self.context.item_for_symbol(symbol.raw()))
                    != Some(owner)
                    || self.context.value_parameter(record_id, index).is_none()
                {
                    return Err(invalid());
                }
                match syntax.type_references.type_reference(arguments[index]) {
                    TypeReferenceNode::ConstExpression(handle) => *handle,
                    node => {
                        let argument = node
                            .nominal_selection(&syntax.type_references)
                            .ok_or_else(invalid)?;
                        let value =
                            self.lower_runtime_value_static_arg(&argument, Some(expected), source)?;
                        if value.result != Some(expected) {
                            return Err(invalid());
                        }
                        witnesses.push((id, value));
                        continue;
                    }
                }
            } else {
                let Some(fields) = literal else {
                    continue;
                };
                let mut matching = fields
                    .iter()
                    .filter(|written| written.name.as_str(syntax) == field.identity);
                let (Some(written), None) = (matching.next(), matching.next()) else {
                    return Err(invalid());
                };
                written.value
            };
            let saved_erased_context = self.erased_context;
            self.erased_context = true;
            let lowered_witness = self.lower_expression(handle);
            self.erased_context = saved_erased_context;
            let mut value = lowered_witness?;
            self.coerce_literal_expression(handle, &mut value, expected);
            if value.result != Some(expected) {
                return Err(invalid());
            }
            witnesses.push((id, value));
        }
        Ok(witnesses)
    }

    fn static_argument_display_name(
        &self,
        static_arg: &syntax_trees::expression::StaticMachineArgument,
    ) -> String {
        let syntax = self.context.syntax;
        if let Some(const_lit) = &static_arg.const_literal
            && let Some(value) = const_lit.value_bignum()
        {
            return value.to_string();
        }
        if static_arg.type_reference.is_valid()
            && let syntax_trees::types::TypeReferenceNode::ConstExpression(expr_handle) = syntax
                .type_references
                .type_reference(static_arg.type_reference)
        {
            return syntax
                .expressions
                .expression(*expr_handle)
                .display_name(syntax);
        }
        if let Some(proj) = &static_arg.evidence_projection {
            return format!(
                "{}.{}",
                proj.term.as_str(syntax),
                proj.member.as_str(syntax)
            );
        }
        static_arg
            .selected_members(syntax)
            .map(|ident| ident.as_str(syntax))
            .collect::<Vec<_>>()
            .join(".")
    }

    fn try_lower_quotient_lift_call(
        &mut self,
        call: &syntax_trees::expression::TableCallExpression,
        result_type: Option<ValueType>,
        source: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        let target_spelling = call.target.as_str(self.context.syntax);
        let is_quotient = matches!(target_spelling, "Quotient::lift" | "Quotient::define")
            || (call.callee.is_valid()
                && matches!(
                    self.context.syntax.expressions.expression(call.callee),
                    ExpressionNode::Name { members, .. }
                        if {
                            let idents = self
                                .context
                                .syntax
                                .expressions
                                .identifier_path_members(*members);
                            idents.len() >= 2
                                && idents[idents.len() - 2].as_str(self.context.syntax)
                                    == "Quotient"
                                && matches!(
                                    idents[idents.len() - 1].as_str(self.context.syntax),
                                    "lift" | "define"
                                )
                        }
                ));
        if !is_quotient {
            return Ok(None);
        }
        let static_args: Vec<syntax_trees::expression::StaticMachineArgument> =
            if !call.machine_arguments.is_empty() {
                call.machine_arguments.to_vec()
            } else if call.callee.is_valid()
                && let ExpressionNode::Name {
                    application: Some(application),
                    ..
                } = self.context.syntax.expressions.expression(call.callee)
            {
                application.arguments.to_vec()
            } else {
                Vec::new()
            };
        let Some(op_arg) = static_args.first() else {
            return Err(refuse(
                self.machine_id,
                Construct::Machine,
                Unserved::Call("Quotient::lift missing operation argument"),
            ));
        };
        let Some(respects_arg) = static_args.get(1) else {
            return Err(refuse(
                self.machine_id,
                Construct::Machine,
                Unserved::Call("Quotient::lift missing respects proof argument"),
            ));
        };
        let op_name = op_arg
            .selected_members(self.context.syntax)
            .last()
            .map(|ident| ident.as_str(self.context.syntax))
            .unwrap_or_default();
        let respects_name = respects_arg
            .selected_members(self.context.syntax)
            .last()
            .map(|ident| ident.as_str(self.context.syntax))
            .unwrap_or_default();
        let Some(op_plan) = self.context.machine_plans.iter().find(|plan| {
            self.context
                .machine_decl(plan.source)
                .is_some_and(|decl| decl.name.as_str(self.context.syntax) == op_name)
        }) else {
            return Err(refuse(
                self.machine_id,
                Construct::Machine,
                Unserved::Call("Quotient::lift unresolved operation machine"),
            ));
        };
        let respects_exists = self.context.syntax.root_items().any(|item| {
            matches!(
                item,
                syntax_trees::item::Item::Machine(decl)
                    if decl.name.as_str(self.context.syntax) == respects_name
            )
        });
        if !respects_exists {
            return Err(refuse(
                self.machine_id,
                Construct::Machine,
                Unserved::Call("Quotient::lift unresolved respects proof machine"),
            ));
        }
        let op_machine_id = op_plan.machine_id;
        let op_sig_info = self
            .signatures
            .get(op_machine_id)
            .map(|sig| (sig.parameters.clone(), sig.result));
        let arg_handles: Vec<ExpressionHandle> = self
            .context
            .syntax
            .expressions
            .expression_handles(call.arguments)
            .to_vec();
        let mut arguments = Vec::with_capacity(arg_handles.len());
        for (arg_index, arg_handle) in arg_handles.into_iter().enumerate() {
            let mut arg_expr = self.lower_expression(arg_handle)?;
            if let Some(expected_ty) = op_sig_info
                .as_ref()
                .and_then(|(params, _)| params.get(arg_index).copied())
            {
                self.coerce_literal_expression(arg_handle, &mut arg_expr, expected_ty);
            }
            arguments.push(arg_expr);
        }
        let mut expression = Expression {
            call_context: None,
            kind: ExpressionKind::Call {
                callee: CallTarget::Machine(op_machine_id),
                required_contract: None,
                static_reach_binding: None,
                static_reach_arguments: Vec::new(),
                forwarded_binders: Vec::new(),
                proof_arguments: Vec::new(),
                arguments,
                designated: None,
            },
            result: op_sig_info.and_then(|(_, res)| res).or(result_type),
            source,
        };
        crate::lower::operational::retain(&mut expression, call.operational_acknowledgement, true);
        Ok(Some(expression))
    }

    fn resolve_theorem_static_arg(
        &self,
        static_arg: &syntax_trees::expression::StaticMachineArgument,
    ) -> Checked<terminal_psi::TheoremSource> {
        let members: Vec<String> = static_arg
            .selected_members(self.context.syntax)
            .map(|ident| ident.as_str(self.context.syntax).to_owned())
            .collect();
        let leaf = members.last().map(String::as_str).unwrap_or_default();
        if members.len() == 1
            && let Some((_, _, _, proof_position)) = self
                .context
                .theorem_param_bindings
                .iter()
                .find(|(machine_id, _, name, _)| *machine_id == self.machine_id && name == leaf)
        {
            return Ok(terminal_psi::TheoremSource::Formal(*proof_position));
        }
        if let Some(plan) = self.context.machine_plans.iter().find(|plan| {
            self.context
                .machine_decl(plan.source)
                .is_some_and(|decl| decl.name.as_str(self.context.syntax) == leaf)
        }) {
            return Ok(terminal_psi::TheoremSource::Named(plan.machine_id));
        }
        Err(refuse(
            self.machine_id,
            Construct::Machine,
            Unserved::Expression("unresolved theorem argument at call"),
        ))
    }

    fn try_lower_theorem_param_call(
        &mut self,
        call: &syntax_trees::expression::TableCallExpression,
        source: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        if !call.callee.is_valid() {
            return Ok(None);
        }
        let ExpressionNode::Name { members, .. } =
            self.context.syntax.expressions.expression(call.callee)
        else {
            return Ok(None);
        };
        let idents = self
            .context
            .syntax
            .expressions
            .identifier_path_members(*members);
        if idents.len() != 1 {
            return Ok(None);
        }
        let callee_name = idents[0].as_str(self.context.syntax);
        let Some(&(_, _, _, proof_position)) =
            self.context
                .theorem_param_bindings
                .iter()
                .find(|(machine_id, _, param_name, _)| {
                    *machine_id == self.machine_id && param_name == callee_name
                })
        else {
            return Ok(None);
        };
        let param_scalar_types: Vec<ScalarType> = self
            .context
            .theorem_parameters
            .iter()
            .find(|param| {
                param.machine == self.machine_id && param.proof_position == proof_position
            })
            .map(|param| {
                param
                    .contract
                    .parameters
                    .iter()
                    .map(|decl| decl.scalar_type)
                    .collect()
            })
            .unwrap_or_default();
        let arg_handles: Vec<ExpressionHandle> = self
            .context
            .syntax
            .expressions
            .expression_handles(call.arguments)
            .to_vec();
        let mut arguments = Vec::with_capacity(arg_handles.len());
        for (arg_index, arg_handle) in arg_handles.into_iter().enumerate() {
            let mut arg_expr = self.lower_expression(arg_handle)?;
            if let Some(&scalar_ty) = param_scalar_types.get(arg_index) {
                self.coerce_literal_expression(
                    arg_handle,
                    &mut arg_expr,
                    ValueType::plain(scalar_ty),
                );
            }
            arguments.push(arg_expr);
        }
        let fields = vec![Vec::new(); arguments.len()];
        Ok(Some(Expression {
            call_context: None,
            kind: ExpressionKind::TheoremApplication {
                source: terminal_psi::TheoremSource::Formal(proof_position),
                arguments,
                fields,
                sums: Vec::new(),
                instantiation: Vec::new(),
            },
            result: None,
            source,
        }))
    }

    fn lower_runtime_value_static_arg(
        &mut self,
        static_arg: &syntax_trees::expression::StaticMachineArgument,
        expected_type: Option<ValueType>,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        if let Some(const_lit) = &static_arg.const_literal {
            let is_signed = matches!(
                expected_type,
                Some(ValueType::Scalar(ScalarType::Integer(int_ty), _))
                    if int_ty.sign() == IntegerSign::Signed
            );
            let int_val = if is_signed || const_lit.is_negative() {
                IntegerValue::Signed(i128::from(const_lit.value_i64().ok_or_else(|| {
                    refuse(
                        self.machine_id,
                        Construct::Machine,
                        Unserved::Expression("signed value generic literal out of range"),
                    )
                })?))
            } else {
                IntegerValue::Unsigned(u128::from(const_lit.value_u64().ok_or_else(|| {
                    refuse(
                        self.machine_id,
                        Construct::Machine,
                        Unserved::Expression("unsigned value generic literal out of range"),
                    )
                })?))
            };
            return Ok(Expression {
                call_context: None,
                kind: ExpressionKind::Integer(int_val),
                result: expected_type,
                source,
            });
        }
        if static_arg.type_reference.is_valid()
            && let syntax_trees::types::TypeReferenceNode::ConstExpression(expr_handle) = self
                .context
                .syntax
                .type_references
                .type_reference(static_arg.type_reference)
        {
            return self.lower_expression(*expr_handle);
        }
        let members: Vec<String> = if let Some(proj) = &static_arg.evidence_projection {
            vec![
                proj.term.as_str(self.context.syntax).to_owned(),
                proj.member.as_str(self.context.syntax).to_owned(),
            ]
        } else {
            static_arg
                .selected_members(self.context.syntax)
                .map(|ident| ident.as_str(self.context.syntax).to_owned())
                .collect()
        };
        if let Some(root_name) = members.first() {
            if let Some(slot) = self.scope.lookup_name(root_name) {
                let mut current_ty = self.scope.slots.get(slot).copied();
                let mut expr = Expression {
                    call_context: None,
                    kind: ExpressionKind::Slot(slot),
                    result: current_ty,
                    source,
                };
                for field_name in members.iter().skip(1) {
                    let Some(ValueType::Record(record_id, _, _)) = current_ty else {
                        return Err(refuse(
                            self.machine_id,
                            Construct::Machine,
                            Unserved::Expression(
                                "non-record base in runtime value generic projection",
                            ),
                        ));
                    };
                    let field_index = self
                        .context
                        .record_metadata_for(record_id)
                        .and_then(|meta| {
                            meta.field_names.iter().position(|name| name == field_name)
                        })
                        .ok_or_else(|| {
                            refuse(
                                self.machine_id,
                                Construct::Machine,
                                Unserved::Expression(
                                    "unknown field in runtime value generic projection",
                                ),
                            )
                        })?;
                    current_ty = self
                        .context
                        .records
                        .get(record_id)
                        .and_then(|record| record.fields().get(field_index))
                        .map(|field| field.value_type);
                    expr = Expression {
                        call_context: None,
                        kind: ExpressionKind::Field {
                            base: Box::new(expr),
                            field: field_index,
                        },
                        result: current_ty,
                        source,
                    };
                }
                return Ok(expr);
            }
            if members.len() == 1
                && let Some(const_expr) =
                    self.lookup_const_generic_param(root_name, expected_type, source)?
            {
                return Ok(const_expr);
            }
        }
        Err(refuse(
            self.machine_id,
            Construct::Machine,
            Unserved::Expression("unresolved runtime value generic argument"),
        ))
    }

    fn lookup_const_generic_param(
        &mut self,
        ident_name: &str,
        result_type: Option<ValueType>,
        source: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        let param_names = self.effective_type_parameter_names();
        for (ordinal, (param_name, &raw_arg)) in param_names
            .iter()
            .zip(self.spec_type_args.iter())
            .enumerate()
        {
            if *param_name != ident_name {
                continue;
            }
            if let Some(&(_, override_val)) = self
                .context
                .active_const_overrides
                .iter()
                .find(|&&(ci, _)| ci == ordinal)
            {
                let Some(int_ty) = (match result_type.and_then(ValueType::scalar) {
                    Some(ScalarType::Integer(ty)) => Some(ty),
                    _ => IntegerType::new(IntegerSign::Unsigned, 64).ok(),
                }) else {
                    return Ok(None);
                };
                let integer_val = if int_ty.sign() == IntegerSign::Signed {
                    IntegerValue::Signed(i128::from(override_val as i64))
                } else {
                    IntegerValue::Unsigned(u128::from(override_val))
                };
                return Ok(Some(Expression {
                    call_context: None,
                    kind: ExpressionKind::Integer(integer_val),
                    result: Some(
                        result_type
                            .unwrap_or_else(|| ValueType::plain(ScalarType::Integer(int_ty))),
                    ),
                    source,
                }));
            }
            if let Some(const_id) = prepared_source::side_table::decode_spec_const_value(raw_arg)
                && let Some(cv) = self.context.prepared.const_value(const_id)
            {
                if let Some(expr) = self.lower_prepared_const(cv, result_type, source)? {
                    return Ok(Some(expr));
                }
                continue;
            }
            if (raw_arg & 0xc000_0000) == 0x4000_0000 {
                let matched_const_value = prepared_source::side_table::decode_spec_symbol(raw_arg)
                    .and_then(|symbol| self.context.item_for_symbol(symbol))
                    .and_then(|item| match self.context.syntax.items.item(item) {
                        syntax_trees::item::Item::Const(declaration) => Some(declaration.value()),
                        _ => None,
                    });
                if let Some(const_value_expr) = matched_const_value {
                    return self.lower_expression(const_value_expr).map(Some);
                }
                continue;
            }
            let raw_bits = if let Some(type_id) = TypeId::new(raw_arg)
                && let Some(row) = self.context.typed.type_pool.row(type_id)
                && row.kind == typed_trees::side_table::TypeKind::ConstInteger
            {
                u64::from(row.data_second) | (u64::from(row.data_third) << 32)
            } else if let Some(type_id) = TypeId::new(raw_arg)
                && let Some(val) = self.context.resolve_const_type_arg_u64(type_id)
            {
                val
            } else {
                u64::from(raw_arg)
            };
            let Some(int_ty) = (match result_type.and_then(ValueType::scalar) {
                Some(ScalarType::Integer(ty)) => Some(ty),
                _ => IntegerType::new(IntegerSign::Unsigned, 64).ok(),
            }) else {
                return Ok(None);
            };
            let integer_val = if int_ty.sign() == IntegerSign::Signed {
                IntegerValue::Signed(i128::from(raw_bits as i64))
            } else {
                IntegerValue::Unsigned(u128::from(raw_bits))
            };
            return Ok(Some(Expression {
                call_context: None,
                kind: ExpressionKind::Integer(integer_val),
                result: Some(
                    result_type.unwrap_or_else(|| ValueType::plain(ScalarType::Integer(int_ty))),
                ),
                source,
            }));
        }
        Ok(None)
    }

    fn lower_prepared_integer(
        value: i128,
        default_sign: IntegerSign,
        result_type: Option<ValueType>,
        source: SourceOrigin,
    ) -> Option<Expression> {
        let carrier = result_type.unwrap_or_else(|| {
            let default_type = IntegerType::new(default_sign, 64).expect("64-bit integer");
            ValueType::plain(ScalarType::Integer(default_type))
        });
        let (kind, result) = match carrier.scalar()? {
            scalar @ ScalarType::IeeeFloat(format) => {
                let ieee = match format {
                    IeeeFloatFormat::Binary32 => IeeeFloatValue::Binary32((value as f32).to_bits()),
                    IeeeFloatFormat::Binary64 => IeeeFloatValue::Binary64((value as f64).to_bits()),
                };
                (ExpressionKind::Float(ieee), ValueType::plain(scalar))
            }
            ScalarType::Integer(integer_type) => {
                // Keep the operation when the folded result cannot inhabit this carrier.
                // An enclosing cast can still supply a signed type for `0 - 1`, while
                // unsigned subtraction must retain its exact arithmetic obligation.
                let integer = IntegerValue::for_sign(integer_type.sign(), value).ok()?;
                if !integer_type.admits(integer) {
                    return None;
                }
                (ExpressionKind::Integer(integer), carrier)
            }
            _ => return None,
        };
        Some(Expression {
            call_context: None,
            kind,
            result: Some(result),
            source,
        })
    }

    fn lower_prepared_const(
        &self,
        const_value: PreparedConstValue,
        result_type: Option<ValueType>,
        source: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        match const_value {
            PreparedConstValue::Uint(value) => Ok(Self::lower_prepared_integer(
                i128::from(value),
                IntegerSign::Unsigned,
                result_type,
                source,
            )),
            PreparedConstValue::Int(value) => Ok(Self::lower_prepared_integer(
                i128::from(value),
                IntegerSign::Signed,
                result_type,
                source,
            )),
            PreparedConstValue::Bool(value) => Ok(Some(Expression {
                call_context: None,
                kind: ExpressionKind::Boolean(value),
                result: Some(ValueType::plain(ScalarType::Boolean)),
                source,
            })),
            PreparedConstValue::FloatBits(bits) => {
                let format = match result_type.and_then(ValueType::scalar) {
                    Some(ScalarType::IeeeFloat(fmt)) => fmt,
                    _ => IeeeFloatFormat::Binary64,
                };
                let ieee = match format {
                    IeeeFloatFormat::Binary32 => {
                        IeeeFloatValue::Binary32((f64::from_bits(bits) as f32).to_bits())
                    }
                    IeeeFloatFormat::Binary64 => IeeeFloatValue::Binary64(bits),
                };
                Ok(Some(Expression {
                    call_context: None,
                    kind: ExpressionKind::Float(ieee),
                    result: Some(ValueType::plain(ScalarType::IeeeFloat(format))),
                    source,
                }))
            }
            PreparedConstValue::NullaryCase { .. } => Ok(None),
            PreparedConstValue::EvaluatedRef { index } => {
                let Some(expected_ty) = result_type else {
                    return Ok(None);
                };
                Ok(self.lower_constant_payload(index, expected_ty, source))
            }
        }
    }

    fn lower_constant_payload(
        &self,
        index: u32,
        expected: ValueType,
        source: SourceOrigin,
    ) -> Option<Expression> {
        use prepared_source::side_table::PreparedPayload;
        let nested = |value, ty| {
            self.lower_prepared_const(value, Some(ty), source)
                .ok()
                .flatten()
        };
        let kind = match self.context.prepared.payload(index)? {
            PreparedPayload::Word(word) => {
                let integer = expected.scalar()?.as_integer()?;
                let value = match integer.sign() {
                    IntegerSign::Signed => i128::from(*word),
                    IntegerSign::Unsigned => i128::from(word.cast_unsigned()),
                };
                return Self::lower_prepared_integer(value, integer.sign(), Some(expected), source);
            }
            PreparedPayload::Signed(number) => {
                return Self::lower_prepared_integer(
                    *number,
                    IntegerSign::Signed,
                    Some(expected),
                    source,
                );
            }
            PreparedPayload::Unsigned(number) => {
                let integer = expected.scalar()?.as_integer()?;
                let value = match integer.sign() {
                    IntegerSign::Unsigned => IntegerValue::Unsigned(*number),
                    IntegerSign::Signed => IntegerValue::Signed(i128::try_from(*number).ok()?),
                };
                if !integer.admits(value) {
                    return None;
                }
                ExpressionKind::Integer(value)
            }
            PreparedPayload::Bytes(bytes) => {
                if let ValueType::Record(record, ..) = expected
                    && let StorageShape::FixedArray {
                        element,
                        qualification,
                        length,
                    } = self.context.records.get(record)?.shape
                {
                    let element_type =
                        element_value_type_for_record(self.context, element, qualification)?;
                    let integer = element_type.scalar()?.as_integer()?;
                    if integer.sign() != IntegerSign::Unsigned
                        || integer.bits() != Some(8)
                        || !matches!(length, terminal_psi::ArrayExtent::Literal(count) if count as usize == bytes.len())
                    {
                        return None;
                    }
                    let elements = bytes
                        .iter()
                        .map(|byte| {
                            nested(PreparedConstValue::Uint(u64::from(*byte)), element_type)
                        })
                        .collect::<Option<_>>()?;
                    ExpressionKind::Array { elements }
                } else {
                    ExpressionKind::ByteLiteral(bytes.to_vec())
                }
            }
            PreparedPayload::Record {
                owner,
                application,
                name,
                fields,
            } => {
                let ValueType::Record(record, ..) = expected else {
                    return None;
                };
                let definition = self.context.records.get(record)?;
                let metadata = self.context.record_metadata_for(record)?;
                let StorageShape::Record(declarations) = &definition.shape else {
                    return None;
                };
                if fields.len() != declarations.len() || metadata.field_names.len() != fields.len()
                {
                    return None;
                }
                // The ordinary constructor supplies erased witnesses and
                // establishes indexed invariants at the construction site.
                if !definition.erased.is_empty() || !definition.requires.is_empty() {
                    return None;
                }
                if let Some(application) = application
                    && self.context.record_for_type(*application) != Some(record)
                {
                    return None;
                }
                if let Some(owner) = owner {
                    if metadata.owner?.raw() != owner.arena_index() {
                        return None;
                    }
                } else if definition.identity != *name {
                    return None;
                }
                let mut lowered = Vec::with_capacity(fields.len());
                for (field, value) in fields {
                    let ordinal = metadata
                        .field_names
                        .iter()
                        .position(|known| known == field)?;
                    if lowered.iter().any(|(prior, _)| *prior == ordinal) {
                        return None;
                    }
                    lowered.push((
                        ordinal,
                        nested(*value, declarations.get(ordinal)?.value_type)?,
                    ));
                }
                ExpressionKind::Record {
                    mutable_omission: None,
                    package_witnesses: Vec::new(),
                    erased: Vec::new(),
                    fields: lowered,
                }
            }
            PreparedPayload::Array(values) => {
                let ValueType::Record(record, ..) = expected else {
                    return None;
                };
                let StorageShape::FixedArray {
                    element,
                    qualification,
                    length,
                } = self.context.records.get(record)?.shape
                else {
                    return None;
                };
                if !matches!(length, terminal_psi::ArrayExtent::Literal(count) if count as usize == values.len())
                {
                    return None;
                }
                let element_type =
                    element_value_type_for_record(self.context, element, qualification)?;
                let elements = values
                    .iter()
                    .map(|value| nested(*value, element_type))
                    .collect::<Option<_>>()?;
                ExpressionKind::Array { elements }
            }
            PreparedPayload::Receipt
            | PreparedPayload::DeferredLayout { .. }
            | PreparedPayload::Case { .. } => return None,
        };
        Some(Expression {
            call_context: None,
            kind,
            result: Some(expected),
            source,
        })
    }

    fn resolve_type_operand_for_equality(
        &self,
        handle: ExpressionHandle,
    ) -> Option<(TypeId, bool)> {
        match self.context.syntax.expressions.expression(handle) {
            ExpressionNode::TypeExpression(type_ref) => {
                let raw = self.context.type_reference_type(*type_ref)?;
                Some((
                    substitute_generic_param_type(self.context, raw, self.spec_type_args),
                    true,
                ))
            }
            ExpressionNode::Name { members, .. } => {
                let idents = self
                    .context
                    .syntax
                    .expressions
                    .identifier_path_members(*members);
                if idents.len() == 1 {
                    let name = idents[0].as_str(self.context.syntax);
                    let param_names = self.effective_type_parameter_names();
                    if let Some(ordinal) = param_names.iter().position(|&p| p == name)
                        && let Some(&raw_arg) = self.spec_type_args.get(ordinal)
                        && (raw_arg & 0xC000_0000) == 0
                        && let Some(bound_ty) = TypeId::new(raw_arg)
                    {
                        return Some((bound_ty, true));
                    }
                    let primitive = match name {
                        "bool" => Some(TypeId::BOOL),
                        "i8" => Some(TypeId::I8),
                        "i16" => Some(TypeId::I16),
                        "i32" => Some(TypeId::I32),
                        "i64" => Some(TypeId::I64),
                        "u8" => Some(TypeId::U8),
                        "u16" => Some(TypeId::U16),
                        "u32" => Some(TypeId::U32),
                        "u64" => Some(TypeId::U64),
                        "f32" => Some(TypeId::F32),
                        "f64" => Some(TypeId::F64),
                        "address" => Some(TypeId::ADDRESS),
                        _ => None,
                    };
                    if let Some(prim_ty) = primitive {
                        return Some((prim_ty, false));
                    }
                }
                if let Some(symbol) = self
                    .context
                    .resolved
                    .expression_symbol(self.context.dense_index, handle)
                    && let Some(operand) = self.context.data_type_for_symbol(symbol)
                {
                    return Some((operand, true));
                }
                if let Some(raw) = self
                    .context
                    .effective_expression_type(self.active_spec, handle)
                {
                    return Some((
                        substitute_generic_param_type(self.context, raw, self.spec_type_args),
                        false,
                    ));
                }
                None
            }
            _ => None,
        }
    }

    fn try_lower_type_equality_binary(
        &self,
        operator: BinaryOperator,
        left: ExpressionHandle,
        right: ExpressionHandle,
        source: SourceOrigin,
    ) -> Option<Expression> {
        if self.spec_type_args.is_empty() {
            return None;
        }
        let (left_ty, left_is_type) = self.resolve_type_operand_for_equality(left)?;
        let (right_ty, right_is_type) = self.resolve_type_operand_for_equality(right)?;
        if !left_is_type && !right_is_type {
            return None;
        }
        let equal = left_ty == right_ty;
        let holds = match operator {
            BinaryOperator::Equal => equal,
            BinaryOperator::NotEqual => !equal,
            _ => return None,
        };
        Some(Expression {
            call_context: None,
            kind: ExpressionKind::Boolean(holds),
            result: Some(ValueType::plain(ScalarType::Boolean)),
            source,
        })
    }

    fn is_required_stage_05_const_site(
        &self,
        handle: ExpressionHandle,
        node: &ExpressionNode,
    ) -> bool {
        match node {
            ExpressionNode::Name { .. } => true,
            ExpressionNode::Call(_) => matches!(
                self.context
                    .resolved
                    .call_route_for_expression(self.context.dense_index, handle)
                    .map(|route| route.kind),
                Some(symbol_resolved_trees::side_table::CallRouteKind::DataLayout(_))
            ),
            _ => false,
        }
    }

    fn is_compile_time_type_guard(&self, handle: ExpressionHandle) -> bool {
        if self.spec_type_args.is_empty() {
            return false;
        }
        match self.context.syntax.expressions.expression(handle) {
            ExpressionNode::Binary(binary)
                if matches!(
                    binary.operator,
                    BinaryOperator::Equal | BinaryOperator::NotEqual
                ) =>
            {
                self.try_lower_type_equality_binary(
                    binary.operator,
                    binary.left,
                    binary.right,
                    self.origin_for_expression(handle),
                )
                .is_some()
            }
            ExpressionNode::Binary(binary)
                if matches!(binary.operator, BinaryOperator::And | BinaryOperator::Or) =>
            {
                self.is_compile_time_type_guard(binary.left)
                    && self.is_compile_time_type_guard(binary.right)
            }
            ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::LogicalNot => {
                self.is_compile_time_type_guard(unary.operand)
            }
            ExpressionNode::Block(block)
                if block.statements.is_empty() && block.tail.is_valid() =>
            {
                self.is_compile_time_type_guard(block.tail)
            }
            _ => false,
        }
    }

    fn reflection_info_type(
        &mut self,
        intrinsic: symbol_resolved_trees::side_table::IntrinsicDeclaration,
        call_expression: ExpressionHandle,
    ) -> Checked<ValueType> {
        let missing = || {
            refuse(
                self.machine_id,
                Construct::Machine,
                Unserved::Call("reflection description definition not found"),
            )
        };
        let caller_is_build = call_expression.is_valid()
            && self.context.resolved.build_sources.contains(
                &self
                    .context
                    .syntax
                    .expressions
                    .source_span(call_expression)
                    .source_id,
            );
        let primitive_source = self
            .context
            .effective_expression_symbol(self.active_spec, call_expression)
            .and_then(|symbol| self.context.item_for_symbol(symbol.raw()))
            .and_then(|item| match self.context.syntax.items.item(item) {
                syntax_trees::item::Item::Machine(machine) => {
                    Some(machine.name.source_span().source_id)
                }
                _ => None,
            });
        let mut candidates: Vec<(
            u32,
            syntax_trees::declarations::ItemHandle,
            source_text::SourceId,
        )> = self
            .context
            .resolved
            .intrinsics
            .iter()
            .filter_map(|&(symbol, kind)| {
                if kind != intrinsic {
                    return None;
                }
                let item = self.context.item_for_symbol(symbol.raw())?;
                let syntax_trees::item::Item::Data(definition) =
                    self.context.syntax.items.item(item)
                else {
                    return None;
                };
                let def_source = definition.name.source_span().source_id;
                if self.context.resolved.build_sources.contains(&def_source) != caller_is_build {
                    return None;
                }
                Some((symbol.raw(), item, def_source))
            })
            .collect();
        if candidates.len() > 1
            && let Some(target_source) = primitive_source
        {
            candidates.retain(|&(_, _, def_source)| def_source == target_source);
        }
        if candidates.len() != 1 {
            return Err(missing());
        }
        let (field_info_symbol, field_info_item, _) = candidates[0];
        let syntax_trees::item::Item::Data(field_info_def) =
            self.context.syntax.items.item(field_info_item)
        else {
            return Err(missing());
        };
        let field_info_record_id = match self.context.record_for_symbol(field_info_symbol) {
            Some(existing) => existing,
            None => self.context.materialize_data_record(
                self.machine_id,
                field_info_symbol,
                field_info_def,
                &[],
                &[],
                None,
            )?,
        };
        Ok(ValueType::record(field_info_record_id))
    }

    fn try_lower_reflection_field_visit(
        &mut self,
        expr_handle: ExpressionHandle,
        out: &mut Vec<Statement>,
    ) -> Checked<bool> {
        let ExpressionNode::Call(ref call) =
            *self.context.syntax.expressions.expression(expr_handle)
        else {
            return Ok(false);
        };
        let ExpressionNode::Name {
            ref application, ..
        } = *self.context.syntax.expressions.expression(call.callee)
        else {
            return Ok(false);
        };
        use symbol_resolved_trees::side_table::IntrinsicDeclaration as Intrinsic;
        let Some(primitive) = self
            .context
            .effective_expression_symbol(self.active_spec, expr_handle)
            .and_then(|symbol| self.context.resolved.intrinsic(symbol.raw()))
        else {
            return Ok(false);
        };
        let static_args: &[syntax_trees::expression::StaticMachineArgument] =
            if !call.machine_arguments.is_empty() {
                &call.machine_arguments
            } else if let Some(app) = application.as_deref() {
                &app.arguments
            } else {
                &[]
            };
        let (include_erased, runtime_value_access) = match primitive {
            Intrinsic::InspectRecordFields => (true, None),
            Intrinsic::VisitRuntimeFields => (false, Some(language_core::ReferenceAccess::Shared)),
            Intrinsic::VisitRuntimeFieldsMut => {
                (false, Some(language_core::ReferenceAccess::Mutable))
            }
            Intrinsic::VisitActiveFields | Intrinsic::VisitActiveFieldsMut => {
                let access = if primitive == Intrinsic::VisitActiveFieldsMut {
                    language_core::ReferenceAccess::Mutable
                } else {
                    language_core::ReferenceAccess::Shared
                };
                self.lower_active_visit(expr_handle, call, static_args, access, out)?;
                return Ok(true);
            }
            _ => return Ok(false),
        };
        if static_args.len() < 2 {
            return Err(refuse(
                self.machine_id,
                Construct::Machine,
                Unserved::Call(
                    "reflection field visitation requires <Subject, Visitor> static arguments",
                ),
            ));
        }
        let subject_arg = &static_args[0];
        let subject = self
            .context
            .resolved
            .static_argument_symbol(self.context.dense_index, subject_arg)
            .and_then(|symbol| self.context.item_for_symbol(symbol.raw()))
            .map(|item| self.context.syntax.items.item(item));
        let Some(syntax_trees::item::Item::Data(subject_def)) = subject else {
            return Err(refuse(
                self.machine_id,
                Construct::Machine,
                Unserved::Call("reflection field visitation subject must name a record type"),
            ));
        };
        let subject_name = subject_def.name.as_str(self.context.syntax).to_owned();
        let subject_members = self.context.syntax.items.data_members(subject_def.members);
        if subject_members
            .iter()
            .any(|m| matches!(m, syntax_trees::item::DataMember::Variant(_)))
        {
            return Err(refuse(
                self.machine_id,
                Construct::Machine,
                Unserved::Call("reflection field visitation does not accept sum types"),
            ));
        }

        let field_info_ty = self.reflection_info_type(Intrinsic::FieldInfo, expr_handle)?;
        let str_ty = self
            .context
            .lower_type(self.machine_id, TypeId::STR, &[])?
            .ok_or_else(|| {
                refuse(
                    self.machine_id,
                    Construct::Machine,
                    Unserved::Type("reflection byte slice type unavailable"),
                )
            })?;
        let visitor_symbol_id = self
            .context
            .dense_index
            .expression_slot(expr_handle)
            .and_then(|slot| self.context.typed.visitors(slot))
            .ok_or_else(|| {
                refuse(
                    self.machine_id,
                    Construct::Machine,
                    Unserved::Call("unresolved reflection visitor"),
                )
            })?
            .field_symbol;
        // Lower runtime arguments once.
        let arg_handles: Vec<ExpressionHandle> = self
            .context
            .syntax
            .expressions
            .expression_handles(call.arguments)
            .to_vec();
        let source = self.origin_for_expression(expr_handle);
        let (value_place_opt, context_expr) = match runtime_value_access {
            None => {
                if arg_handles.len() != 1 {
                    return Err(refuse(
                        self.machine_id,
                        Construct::Machine,
                        Unserved::Call("inspect_record_fields requires exactly 1 runtime argument"),
                    ));
                }
                (None, self.lower_expression(arg_handles[0])?)
            }
            Some(_) => {
                if arg_handles.len() != 2 {
                    return Err(refuse(
                        self.machine_id,
                        Construct::Machine,
                        Unserved::Call("visit_runtime_fields requires exactly 2 runtime arguments"),
                    ));
                }
                let raw_val = self.lower_expression(arg_handles[0])?;
                let val_place = match raw_val.kind {
                    ExpressionKind::Borrow { place, .. } => *place,
                    _ => raw_val,
                };
                let ctx_expr = self.lower_expression(arg_handles[1])?;
                (Some(val_place), ctx_expr)
            }
        };

        // Snapshot field metadata to avoid holding immutable borrows on self.context during lowering.
        let mut field_entries = Vec::new();
        let mut runtime_index = 0usize;
        for (decl_pos, member) in subject_members.iter().enumerate() {
            let syntax_trees::item::DataMember::Field(field) = member else {
                continue;
            };
            let is_erased = field.relevance == language_core::BindingRelevance::Erased;
            let field_ty = self
                .context
                .type_reference_type(field.type_reference)
                .ok_or_else(|| {
                    refuse(
                        self.machine_id,
                        Construct::Machine,
                        Unserved::Type("reflection subject field missing TypeId"),
                    )
                })?;
            let cur_runtime_index = runtime_index;
            if !is_erased {
                runtime_index += 1;
            }
            if !include_erased && is_erased {
                continue;
            }
            field_entries.push((
                decl_pos,
                cur_runtime_index,
                field.name.as_str(self.context.syntax).to_owned(),
                field.identity,
                is_erased,
                field_ty,
                self.context
                    .format_schema_type_reference(field.type_reference),
            ));
        }

        for (decl_pos, rt_index, field_name, stable_number, is_erased, field_ty, qualified_type) in
            field_entries
        {
            let visitor_machine_id = self
                .context
                .prepared
                .find_specialization(visitor_symbol_id, &[field_ty.raw()])
                .and_then(|spec_id| self.context.machine_for_spec(spec_id))
                .or_else(|| {
                    self.context
                        .prepared
                        .find_specialization(visitor_symbol_id, &[])
                        .and_then(|spec_id| self.context.machine_for_spec(spec_id))
                })
                .or_else(|| self.context.machine_for_symbol(visitor_symbol_id))
                .ok_or_else(|| {
                    refuse(
                        self.machine_id,
                        Construct::Machine,
                        Unserved::Call(
                            "reflection visitor specialization not found for field type",
                        ),
                    )
                })?;

            let member_identity = format!("{subject_name}.{field_name}");
            let field_info_expr = active_visitation::Description {
                owner: &subject_name,
                name: &field_name,
                identity: &member_identity,
                position: decl_pos,
                number: stable_number,
                bytes: str_ty,
                source,
            }
            .record(field_info_ty, Some(("", &qualified_type, is_erased)));
            let info_slot = self.scope.push_local(
                field_info_ty,
                None,
                format!("__reflect_field_info_{decl_pos}"),
            );
            out.push(Statement::Bind {
                slot: info_slot,
                value: field_info_expr,
            });
            let info_borrow = Expression {
                call_context: None,
                kind: ExpressionKind::Borrow {
                    access: language_core::ReferenceAccess::Shared,
                    place: Box::new(Expression {
                        call_context: None,
                        kind: ExpressionKind::Slot(info_slot),
                        result: Some(field_info_ty),
                        source,
                    }),
                    home: None,
                    window: None,
                },
                result: Some(field_info_ty),
                source,
            };

            let mut call_args = Vec::with_capacity(3);
            let ctx_arg = if matches!(context_expr.kind, ExpressionKind::Borrow { .. }) {
                context_expr.clone()
            } else {
                Expression {
                    call_context: None,
                    kind: ExpressionKind::Borrow {
                        access: language_core::ReferenceAccess::Mutable,
                        place: Box::new(context_expr.clone()),
                        home: None,
                        window: None,
                    },
                    result: context_expr.result,
                    source,
                }
            };
            call_args.push(ctx_arg);
            call_args.push(info_borrow);

            if let (Some(val_place), Some(field_access)) =
                (value_place_opt.as_ref(), runtime_value_access)
            {
                let lowered_field_ty = self
                    .context
                    .lower_type(self.machine_id, field_ty, self.spec_type_args)?
                    .ok_or_else(|| {
                        refuse(
                            self.machine_id,
                            Construct::Machine,
                            Unserved::Type("reflection visited field has unit type"),
                        )
                    })?;
                let field_proj = Expression {
                    call_context: None,
                    kind: ExpressionKind::Field {
                        base: Box::new(val_place.clone()),
                        field: rt_index,
                    },
                    result: Some(lowered_field_ty),
                    source,
                };
                let home = match lowered_field_ty {
                    ValueType::Scalar(scalar, qualification) => {
                        Some(self.context.scalar_home_identity(scalar, qualification))
                    }
                    _ => None,
                };
                call_args.push(Expression {
                    call_context: None,
                    kind: ExpressionKind::Borrow {
                        access: field_access,
                        place: Box::new(field_proj),
                        home,
                        window: None,
                    },
                    result: Some(lowered_field_ty),
                    source,
                });
            }

            out.push(Statement::Evaluate {
                expression: Expression {
                    call_context: None,
                    kind: ExpressionKind::Call {
                        callee: CallTarget::Machine(visitor_machine_id),
                        required_contract: None,
                        static_reach_binding: None,
                        static_reach_arguments: Vec::new(),
                        forwarded_binders: Vec::new(),
                        proof_arguments: Vec::new(),
                        arguments: call_args,
                        designated: None,
                    },
                    result: None,
                    source,
                },
                discards_result: true,
            });
        }
        Ok(true)
    }

    fn try_lower_activation_claim_call(
        &mut self,
        handle: ExpressionHandle,
        call: &syntax_trees::expression::TableCallExpression,
        result_type: Option<ValueType>,
        expected: Option<ValueType>,
        source: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        let target_symbol = self
            .context
            .effective_expression_symbol(self.active_spec, handle)
            .or_else(|| {
                call.callee
                    .is_valid()
                    .then(|| {
                        self.context
                            .effective_expression_symbol(self.active_spec, call.callee)
                    })
                    .flatten()
            });
        let Some(sym) = target_symbol else {
            return Ok(None);
        };
        let Some(item_handle) = self.context.item_for_symbol(sym.raw()) else {
            return Ok(None);
        };
        let syntax_trees::item::Item::Machine(machine_decl) =
            self.context.syntax.items.item(item_handle)
        else {
            return Ok(None);
        };
        if !machine_decl.boundary {
            return Ok(None);
        }
        let is_activation_module = self
            .context
            .sources
            .and_then(|sources| sources.get(machine_decl.name.source_span().source_id))
            .is_some_and(|file| {
                file.origin == source_admission::SourceOrigin::Toolchain
                    && file
                        .path
                        .to_string_lossy()
                        .replace('\\', "/")
                        .ends_with("concurrency/activation.omg")
            });
        if !is_activation_module {
            return Ok(None);
        }
        let decl_name = machine_decl.name.as_str(self.context.syntax);
        let arg_handles: Vec<ExpressionHandle> = self
            .context
            .syntax
            .expressions
            .expression_handles(call.arguments)
            .to_vec();
        match decl_name {
            "Activation::try_claim" => {
                let [committed_arg] = arg_handles.as_slice() else {
                    return Err(refuse(
                        self.machine_id,
                        Construct::Machine,
                        Unserved::Call(
                            "Activation::try_claim requires one committed-length argument",
                        ),
                    ));
                };
                let static_args = if !call.machine_arguments.is_empty() {
                    &call.machine_arguments[..]
                } else if call.callee.is_valid()
                    && let ExpressionNode::Name {
                        application: Some(app),
                        ..
                    } = self.context.syntax.expressions.expression(call.callee)
                {
                    &app.arguments[..]
                } else {
                    &[]
                };
                let [bound_arg] = static_args else {
                    return Err(refuse(
                        self.machine_id,
                        Construct::Machine,
                        Unserved::Call(
                            "Activation::try_claim requires one closed const Bound argument",
                        ),
                    ));
                };
                let Some(bound) = bound_arg
                    .const_literal
                    .as_ref()
                    .and_then(|lit| lit.value_u64())
                else {
                    return Err(refuse(
                        self.machine_id,
                        Construct::Machine,
                        Unserved::Call("Activation::try_claim requires a closed integer Bound"),
                    ));
                };
                let u64_ty = ValueType::plain(ScalarType::Integer(
                    IntegerType::new(IntegerSign::Unsigned, 64).expect("u64"),
                ));
                let committed = self.lower_expression_into(
                    *committed_arg,
                    syntax_trees::types::TypeReferenceHandle::invalid(),
                    Some(u64_ty),
                    false,
                )?;
                let backing = self.context.intern_bounded_owned_bytes_record(bound);
                let attempt_ty = result_type.or(expected).ok_or_else(|| {
                    refuse(
                        self.machine_id,
                        Construct::Machine,
                        Unserved::Call(
                            "Activation::try_claim missing ActivationClaimAttempt result type",
                        ),
                    )
                })?;
                Ok(Some(Expression {
                    call_context: None,
                    source,
                    result: Some(attempt_ty),
                    kind: ExpressionKind::EstablishActivationClaim {
                        bound,
                        committed: Box::new(committed),
                        backing,
                    },
                }))
            }
            "ActivationClaim::release" => {
                let [claim_arg] = arg_handles.as_slice() else {
                    return Err(refuse(
                        self.machine_id,
                        Construct::Machine,
                        Unserved::Call("ActivationClaim::release requires one claim argument"),
                    ));
                };
                let claim = self.lower_expression(*claim_arg)?;
                Ok(Some(Expression {
                    call_context: None,
                    source,
                    result: None,
                    kind: ExpressionKind::ReleaseActivationClaim {
                        claim: Box::new(claim),
                    },
                }))
            }
            "ActivationClaim::bytes" => {
                let [claim_arg] = arg_handles.as_slice() else {
                    return Err(refuse(
                        self.machine_id,
                        Construct::Machine,
                        Unserved::Call(
                            "ActivationClaim::bytes requires one borrowed claim argument",
                        ),
                    ));
                };
                let place_expr = match self
                    .context
                    .syntax
                    .expressions
                    .expression(*claim_arg)
                    .clone()
                {
                    ExpressionNode::Borrow(borrow)
                        if borrow.access == language_core::ReferenceAccess::Mutable =>
                    {
                        self.lower_expression(borrow.target)?
                    }
                    _ => self.lower_expression(*claim_arg)?,
                };
                let u8_ty = self.context.intern_scalar_element_record(
                    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).expect("u8")),
                    crate::body::Qualification::NONE,
                );
                let view_record = self.context.intern_collection_view_record(
                    u8_ty,
                    crate::body::Qualification::NONE,
                    terminal_psi::StructuralAccess::MutableBorrow,
                );
                let view_ty = result_type
                    .or(expected)
                    .unwrap_or_else(|| ValueType::record(view_record));
                Ok(Some(Expression {
                    call_context: None,
                    source,
                    result: Some(view_ty),
                    kind: ExpressionKind::CollectionView {
                        base: Box::new(place_expr),
                        access: language_core::ReferenceAccess::Mutable,
                        element: u8_ty,
                        contract: None,
                    },
                }))
            }
            _ => Ok(None),
        }
    }

    fn is_native_borrow_call_expr(&self, expr_handle: ExpressionHandle) -> bool {
        let ExpressionNode::Call(call) = self.context.syntax.expressions.expression(expr_handle)
        else {
            return false;
        };
        let target_symbol = self
            .context
            .effective_expression_symbol(self.active_spec, expr_handle)
            .or_else(|| {
                call.callee
                    .is_valid()
                    .then(|| {
                        self.context
                            .effective_expression_symbol(self.active_spec, call.callee)
                    })
                    .flatten()
            });
        let Some(sym) = target_symbol else {
            return false;
        };
        let Some(item_handle) = self.context.item_for_symbol(sym.raw()) else {
            return false;
        };
        let syntax_trees::item::Item::Machine(machine_decl) =
            self.context.syntax.items.item(item_handle)
        else {
            return false;
        };
        let is_unsafe_module = self
            .context
            .sources
            .and_then(|sources| sources.get(machine_decl.name.source_span().source_id))
            .is_some_and(|file| {
                file.origin == source_admission::SourceOrigin::Toolchain
                    && file
                        .path
                        .to_string_lossy()
                        .replace('\\', "/")
                        .ends_with("memory/unsafe.omg")
            });
        is_unsafe_module
            && matches!(
                machine_decl.name.as_str(self.context.syntax),
                "borrow_at"
                    | "borrow_mutable_at"
                    | "borrow_slice_at"
                    | "borrow_slice_mut_at"
                    | "upgrade_mutability"
            )
    }

    fn try_lower_native_borrow_call(
        &mut self,
        handle: ExpressionHandle,
        call: &syntax_trees::expression::TableCallExpression,
        result_type: Option<ValueType>,
        expected: Option<ValueType>,
        source: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        use language_core::sealed_intrinsics::NativeBorrow;

        let target_symbol = self
            .context
            .effective_expression_symbol(self.active_spec, handle)
            .or_else(|| {
                call.callee
                    .is_valid()
                    .then(|| {
                        self.context
                            .effective_expression_symbol(self.active_spec, call.callee)
                    })
                    .flatten()
            });
        let Some(sym) = target_symbol else {
            return Ok(None);
        };
        let Some(item_handle) = self.context.item_for_symbol(sym.raw()) else {
            return Ok(None);
        };
        let syntax_trees::item::Item::Machine(machine_decl) =
            self.context.syntax.items.item(item_handle)
        else {
            return Ok(None);
        };
        let is_unsafe_module = self
            .context
            .sources
            .and_then(|sources| sources.get(machine_decl.name.source_span().source_id))
            .is_some_and(|file| {
                file.origin == source_admission::SourceOrigin::Toolchain
                    && file
                        .path
                        .to_string_lossy()
                        .replace('\\', "/")
                        .ends_with("memory/unsafe.omg")
            });
        if !is_unsafe_module {
            return Ok(None);
        }
        let operation = match machine_decl.name.as_str(self.context.syntax) {
            "borrow_at" => NativeBorrow::SharedAt,
            "borrow_mutable_at" => NativeBorrow::MutableAt,
            "borrow_slice_at" => NativeBorrow::SharedSliceAt,
            "borrow_slice_mut_at" => NativeBorrow::MutableSliceAt,
            "upgrade_mutability" => NativeBorrow::Upgrade,
            _ => return Ok(None),
        };
        let services: Vec<semantic_vocabulary::ServiceReachId> = self
            .context
            .lower_service_reaches(machine_decl.service_reaches)
            .into_iter()
            .map(|id| semantic_vocabulary::ServiceReachId(id.get() as u32))
            .collect();
        let arg_handles: Vec<ExpressionHandle> = self
            .context
            .syntax
            .expressions
            .expression_handles(call.arguments)
            .to_vec();
        let (operand, element_count) = match operation {
            NativeBorrow::SharedSliceAt | NativeBorrow::MutableSliceAt => {
                let [addr_arg, count_arg] = arg_handles.as_slice() else {
                    return Err(refuse(
                        self.machine_id,
                        Construct::Machine,
                        Unserved::Call("native slice borrow requires address and element count"),
                    ));
                };
                let u64_ty = ValueType::plain(ScalarType::Integer(
                    IntegerType::new(IntegerSign::Unsigned, 64).expect("u64"),
                ));
                let operand = self.lower_expression_into(
                    *addr_arg,
                    syntax_trees::types::TypeReferenceHandle::invalid(),
                    Some(u64_ty),
                    false,
                )?;
                let count = self.lower_expression_into(
                    *count_arg,
                    syntax_trees::types::TypeReferenceHandle::invalid(),
                    Some(u64_ty),
                    false,
                )?;
                (operand, Some(Box::new(count)))
            }
            NativeBorrow::SharedAt | NativeBorrow::MutableAt => {
                let [addr_arg] = arg_handles.as_slice() else {
                    return Err(refuse(
                        self.machine_id,
                        Construct::Machine,
                        Unserved::Call("native borrow requires one address argument"),
                    ));
                };
                let operand = self.lower_expression(*addr_arg)?;
                (operand, None)
            }
            NativeBorrow::Upgrade => {
                let [ref_arg] = arg_handles.as_slice() else {
                    return Err(refuse(
                        self.machine_id,
                        Construct::Machine,
                        Unserved::Call("upgrade_mutability requires one shared reference argument"),
                    ));
                };
                let mut operand = self.lower_expression(*ref_arg)?;
                let needs_ref_wrap = !matches!(
                    operand.result,
                    Some(ValueType::Record(rec_id, _, _))
                        if matches!(
                            self.context.records.get(rec_id).map(|r| &r.shape),
                            Some(
                                StorageShape::Reference { .. }
                                    | StorageShape::ByteSequence(_)
                                    | StorageShape::ElementView { .. }
                            )
                        )
                );
                if needs_ref_wrap && let Some(op_ty) = operand.result {
                    let ref_rec = self.context.intern_reference_record(
                        self.machine_id,
                        op_ty,
                        terminal_psi::StructuralAccess::SharedBorrow,
                    )?;
                    operand = Expression {
                        call_context: None,
                        source: operand.source,
                        result: Some(ValueType::record(ref_rec)),
                        kind: ExpressionKind::Borrow {
                            access: language_core::ReferenceAccess::Shared,
                            place: Box::new(operand),
                            home: None,
                            window: None,
                        },
                    };
                }
                (operand, None)
            }
        };
        let raw_result = expected.or(result_type).ok_or_else(|| {
            refuse(
                self.machine_id,
                Construct::Machine,
                Unserved::Call("native borrow missing result type"),
            )
        })?;
        let resolved_result = match raw_result {
            ValueType::Record(rec_id, _, _)
                if matches!(
                    self.context.records.get(rec_id).map(|r| &r.shape),
                    Some(
                        StorageShape::Reference { .. }
                            | StorageShape::ByteSequence(_)
                            | StorageShape::ElementView { .. }
                    )
                ) =>
            {
                raw_result
            }
            other => {
                let access = if operation.is_shared() {
                    terminal_psi::StructuralAccess::SharedBorrow
                } else {
                    terminal_psi::StructuralAccess::MutableBorrow
                };
                let ref_rec =
                    self.context
                        .intern_reference_record(self.machine_id, other, access)?;
                ValueType::record(ref_rec)
            }
        };
        Ok(Some(Expression {
            call_context: None,
            source,
            result: Some(resolved_result),
            kind: ExpressionKind::NativeBorrow {
                operation,
                operand: Box::new(operand),
                element_count,
                services,
            },
        }))
    }

    fn try_lower_storage_location_call(
        &mut self,
        handle: ExpressionHandle,
        call: &syntax_trees::expression::TableCallExpression,
        result_type: Option<ValueType>,
        source: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        let Some((query, operand)) = super::storage_location_operand(self.context, handle, call)
        else {
            return Ok(None);
        };
        use terminal_psi::StorageLocationQuery;

        let argument = self.lower_expression(operand)?;
        let invalid = || {
            crate::reject(
                self.machine_id,
                source,
                "address_of needs an ordinary reference to addressable storage",
            )
        };
        let place = match argument.kind {
            ExpressionKind::Borrow { place, .. } => *place,
            ExpressionKind::Slot(slot) if self.scope.is_borrowed(slot) => argument,
            _ => {
                if let Some(ValueType::Record(record, qualification, _)) = argument.result
                    && let Some(StorageShape::Reference { referent, .. }) =
                        self.context.records.get(record).map(|row| &row.shape)
                {
                    Expression {
                        call_context: None,
                        source: argument.source,
                        result: Some(
                            element_value_type_for_record(self.context, *referent, qualification)
                                .ok_or_else(invalid)?,
                        ),
                        kind: ExpressionKind::Referent(Box::new(argument)),
                    }
                } else if query == StorageLocationQuery::Alignment {
                    argument
                } else {
                    return Err(invalid());
                }
            }
        };
        let first_element = match (query, place.result) {
            (StorageLocationQuery::Alignment, Some(ValueType::Record(id, _, _))) => {
                match self.context.records.get(id).map(|row| &row.shape) {
                    Some(StorageShape::ElementView { element, .. }) => Some(*element),
                    Some(StorageShape::ByteSequence(
                        terminal_psi::ByteSequenceCarrier::BorrowedView { .. },
                    )) => Some(self.byte_element_record()),
                    _ => None,
                }
            }
            _ => None,
        };
        if first_element.is_none() && !is_addressable_place_expression(&place) {
            return Err(refuse(
                self.machine_id,
                Construct::Machine,
                Unserved::Expression("location query requires addressable storage"),
            ));
        }
        let home = match place.result {
            Some(ValueType::Scalar(scalar, _)) => Some(format!("{scalar:?}")),
            Some(ValueType::Record(id, _, _)) => {
                self.context.records.get(id).map(|row| row.identity.clone())
            }
            _ => None,
        };
        let result = result_type.unwrap_or_else(|| {
            let integer = match query {
                terminal_psi::StorageLocationQuery::Address => {
                    IntegerType::address(64).expect("64-bit address type")
                }
                terminal_psi::StorageLocationQuery::Alignment => {
                    IntegerType::new(IntegerSign::Unsigned, 64).expect("u64")
                }
            };
            ValueType::plain(ScalarType::Integer(integer))
        });
        Ok(Some(Expression {
            call_context: None,
            source,
            result: Some(result),
            kind: ExpressionKind::StorageLocation {
                query,
                place: Box::new(place),
                home,
                first_element,
                first_element_contract: first_element
                    .map(|_| Box::new(default_index_contract(CollectionPrimitive::Read))),
            },
        }))
    }

    fn try_lower_atomic_call(
        &mut self,
        expression: ExpressionHandle,
        call: &syntax_trees::expression::TableCallExpression,
        result_type: Option<ValueType>,
        source: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        let arg_handles: Vec<ExpressionHandle> = self
            .context
            .syntax
            .expressions
            .expression_handles(call.arguments)
            .to_vec();

        // 1. `|atomic|::fence(FenceOrdering::...)`
        let target_name = call.target.as_str(self.context.syntax);
        let intrinsic = self
            .context
            .effective_expression_symbol(self.active_spec, expression)
            .and_then(|symbol| self.context.resolved.intrinsic(symbol.raw()));
        if intrinsic == Some(symbol_resolved_trees::side_table::IntrinsicDeclaration::AtomicFence)
            && arg_handles.len() == 1
            && let Some(ordering) = self.parse_fence_ordering(arg_handles[0])
        {
            return Ok(Some(Expression {
                call_context: None,
                kind: ExpressionKind::Atomic(AtomicOperation::Fence(ordering)),
                result: None,
                source,
            }));
        }

        // 2. Method calls on an `AtomicCell` receiver (`cell.value.load(...)`, `store(...)`, etc.)
        let (recv_handle, method_name): (ExpressionHandle, String) =
            if call.receiver.is_valid() && !call.target_is_static {
                (call.receiver, target_name.to_owned())
            } else if call.callee.is_valid()
                && let ExpressionNode::Member(member) =
                    self.context.syntax.expressions.expression(call.callee)
            {
                (
                    member.receiver,
                    member.member.as_str(self.context.syntax).to_owned(),
                )
            } else {
                return Ok(None);
            };

        let is_atomic_method = matches!(
            method_name.as_str(),
            "load"
                | "store"
                | "swap"
                | "fetch_add"
                | "fetch_sub"
                | "fetch_and"
                | "fetch_or"
                | "fetch_xor"
                | "compare_exchange"
                | "compare_exchange_once"
        );
        if !is_atomic_method {
            return Ok(None);
        }

        let place = self.lower_expression(recv_handle)?;
        let Some(ValueType::Record(record_id, _, _)) = place.result else {
            return Ok(None);
        };
        let Some((cell, resident_qual)) =
            self.context
                .records
                .get(record_id)
                .and_then(|rec| match rec.shape {
                    StorageShape::AtomicCell(cell, qual) => Some((cell, qual)),
                    _ => None,
                })
        else {
            return Ok(None);
        };
        let resident_ty = ValueType::Scalar(cell.scalar_type(), resident_qual);

        let lower_resident = |lowerer: &mut Self, handle| -> Checked<Expression> {
            let mut value = lowerer.lower_expression(handle)?;
            if value.result != Some(resident_ty) && resident_qual.domains.is_empty() {
                lowerer.coerce_literal_expression(handle, &mut value, resident_ty);
            } else if value.result != Some(resident_ty)
                && let ExpressionNode::Cast(cast) =
                    lowerer.context.syntax.expressions.expression(handle)
                && let ExpressionKind::Establish {
                    operand, clauses, ..
                } = &mut value.kind
                && let Some(application) = lowerer.cast_application(cast, cell.scalar_type())
                && resident_qual.domains.members().eq([application.instance])
            {
                let predicate = application.clauses.clone();
                let plain = ValueType::plain(cell.scalar_type());
                lowerer.coerce_literal_expression(cast.value, operand, plain);
                if operand.result == Some(plain) {
                    *clauses = predicate;
                    value.result = Some(resident_ty);
                }
            }
            if value.result != Some(resident_ty) {
                return Err(crate::reject(
                    lowerer.machine_id,
                    value.source,
                    "atomic operand must have the cell's exact resident type, including its domains",
                ));
            }
            Ok(value)
        };
        let (event, operands, custody, expr_result) = match method_name.as_str() {
            "load" => {
                if arg_handles.len() != 1 {
                    return Ok(None);
                }
                let Some(ordering) = self.parse_memory_ordering(arg_handles[0]) else {
                    return Ok(None);
                };
                (
                    terminal_psi::AtomicAccessEvent::Load { ordering },
                    Vec::new(),
                    language_core::atomic::AtomicExpressionResultCustody::Scalar,
                    Some(resident_ty),
                )
            }
            "store" => {
                if arg_handles.len() != 2 {
                    return Ok(None);
                }
                let Some(ordering) = self.parse_memory_ordering(arg_handles[1]) else {
                    return Ok(None);
                };
                let val = lower_resident(self, arg_handles[0])?;
                (
                    terminal_psi::AtomicAccessEvent::Store { value: 0, ordering },
                    vec![val],
                    language_core::atomic::AtomicExpressionResultCustody::Scalar,
                    None,
                )
            }
            "swap" => {
                if arg_handles.len() != 2 {
                    return Ok(None);
                }
                let Some(ordering) = self.parse_memory_ordering(arg_handles[1]) else {
                    return Ok(None);
                };
                let val = lower_resident(self, arg_handles[0])?;
                (
                    terminal_psi::AtomicAccessEvent::Swap { value: 0, ordering },
                    vec![val],
                    language_core::atomic::AtomicExpressionResultCustody::Scalar,
                    Some(resident_ty),
                )
            }
            "fetch_add" | "fetch_sub" | "fetch_and" | "fetch_or" | "fetch_xor" => {
                if arg_handles.len() != 2 {
                    return Ok(None);
                }
                let Some(ordering) = self.parse_memory_ordering(arg_handles[1]) else {
                    return Ok(None);
                };
                let mut val = self.lower_expression(arg_handles[0])?;
                let operand_type = ValueType::plain(cell.scalar_type());
                if val.result != Some(operand_type) {
                    self.coerce_literal_expression(arg_handles[0], &mut val, operand_type);
                }
                if val.result != Some(operand_type) {
                    return Err(crate::reject(
                        self.machine_id,
                        val.source,
                        "atomic update needs a bare carrier operand",
                    ));
                }
                let operation = match method_name.as_str() {
                    "fetch_add" => terminal_psi::AtomicReadModifyWrite::FetchAdd,
                    "fetch_sub" => terminal_psi::AtomicReadModifyWrite::FetchSub,
                    "fetch_and" => terminal_psi::AtomicReadModifyWrite::FetchAnd,
                    "fetch_or" => terminal_psi::AtomicReadModifyWrite::FetchOr,
                    _ => terminal_psi::AtomicReadModifyWrite::FetchXor,
                };
                (
                    terminal_psi::AtomicAccessEvent::ReadModifyWrite {
                        operation,
                        operand: 0,
                        ordering,
                    },
                    vec![val],
                    language_core::atomic::AtomicExpressionResultCustody::Scalar,
                    Some(resident_ty),
                )
            }
            "compare_exchange" | "compare_exchange_once" => {
                if arg_handles.len() != 4 {
                    return Ok(None);
                }
                let Some(success) = self.parse_memory_ordering(arg_handles[2]) else {
                    return Ok(None);
                };
                let Some(failure) = self.parse_memory_ordering(arg_handles[3]) else {
                    return Ok(None);
                };
                let expected = lower_resident(self, arg_handles[0])?;
                let replacement = lower_resident(self, arg_handles[1])?;
                let (event, custody) = if method_name == "compare_exchange" {
                    (
                        terminal_psi::AtomicAccessEvent::CompareExchange {
                            expected: 0,
                            replacement: 1,
                            success,
                            failure,
                        },
                        language_core::atomic::AtomicExpressionResultCustody::Exchange(
                            language_core::atomic::AtomicCompareExchangeOutcomeIdentity::AtomicCompareExchangeOutcome,
                        ),
                    )
                } else {
                    (
                        terminal_psi::AtomicAccessEvent::CompareExchangeOnce {
                            custody: language_core::atomic::AtomicCompareExchangeOnceResultCustody::for_observation(
                                language_core::atomic::AtomicCompareExchangeObservationAxis::Observing,
                            ),
                            expected: 0,
                            replacement: 1,
                            success,
                            failure,
                        },
                        language_core::atomic::AtomicExpressionResultCustody::Exchange(
                            language_core::atomic::AtomicCompareExchangeOutcomeIdentity::AtomicCompareExchangeOnceOutcome,
                        ),
                    )
                };
                let exchange_result = match result_type {
                    Some(ValueType::Record(base_id, qual, mult)) if !resident_qual.is_none() => {
                        let qualified_id = self.context.qualified_scalar_carrier_record(
                            self.machine_id,
                            base_id,
                            cell.scalar_type(),
                            resident_qual,
                        )?;
                        Some(ValueType::Record(qualified_id, qual, mult))
                    }
                    other => other,
                };
                (event, vec![expected, replacement], custody, exchange_result)
            }
            _ => return Ok(None),
        };

        let installs = if matches!(
            event,
            terminal_psi::AtomicAccessEvent::ReadModifyWrite { .. }
        ) && !resident_qual.domains.is_empty()
        {
            let mut clauses = Vec::new();
            let mut names = Vec::new();
            for domain in resident_qual.domains.members() {
                let application = self
                    .context
                    .scalar_applications
                    .iter()
                    .find(|row| row.instance == domain)
                    .ok_or_else(|| {
                        crate::reject(self.machine_id, source, "missing atomic resident predicate")
                    })?;
                clauses.extend_from_slice(&application.clauses);
                names.push(application.name.as_str());
            }
            Some(crate::body::ResidentEstablishment {
                clauses,
                const_values: Vec::new(),
                stated: Some(
                    terminal_check_tables::program::EstablishedCondition::AtomicResident(
                        names.join(", "),
                    ),
                ),
            })
        } else {
            None
        };
        Ok(Some(Expression {
            call_context: None,
            kind: ExpressionKind::Atomic(AtomicOperation::Access(AtomicAccess {
                place: Box::new(place),
                event,
                operands,
                result: custody,
                installs,
            })),
            result: expr_result,
            source,
        }))
    }

    fn parse_memory_ordering(
        &self,
        expr_handle: ExpressionHandle,
    ) -> Option<language_core::atomic::MemoryOrdering> {
        let leaf = match self.context.syntax.expressions.expression(expr_handle) {
            ExpressionNode::Name { members, .. } => self
                .context
                .syntax
                .expressions
                .identifier_path_members(*members)
                .last()
                .map(|ident| ident.as_str(self.context.syntax)),
            _ => None,
        }?;
        match leaf {
            "NoOrdering" => Some(language_core::atomic::MemoryOrdering::NoOrdering),
            "Receive" => Some(language_core::atomic::MemoryOrdering::Receive),
            "Publish" => Some(language_core::atomic::MemoryOrdering::Publish),
            "ReceivePublish" => Some(language_core::atomic::MemoryOrdering::ReceivePublish),
            "GlobalOrder" => Some(language_core::atomic::MemoryOrdering::GlobalOrder),
            _ => None,
        }
    }

    fn parse_fence_ordering(
        &self,
        expr_handle: ExpressionHandle,
    ) -> Option<terminal_psi::FenceOrdering> {
        let leaf = match self.context.syntax.expressions.expression(expr_handle) {
            ExpressionNode::Name { members, .. } => self
                .context
                .syntax
                .expressions
                .identifier_path_members(*members)
                .last()
                .map(|ident| ident.as_str(self.context.syntax)),
            _ => None,
        }?;
        match leaf {
            "Receive" => Some(terminal_psi::FenceOrdering::Receive),
            "Publish" => Some(terminal_psi::FenceOrdering::Publish),
            "ReceivePublish" => Some(terminal_psi::FenceOrdering::ReceivePublish),
            _ => None,
        }
    }

    fn try_fold_integer_query_member(
        &mut self,
        member: &syntax_trees::expression::TableMemberExpression,
        result_type: Option<ValueType>,
        source: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        let ExpressionNode::Call(call) =
            self.context.syntax.expressions.expression(member.receiver)
        else {
            return Ok(None);
        };
        use symbol_resolved_trees::side_table::IntrinsicDeclaration;
        let Some(
            query_kind @ (IntrinsicDeclaration::IntegerBounds
            | IntrinsicDeclaration::IntegerCarrier),
        ) = self
            .context
            .effective_expression_symbol(self.active_spec, member.receiver)
            .and_then(|symbol| self.context.resolved.intrinsic(symbol.raw()))
        else {
            return Ok(None);
        };
        let first_static_arg = call.machine_arguments.first().or_else(|| {
            if call.callee.is_valid()
                && let ExpressionNode::Name {
                    application: Some(app),
                    ..
                } = self.context.syntax.expressions.expression(call.callee)
            {
                app.arguments.first()
            } else {
                None
            }
        });
        let (type_arg_ref, concrete_type_id) = if let Some(first_arg) = first_static_arg
            && first_arg.type_reference.is_valid()
            && let Some(raw_type_id) = self.context.type_reference_type(first_arg.type_reference)
        {
            (
                first_arg.type_reference,
                substitute_generic_param_type(self.context, raw_type_id, self.spec_type_args),
            )
        } else if let Some(spec_ty) = self.spec_type_args.first().copied().and_then(TypeId::new) {
            (syntax_trees::types::TypeReferenceHandle::default(), spec_ty)
        } else {
            return Ok(None);
        };
        let Some(lowered_ty) = self.context.lower_type_for_reference(
            self.machine_id,
            type_arg_ref,
            concrete_type_id,
            self.spec_type_args,
        )?
        else {
            return Ok(None);
        };
        let field_name = member.member.as_str(self.context.syntax);
        if query_kind == IntrinsicDeclaration::IntegerBounds {
            let ValueType::Scalar(ScalarType::Integer(int_ty), qual) = lowered_ty else {
                return Ok(None);
            };
            if !qual.is_none() {
                return Ok(None);
            }
            let Some(bits) = int_ty.bits() else {
                return Ok(None);
            };
            let val = match (field_name, int_ty.sign(), bits) {
                ("minimum", IntegerSign::Unsigned, _) => IntegerValue::Unsigned(0),
                ("maximum", IntegerSign::Unsigned, 128) => IntegerValue::Unsigned(u128::MAX),
                ("maximum", IntegerSign::Unsigned, b) if b < 128 => {
                    IntegerValue::Unsigned((1u128 << b) - 1)
                }
                ("minimum", IntegerSign::Signed, 128) => IntegerValue::Signed(i128::MIN),
                ("minimum", IntegerSign::Signed, b) if b < 128 => {
                    IntegerValue::Signed(-(1i128 << (b - 1)))
                }
                ("maximum", IntegerSign::Signed, 128) => IntegerValue::Signed(i128::MAX),
                ("maximum", IntegerSign::Signed, b) if b < 128 => {
                    IntegerValue::Signed((1i128 << (b - 1)) - 1)
                }
                _ => return Ok(None),
            };
            return Ok(Some(Expression {
                call_context: None,
                kind: ExpressionKind::Integer(val),
                result: Some(result_type.unwrap_or(lowered_ty)),
                source,
            }));
        }
        // `carrier::<T>()`
        let u64_ty = ValueType::plain(ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 64).expect("u64"),
        ));
        let bool_ty = ValueType::plain(ScalarType::Boolean);
        let (is_int, is_signed, is_fixed, is_qual, width_bits) = match lowered_ty {
            ValueType::Scalar(ScalarType::Integer(int_ty), qual) if !int_ty.is_address() => (
                true,
                int_ty.sign() == IntegerSign::Signed,
                int_ty.bits().is_some(),
                !qual.is_none(),
                u64::from(int_ty.bits().unwrap_or(0)),
            ),
            _ => (false, false, false, false, 0u64),
        };
        let expr = match field_name {
            "integer" => Expression {
                call_context: None,
                kind: ExpressionKind::Boolean(is_int),
                result: Some(bool_ty),
                source,
            },
            "signed" => Expression {
                call_context: None,
                kind: ExpressionKind::Boolean(is_signed),
                result: Some(bool_ty),
                source,
            },
            "fixed_width" => Expression {
                call_context: None,
                kind: ExpressionKind::Boolean(is_fixed),
                result: Some(bool_ty),
                source,
            },
            "qualified" => Expression {
                call_context: None,
                kind: ExpressionKind::Boolean(is_qual),
                result: Some(bool_ty),
                source,
            },
            "width_bits" => Expression {
                call_context: None,
                kind: ExpressionKind::Integer(IntegerValue::Unsigned(u128::from(width_bits))),
                result: Some(u64_ty),
                source,
            },
            _ => return Ok(None),
        };
        Ok(Some(expr))
    }

    fn expression_semantic_domain(
        &self,
        handle: ExpressionHandle,
        expr: &Expression,
    ) -> Option<symbol_resolved_trees::side_table::SymbolId> {
        if let ExpressionNode::Cast(cast) = self.context.syntax.expressions.expression(handle) {
            if !cast.semantic_domain.is_empty()
                && matches!(
                    cast.form,
                    language_core::cast_form::CastForm::Entry(entry)
                        if entry.kind == language_core::cast_form::CastEntryKind::Add
                )
            {
                return self.context.semantic_domain_for_expression(handle);
            }
            // A domain-removal (`as -Domain`) or carrier (`as f64`) cast strips any
            // semantic domain carried by the inner slot operand.
            return None;
        }
        if let ExpressionKind::Slot(slot) = expr.kind
            && let Some(dom) = self.scope.domain_of(slot)
        {
            return Some(dom);
        }
        None
    }

    fn access_policy_is_unrestricted(
        &self,
        policy: &syntax_trees::expression::StaticMachineArgument,
    ) -> bool {
        matches!(
            super::views::issuer_plan(self.context, policy),
            Some(super::access::Issuance::Unrestricted)
        )
    }

    fn resolve_case_index(
        &self,
        record_id: semantic_vocabulary::StructuralTypeId,
        pattern_expr: ExpressionHandle,
    ) -> Checked<usize> {
        let metadata = self.context.record_metadata_for(record_id).ok_or_else(|| {
            refuse(
                self.machine_id,
                Construct::Machine,
                Unserved::Transition("missing sum metadata for dispatch case"),
            )
        })?;
        if let ExpressionNode::Name { members, .. } =
            self.context.syntax.expressions.expression(pattern_expr)
        {
            let path = self
                .context
                .syntax
                .expressions
                .identifier_path_members(*members);
            if let Some(last) = path.last() {
                if let Some((owner, ordinal)) = self
                    .context
                    .effective_expression_symbol(self.active_spec, pattern_expr)
                    .and_then(|symbol| self.context.resolved.variant_owner(symbol))
                {
                    if metadata.owner == Some(owner)
                        && (ordinal as usize) < metadata.case_names.len()
                    {
                        return Ok(ordinal as usize);
                    }
                    return Err(refuse(
                        self.machine_id,
                        Construct::Machine,
                        Unserved::Transition(
                            "sum case pattern owner does not match subject carrier",
                        ),
                    ));
                }
                if path.len() >= 2 {
                    return Err(refuse(
                        self.machine_id,
                        Construct::Machine,
                        Unserved::Transition("qualified sum case has no resolved declaration"),
                    ));
                }
                let case_name = last.as_str(self.context.syntax);
                if let Some(index) = metadata
                    .case_names
                    .iter()
                    .position(|name| name == case_name)
                {
                    return Ok(index);
                }
            }
        }
        let mut err = refuse(
            self.machine_id,
            Construct::Machine,
            Unserved::Transition("unresolved sum case pattern in dispatch"),
        );
        err.source_span = Some(self.context.syntax.expressions.source_span(pattern_expr));
        Err(err)
    }

    fn bind_irrefutable_subject(
        &mut self,
        subject_binding: ExpressionHandle,
        subject_expr: &Expression,
    ) -> Checked<Option<Statement>> {
        let ExpressionNode::Name { members, .. } =
            self.context.syntax.expressions.expression(subject_binding)
        else {
            return Err(refuse(
                self.machine_id,
                Construct::Machine,
                Unserved::Transition("irrefutable subject binding must be an identifier"),
            ));
        };
        let Some(ident) = self
            .context
            .syntax
            .expressions
            .identifier_path_members(*members)
            .first()
        else {
            return Err(refuse(
                self.machine_id,
                Construct::Machine,
                Unserved::Transition("irrefutable subject binding has no identifier"),
            ));
        };
        let binding_name = ident.as_str(self.context.syntax).to_owned();
        if binding_name == "_" {
            return Ok(None);
        }
        let Some(value_type) = subject_expr.result else {
            return Err(refuse(
                self.machine_id,
                Construct::Machine,
                Unserved::Transition("irrefutable subject binding missing subject type"),
            ));
        };
        let symbol = self
            .context
            .effective_expression_symbol(self.active_spec, subject_binding)
            .map(symbol_resolved_trees::side_table::SymbolId::raw);
        let slot = self.scope.push_local(value_type, symbol, binding_name);
        Ok(Some(Statement::Bind {
            slot,
            value: subject_expr.clone(),
        }))
    }
}

fn lower_user_measure_ranking(
    lowerer: &mut BodyLowerer<'_, '_>,
    view_name: &str,
    subject_handle: ExpressionHandle,
) -> Checked<Option<Vec<Expression>>> {
    let measure_def = lowerer.context.syntax.root_items().find_map(|item| {
        let syntax_trees::declarations::Item::Measure(measure) = item else {
            return None;
        };
        let last_name = lowerer
            .context
            .syntax
            .items
            .identifier_path_members(measure.name)
            .last()
            .map(|ident| ident.as_str(lowerer.context.syntax));
        (last_name == Some(view_name)).then(|| measure.clone())
    });
    let Some(measure_def) = measure_def else {
        return Ok(None);
    };
    let body_exprs: Vec<ExpressionHandle> = lowerer
        .context
        .syntax
        .expressions
        .expression_handles(measure_def.body)
        .to_vec();
    if measure_def.lexicographic {
        let subject = lowerer.lower_expression(subject_handle)?;
        let unsupported = || {
            refuse(
                lowerer.machine_id,
                Construct::Machine,
                Unserved::Expression("lexicographic measure requires named scalar fields"),
            )
        };
        let Some(ValueType::Record(record, _, _)) = subject.result else {
            return Err(unsupported());
        };
        let metadata = lowerer
            .context
            .record_metadata_for(record)
            .ok_or_else(unsupported)?;
        let fields = lowerer
            .context
            .records
            .get(record)
            .ok_or_else(unsupported)?
            .fields();
        let mut measures = Vec::with_capacity(body_exprs.len());
        for component in body_exprs {
            let ExpressionNode::Name { members, .. } =
                lowerer.context.syntax.expressions.expression(component)
            else {
                return Err(unsupported());
            };
            let [name] = lowerer
                .context
                .syntax
                .expressions
                .identifier_path_members(*members)
            else {
                return Err(unsupported());
            };
            let field = metadata
                .field_names
                .iter()
                .position(|field| field == name.as_str(lowerer.context.syntax))
                .ok_or_else(unsupported)?;
            let result = fields.get(field).ok_or_else(unsupported)?.value_type;
            measures.push(Expression {
                call_context: None,
                source: subject.source,
                result: Some(result),
                kind: ExpressionKind::Field {
                    base: Box::new(subject.clone()),
                    field,
                },
            });
        }
        if measures.is_empty() {
            return Err(unsupported());
        }
        return Ok(Some(measures));
    }
    let [body_expr] = body_exprs.as_slice() else {
        return Ok(None);
    };
    let ExpressionNode::Call(call) = lowerer
        .context
        .syntax
        .expressions
        .expression(*body_expr)
        .clone()
    else {
        return Ok(None);
    };
    let param_name = lowerer
        .context
        .syntax
        .items
        .state_parameter(measure_def.parameter)
        .name
        .as_str(lowerer.context.syntax)
        .to_owned();
    let call_args: Vec<ExpressionHandle> = lowerer
        .context
        .syntax
        .expressions
        .expression_handles(call.arguments)
        .to_vec();
    if call_args.len() != 1 {
        return Ok(None);
    }
    let passes_param = matches!(
        lowerer.context.syntax.expressions.expression(call_args[0]),
        ExpressionNode::Name { members, .. }
            if lowerer
                .context
                .syntax
                .expressions
                .identifier_path_members(*members)
                .last()
                .is_some_and(|ident| ident.as_str(lowerer.context.syntax) == param_name)
    );
    if !passes_param {
        return Ok(None);
    }
    let Some(callee_id) = lowerer.context.resolve_call_machine(
        lowerer.source,
        lowerer.active_spec,
        *body_expr,
        call.callee,
    ) else {
        return Ok(None);
    };
    let subject_expr = lowerer.lower_expression(subject_handle)?;
    let source = subject_expr.source;
    let callee_result = lowerer.signatures.get(callee_id).and_then(|sig| sig.result);
    Ok(Some(vec![Expression {
        call_context: None,
        source,
        kind: ExpressionKind::Call {
            callee: CallTarget::Machine(callee_id),
            arguments: vec![subject_expr],
            proof_arguments: Vec::new(),
            required_contract: None,
            static_reach_binding: None,
            static_reach_arguments: Vec::new(),
            forwarded_binders: Vec::new(),
            designated: None,
        },
        result: callee_result,
    }]))
}

fn ranking_distance(lower: Expression, upper: Expression) -> Expression {
    let result = lower
        .result
        .and_then(ValueType::scalar)
        .map(ValueType::plain);
    let source = lower.source;
    Expression {
        call_context: None,
        source,
        kind: ExpressionKind::Strict {
            operation: Strict::Subtract,
            policy: Some(Policy::Saturating),
            left: Box::new(upper),
            right: Box::new(lower),
        },
        result,
    }
}

fn conjoin_optional_expr(
    left: Option<Expression>,
    right: Option<Expression>,
    origin: SourceOrigin,
) -> Option<Expression> {
    match (left, right) {
        (None, other) | (other, None) => other,
        (Some(lhs), Some(rhs)) => Some(Expression {
            call_context: None,
            kind: ExpressionKind::ShortCircuit {
                conjunction: true,
                left: Box::new(lhs),
                right: Box::new(rhs),
            },
            result: Some(ValueType::plain(ScalarType::Boolean)),
            source: origin,
        }),
    }
}

fn wrap_target_with_bindings(
    bindings: Vec<Statement>,
    target: Target,
    origin: SourceOrigin,
) -> Target {
    if bindings.is_empty() {
        return target;
    }
    match target {
        Target::Value(value_expr) => {
            let result = value_expr.result;
            Target::Value(Expression {
                call_context: None,
                kind: ExpressionKind::Block {
                    statements: bindings,
                    value: Some(Box::new(value_expr)),
                },
                result,
                source: origin,
            })
        }
        Target::Unit => Target::Value(Expression {
            call_context: None,
            kind: ExpressionKind::Block {
                statements: bindings,
                value: None,
            },
            result: None,
            source: origin,
        }),
        Target::Crash(cause) => Target::Crash(cause),
        Target::AssemblyReturn(view, expr) => Target::AssemblyReturn(view, expr),
    }
}

fn extract_call_path(
    context: &SideTableContext<'_>,
    receiver: ExpressionHandle,
    target_name: &str,
) -> String {
    if semantic_vocabulary::SourceLocator::parse(target_name)
        .is_some_and(|locator| locator.alias.is_some())
    {
        return target_name.to_owned();
    }
    if receiver.is_valid()
        && let ExpressionNode::Name { members, .. } =
            context.syntax.expressions.expression(receiver)
        && let Some(first) = context
            .syntax
            .expressions
            .identifier_path_members(*members)
            .first()
    {
        return first.as_str(context.syntax).to_owned();
    }
    target_name.to_owned()
}

fn element_value_type_for_record(
    context: &SideTableContext<'_>,
    element_record: semantic_vocabulary::StructuralTypeId,
    qualification: crate::body::Qualification,
) -> Option<ValueType> {
    let row = context.records.get(element_record)?;
    match row.shape {
        StorageShape::PrimitiveScalar {
            scalar_type,
            qualification: elem_qual,
        } => {
            let effective_qual = if qualification.is_none() {
                elem_qual
            } else {
                qualification
            };
            Some(ValueType::Scalar(scalar_type, effective_qual))
        }
        _ => Some(ValueType::Record(
            element_record,
            qualification,
            crate::body::Regions::NONE,
        )),
    }
}

fn reference_lifetime_name(
    syntax: &syntax_trees::SyntaxTrees,
    reference: syntax_trees::types::TypeReferenceHandle,
) -> Option<String> {
    if !reference.is_valid() {
        return None;
    }
    match syntax.type_references.type_reference(reference) {
        syntax_trees::types::TypeReferenceNode::Reference {
            lifetime: Some(life),
            ..
        } => Some(life.as_str(syntax).to_owned()),
        _ => None,
    }
}

fn default_index_contract(primitive: CollectionPrimitive) -> CollectionContract {
    let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64");
    let u64_scalar = ScalarType::Integer(u64_ty);
    CollectionContract {
        primitive,
        requires: vec![Proposition::LessThan(
            ScalarTerm::value(ValueId::new(1).expect("val1"), u64_scalar),
            ScalarTerm::ViewExtent {
                root: PlaceId::new(1).expect("place1"),
                path: Vec::new(),
                scalar_type: u64_ty,
            },
        )],
        ensures: Vec::new(),
        extent: None,
    }
}

fn default_range_contract() -> CollectionContract {
    let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64");
    let u64_scalar = ScalarType::Integer(u64_ty);
    CollectionContract {
        primitive: CollectionPrimitive::Range,
        requires: vec![Proposition::Conjunction(vec![
            Proposition::LessOrEqual(
                ScalarTerm::value(ValueId::new(1).expect("val1"), u64_scalar),
                ScalarTerm::value(ValueId::new(2).expect("val2"), u64_scalar),
            ),
            Proposition::LessOrEqual(
                ScalarTerm::value(ValueId::new(2).expect("val2"), u64_scalar),
                ScalarTerm::ViewExtent {
                    root: PlaceId::new(1).expect("place1"),
                    path: Vec::new(),
                    scalar_type: u64_ty,
                },
            ),
        ])],
        ensures: Vec::new(),
        extent: None,
    }
}

fn lower_crash_cause(cause: SyntaxCrashCause) -> CrashCause {
    match cause {
        SyntaxCrashCause::Trap => CrashCause::Trap,
        SyntaxCrashCause::Abort => CrashCause::Abort,
    }
}

pub(super) fn lower_binary_operator(operator: BinaryOperator) -> Strict {
    match operator {
        BinaryOperator::Add => Strict::Add,
        BinaryOperator::Subtract => Strict::Subtract,
        BinaryOperator::Multiply => Strict::Multiply,
        BinaryOperator::Divide => Strict::Divide,
        BinaryOperator::Modulo => Strict::Remainder,
        BinaryOperator::ShiftLeft => Strict::ShiftLeft,
        BinaryOperator::ShiftRight => Strict::ShiftRight,
        BinaryOperator::BitwiseAnd => Strict::BitwiseAnd,
        BinaryOperator::BitwiseOr => Strict::BitwiseOr,
        BinaryOperator::BitwiseXor => Strict::BitwiseXor,
        BinaryOperator::Equal => Strict::Equal,
        BinaryOperator::NotEqual => Strict::NotEqual,
        BinaryOperator::Less => Strict::Less,
        BinaryOperator::LessOrEqual => Strict::LessOrEqual,
        BinaryOperator::Greater => Strict::Greater,
        BinaryOperator::GreaterOrEqual => Strict::GreaterOrEqual,
        BinaryOperator::And | BinaryOperator::Or => unreachable!("short-circuit handled above"),
    }
}

fn builtin_integer_bound_expression(
    type_name: &str,
    bound_name: &str,
    result_type: Option<ValueType>,
    source: SourceOrigin,
) -> Option<Expression> {
    let (sign, bits, raw_val): (IntegerSign, u16, i128) = match (type_name, bound_name) {
        ("u8", "MIN") => (IntegerSign::Unsigned, 8, 0),
        ("u8", "MAX") => (IntegerSign::Unsigned, 8, u8::MAX as i128),
        ("u16", "MIN") => (IntegerSign::Unsigned, 16, 0),
        ("u16", "MAX") => (IntegerSign::Unsigned, 16, u16::MAX as i128),
        ("u32", "MIN") => (IntegerSign::Unsigned, 32, 0),
        ("u32", "MAX") => (IntegerSign::Unsigned, 32, u32::MAX as i128),
        ("u64", "MIN") => (IntegerSign::Unsigned, 64, 0),
        ("u64", "MAX") => (IntegerSign::Unsigned, 64, u64::MAX as i128),
        ("i8", "MIN") => (IntegerSign::Signed, 8, i8::MIN as i128),
        ("i8", "MAX") => (IntegerSign::Signed, 8, i8::MAX as i128),
        ("i16", "MIN") => (IntegerSign::Signed, 16, i16::MIN as i128),
        ("i16", "MAX") => (IntegerSign::Signed, 16, i16::MAX as i128),
        ("i32", "MIN") => (IntegerSign::Signed, 32, i32::MIN as i128),
        ("i32", "MAX") => (IntegerSign::Signed, 32, i32::MAX as i128),
        ("i64", "MIN") => (IntegerSign::Signed, 64, i64::MIN as i128),
        ("i64", "MAX") => (IntegerSign::Signed, 64, i64::MAX as i128),
        _ => return None,
    };
    let int_ty = match result_type.and_then(ValueType::scalar) {
        Some(ScalarType::Integer(ty)) => ty,
        _ => IntegerType::new(sign, bits).ok()?,
    };
    let integer_val = if int_ty.sign() == IntegerSign::Signed {
        IntegerValue::Signed(raw_val)
    } else {
        IntegerValue::Unsigned(raw_val as u128)
    };
    Some(Expression {
        call_context: None,
        kind: ExpressionKind::Integer(integer_val),
        result: Some(result_type.unwrap_or_else(|| ValueType::plain(ScalarType::Integer(int_ty)))),
        source,
    })
}

fn float_value_from_integer_literal(
    literal: &numeric_literals::IntegerLiteral,
    format: IeeeFloatFormat,
) -> Option<semantic_vocabulary::IeeeFloatValue> {
    use semantic_vocabulary::IeeeFloatValue;
    if let Some(signed) = literal.decimal_value_i128() {
        return Some(match format {
            IeeeFloatFormat::Binary32 => IeeeFloatValue::Binary32((signed as f32).to_bits()),
            IeeeFloatFormat::Binary64 => IeeeFloatValue::Binary64((signed as f64).to_bits()),
        });
    }
    if !literal.is_negative()
        && let Some(unsigned) = literal.magnitude_u128()
    {
        return Some(match format {
            IeeeFloatFormat::Binary32 => IeeeFloatValue::Binary32((unsigned as f32).to_bits()),
            IeeeFloatFormat::Binary64 => IeeeFloatValue::Binary64((unsigned as f64).to_bits()),
        });
    }
    None
}

fn integer_value_from_literal(
    literal: &numeric_literals::IntegerLiteral,
    value_type: ValueType,
) -> Option<IntegerValue> {
    let is_signed = value_type
        .scalar()
        .and_then(|scalar| scalar.as_integer())
        .is_some_and(|int_type| int_type.sign() == IntegerSign::Signed);
    let magnitude = literal.magnitude_u128()?;
    if is_signed {
        let signed = if literal.is_negative() {
            if magnitude == (1_u128 << 127) {
                i128::MIN
            } else {
                i128::try_from(magnitude).ok()?.checked_neg()?
            }
        } else {
            i128::try_from(magnitude).ok()?
        };
        Some(IntegerValue::Signed(signed))
    } else if literal.is_negative() {
        None
    } else {
        Some(IntegerValue::Unsigned(magnitude))
    }
}

fn collect_borrowed_local_names(
    context: &SideTableContext<'_>,
    statements: &[StatementHandle],
) -> Vec<String> {
    let mut borrowed = Vec::new();
    for &statement_handle in statements {
        collect_borrowed_names_in_statement(context, statement_handle, &mut borrowed);
    }
    borrowed
}

fn collect_borrowed_names_in_statement(
    context: &SideTableContext<'_>,
    statement_handle: StatementHandle,
    out: &mut Vec<String>,
) {
    let syntax = context.syntax;
    if !statement_handle.is_valid() {
        return;
    }
    match syntax.statements.statement(statement_handle) {
        StatementNode::LocalData(local) => {
            collect_borrowed_names_in_expr(context, local.initial_value, out);
        }
        StatementNode::Assignment(assignment) => {
            collect_borrowed_names_in_expr(context, assignment.target, out);
            collect_borrowed_names_in_expr(context, assignment.value, out);
        }
        StatementNode::Call(call) => {
            collect_borrowed_names_in_expr(context, call.expression, out);
        }
        StatementNode::ProofOutputBindingStatement(proof_stmt) => {
            collect_borrowed_names_in_expr(context, proof_stmt.call, out);
        }
        StatementNode::Expression(expr_handle) => {
            collect_borrowed_names_in_expr(context, *expr_handle, out);
        }
        StatementNode::Transition(transition) => {
            if let TransitionGuardNode::When(expr) = transition.guard {
                collect_borrowed_names_in_expr(context, expr, out);
            }
            collect_borrowed_names_in_transition_target(context, transition.target, out);
        }
        StatementNode::Dispatch(dispatch_handle) => {
            let dispatch = syntax.statements.dispatch(*dispatch_handle);
            for &subject in syntax.statements.expression_handles(dispatch.subjects) {
                collect_borrowed_names_in_expr(context, subject, out);
            }
            for arm in &dispatch.arms {
                if let TransitionGuardNode::When(expr) = arm.guard {
                    collect_borrowed_names_in_expr(context, expr, out);
                }
                collect_borrowed_names_in_transition_target(context, arm.target, out);
            }
        }
        _ => {}
    }
}

fn collect_borrowed_names_in_transition_target(
    context: &SideTableContext<'_>,
    target_handle: Handle<TransitionTargetNode>,
    out: &mut Vec<String>,
) {
    let syntax = context.syntax;
    if !target_handle.is_valid() {
        return;
    }
    let target = syntax.statements.transition_target(target_handle);
    if let Some(expr) = target.expression() {
        collect_borrowed_names_in_expr(context, expr, out);
    }
}

fn collect_borrowed_names_in_expr(
    context: &SideTableContext<'_>,
    expr_handle: ExpressionHandle,
    out: &mut Vec<String>,
) {
    let syntax = context.syntax;
    if !expr_handle.is_valid() {
        return;
    }
    let node = syntax.expressions.expression(expr_handle);
    let location = match node {
        ExpressionNode::Borrow(borrow) => Some(borrow.target),
        ExpressionNode::Call(call) => {
            super::storage_location_operand(context, expr_handle, call).map(|(_, place)| place)
        }
        _ => None,
    };
    if let Some(mut root) = location {
        while root.is_valid() {
            match syntax.expressions.expression(root) {
                ExpressionNode::Name { members, .. } => {
                    let idents = syntax.expressions.identifier_path_members(*members);
                    if idents.len() == 1 {
                        let name = idents[0].as_str(syntax).to_owned();
                        if !out.contains(&name) {
                            out.push(name);
                        }
                    }
                    break;
                }
                ExpressionNode::Indexed(index) => root = index.collection,
                ExpressionNode::Member(member) => root = member.receiver,
                _ => break,
            }
        }
    }
    match node {
        ExpressionNode::Borrow(borrow) => {
            collect_borrowed_names_in_expr(context, borrow.target, out);
        }
        ExpressionNode::Binary(bin) => {
            collect_borrowed_names_in_expr(context, bin.left, out);
            collect_borrowed_names_in_expr(context, bin.right, out);
        }
        ExpressionNode::Unary(unary) => {
            collect_borrowed_names_in_expr(context, unary.operand, out);
        }
        ExpressionNode::Cast(cast) => {
            collect_borrowed_names_in_expr(context, cast.value, out);
        }
        ExpressionNode::Call(call) => {
            collect_borrowed_names_in_expr(context, call.receiver, out);
            collect_borrowed_names_in_expr(context, call.callee, out);
            for &arg in syntax.expressions.expression_handles(call.arguments) {
                collect_borrowed_names_in_expr(context, arg, out);
            }
        }
        ExpressionNode::Member(member) => {
            collect_borrowed_names_in_expr(context, member.receiver, out);
        }
        ExpressionNode::Indexed(indexed) => {
            collect_borrowed_names_in_expr(context, indexed.collection, out);
            collect_borrowed_names_in_expr(context, indexed.index, out);
        }
        ExpressionNode::ArrayLiteral(elements) => {
            for &elem in syntax.expressions.expression_handles(*elements) {
                collect_borrowed_names_in_expr(context, elem, out);
            }
        }
        ExpressionNode::StructLiteral(lit) => {
            for field in syntax.expressions.struct_fields(lit.fields) {
                collect_borrowed_names_in_expr(context, field.value, out);
            }
        }
        ExpressionNode::Block(block) => {
            for &stmt in syntax.statements.block_statements(block.statements) {
                collect_borrowed_names_in_statement(context, stmt, out);
            }
            collect_borrowed_names_in_expr(context, block.tail, out);
        }
        ExpressionNode::Match(match_expr) => {
            for &capture_handle in syntax.expressions.match_captures(*match_expr) {
                let capture = syntax.expressions.match_subject(capture_handle);
                collect_borrowed_names_in_expr(context, capture.subject, out);
            }
            for arm in syntax.expressions.match_arms(match_expr.arms) {
                collect_borrowed_names_in_expr(context, arm.value, out);
            }
        }
        ExpressionNode::Membership(membership) => {
            collect_borrowed_names_in_expr(context, membership.value, out);
        }
        ExpressionNode::Range(range) => {
            collect_borrowed_names_in_expr(context, range.start, out);
            collect_borrowed_names_in_expr(context, range.end, out);
        }
        _ => {}
    }
}

// Guards and bindings read the exact subject evaluated by the match, even
// when evaluating the source expression again would select another place.
fn saved_match_subject(operand: &MatchOperand) -> Expression {
    Expression {
        call_context: None,
        kind: ExpressionKind::SavedSubject(operand.capture),
        result: operand.value.result,
        source: operand.value.source,
    }
}

fn is_place_expression(expression: &Expression) -> bool {
    match &expression.kind {
        ExpressionKind::Slot(_) => true,
        ExpressionKind::Field { base, .. }
        | ExpressionKind::Payload { base, .. }
        | ExpressionKind::Index { base, .. } => is_place_expression(base),
        _ => false,
    }
}

fn is_addressable_place_expression(expression: &Expression) -> bool {
    match &expression.kind {
        ExpressionKind::Slot(_) | ExpressionKind::Referent(_) | ExpressionKind::SavedSubject(_) => {
            true
        }
        ExpressionKind::Field { base, .. }
        | ExpressionKind::Payload { base, .. }
        | ExpressionKind::Index { base, .. }
        | ExpressionKind::ByteElement { base, .. } => is_addressable_place_expression(base),
        _ => false,
    }
}

fn record_statement_bindings(
    statement: &Statement,
    slot_names: &[String],
    names: &mut crate::MachineNames,
) {
    match statement {
        Statement::Observe { slot, value, .. } | Statement::Bind { slot, value } => {
            if let Some(name) = slot_names.get(*slot)
                && !name.is_empty()
            {
                let binder = names.intern_local_binder(name);
                record_expression_binding_spans(value, binder, names);
            }
        }
        Statement::Arm { target, .. } => record_target_binding_spans(target, names),
        Statement::Dispatch { arms, default, .. } => {
            for (_, target, _) in arms {
                record_target_binding_spans(target, names);
            }
            if let Some((target, _)) = default {
                record_target_binding_spans(target, names);
            }
        }
        Statement::AssemblyRegister { .. }
        | Statement::AssemblyAdjacent { .. }
        | Statement::AssemblyGraph { .. }
        | Statement::RegisterAccess { .. }
        | Statement::GlobalDescriptorTable { .. }
        | Statement::FxState { .. }
        | Statement::PrivilegeExit { .. }
        | Statement::CaptureReference { .. }
        | Statement::Decompose { .. }
        | Statement::ProveCase { .. }
        | Statement::Declare { .. }
        | Statement::Witness { .. }
        | Statement::Store { .. }
        | Statement::Evaluate { .. } => {}
    }
}

fn record_value_exits(statement: &Statement, exits: &mut Vec<(source_text::SourceSpan, usize)>) {
    let arms: Vec<(&Target, SourceOrigin)> = match statement {
        Statement::Arm { target, source, .. } => vec![(target, *source)],
        Statement::Dispatch { arms, default, .. } => arms
            .iter()
            .map(|(_, target, source)| (target, *source))
            .chain(default.iter().map(|(target, source)| (target, *source)))
            .collect(),
        _ => Vec::new(),
    };
    for (target, arm) in arms {
        let (Target::Value(value) | Target::AssemblyReturn(_, value), Some(arm)) =
            (target, arm.span())
        else {
            continue;
        };
        let Some(span) = value.source.span() else {
            continue;
        };
        let position = exits
            .iter()
            .find(|(exit, _)| *exit == arm)
            .map(|(_, position)| *position);
        if let Some(position) = position {
            exits.push((span, position));
        }
    }
}

fn record_target_binding_spans(target: &Target, names: &mut crate::MachineNames) {
    if let Target::Value(value) | Target::AssemblyReturn(_, value) = target {
        record_expression_binding_spans(
            value,
            terminal_check_tables::names::BinderRef::ReturnValue,
            names,
        );
    }
}

fn record_expression_binding_spans(
    expression: &Expression,
    binder: terminal_check_tables::names::BinderRef,
    out: &mut crate::MachineNames,
) {
    if let Some(span) = expression.source.span() {
        out.push_binding(span, binder);
    }
    match &expression.kind {
        ExpressionKind::TheoremApplication { arguments, .. }
        | ExpressionKind::Applied { arguments, .. } => {
            for argument in arguments {
                record_expression_binding_spans(argument, binder, out);
            }
        }
        ExpressionKind::Atomic(operation) => {
            for operand in operation.inputs() {
                record_expression_binding_spans(operand, binder, out);
            }
        }
        ExpressionKind::RegisterAccess { inputs, .. } => {
            for input in inputs {
                record_expression_binding_spans(input, binder, out);
            }
        }
        ExpressionKind::DescriptorControl(operation) => {
            for (input, _) in operation.inputs() {
                record_expression_binding_spans(input, binder, out);
            }
        }
        ExpressionKind::SavedSubject(_)
        | ExpressionKind::Integer(_)
        | ExpressionKind::WideInteger(_)
        | ExpressionKind::Float(_)
        | ExpressionKind::ErasedApplication(_)
        | ExpressionKind::ScalarApplication { .. }
        | ExpressionKind::ByteLiteral(_)
        | ExpressionKind::MachineValue { .. }
        | ExpressionKind::NativeCodeLayout { .. }
        | ExpressionKind::MachineAddress { .. }
        | ExpressionKind::Zero
        | ExpressionKind::CpuSupports(_)
        | ExpressionKind::Boolean(_)
        | ExpressionKind::Slot(_) => {}
        ExpressionKind::CpuHint {
            operands: elements, ..
        }
        | ExpressionKind::PackedInteger {
            operands: elements, ..
        }
        | ExpressionKind::Array { elements } => {
            for element in elements {
                record_expression_binding_spans(element, binder, out);
            }
        }
        ExpressionKind::CollectionSubslice {
            base, start, end, ..
        } => {
            for operand in std::iter::once(base.as_ref())
                .chain(start.as_deref())
                .chain(end.as_deref())
            {
                record_expression_binding_spans(operand, binder, out);
            }
        }
        ExpressionKind::Index { base, index, .. }
        | ExpressionKind::ByteElement { base, index, .. }
        | ExpressionKind::ByteWordLoad { base, index, .. } => {
            record_expression_binding_spans(base, binder, out);
            record_expression_binding_spans(index, binder, out);
        }
        ExpressionKind::ByteWordStore {
            base, index, value, ..
        } => {
            record_expression_binding_spans(base, binder, out);
            record_expression_binding_spans(index, binder, out);
            record_expression_binding_spans(value, binder, out);
        }
        ExpressionKind::Record { fields, .. } | ExpressionKind::Case { fields, .. } => {
            for (_, field) in fields {
                record_expression_binding_spans(field, binder, out);
            }
        }
        ExpressionKind::Field { base, .. }
        | ExpressionKind::Payload { base, .. }
        | ExpressionKind::CollectionView { base, .. }
        | ExpressionKind::CollectionFixedArray { base, .. }
        | ExpressionKind::StorageLocation { place: base, .. }
        | ExpressionKind::CollectionMeasure { base, .. }
        | ExpressionKind::ByteSequencePredicate { base, .. } => {
            record_expression_binding_spans(base, binder, out);
        }
        ExpressionKind::IsCase { subject, .. }
        | ExpressionKind::IntegerBitOp {
            operand: subject, ..
        } => record_expression_binding_spans(subject, binder, out),
        ExpressionKind::Block { value, .. } => {
            if let Some(value) = value {
                record_expression_binding_spans(value, binder, out);
            }
        }
        ExpressionKind::Borrow {
            place,
            window: Some(crate::body::BorrowWindow::Runtime { start, end }),
            ..
        } => {
            for operand in [place, start, end] {
                record_expression_binding_spans(operand, binder, out);
            }
        }
        ExpressionKind::Borrow { place, .. }
        | ExpressionKind::EstablishAccessReference { place, .. } => {
            record_expression_binding_spans(place, binder, out);
        }
        ExpressionKind::Match {
            subjects,
            arms,
            default,
            ..
        } => {
            for subject in subjects {
                record_expression_binding_spans(&subject.value, binder, out);
            }
            for (_, arm) in arms {
                record_expression_binding_spans(arm, binder, out);
            }
            if let Some(default) = default {
                record_expression_binding_spans(default, binder, out);
            }
        }
        ExpressionKind::TestMembership {
            subject: left,
            predicate: right,
            ..
        }
        | ExpressionKind::Strict { left, right, .. }
        | ExpressionKind::ShortCircuit { left, right, .. } => {
            record_expression_binding_spans(left, binder, out);
            record_expression_binding_spans(right, binder, out);
        }
        ExpressionKind::NativeBorrow {
            operand,
            element_count,
            ..
        } => {
            record_expression_binding_spans(operand, binder, out);
            if let Some(count) = element_count {
                record_expression_binding_spans(count, binder, out);
            }
        }
        ExpressionKind::OwnedTemporary { value: operand, .. }
        | ExpressionKind::Not(operand)
        | ExpressionKind::BitwiseNot(operand)
        | ExpressionKind::Cast(operand)
        | ExpressionKind::Requalify(operand)
        | ExpressionKind::EstablishActivationClaim {
            committed: operand, ..
        }
        | ExpressionKind::ReleaseActivationClaim { claim: operand }
        | ExpressionKind::Referent(operand)
        | ExpressionKind::Establish { operand, .. }
        | ExpressionKind::RequireValueIndices { operand, .. } => {
            record_expression_binding_spans(operand, binder, out);
        }
        ExpressionKind::Call {
            callee, arguments, ..
        } => {
            if let Some(operand) = callee.operand() {
                record_expression_binding_spans(operand, binder, out);
            }
            for argument in arguments {
                record_expression_binding_spans(argument, binder, out);
            }
        }
    }
}
