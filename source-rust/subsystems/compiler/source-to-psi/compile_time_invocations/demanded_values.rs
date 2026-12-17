//! Evaluate every compile-time value a request demands, each once and after
//! the values it reads.
//!
//! Before stage 04 freezes the typed trees, the driver computes four kinds
//! of value: the layout a policy plans for a storage type on a target, the
//! access plan of a domain's policy, a const argument or array extent written
//! as an expression, and a constant's initializer. Any of them can need any
//! other. `[u8; width()]` needs the constant that `width` returns, and a
//! constant built through `Buffer<capacity()>` needs that argument. No fixed
//! order of the four kinds serves both programs, so the order comes from
//! what each value reads ([`DemandOrder`]).
//!
//! A kind tells this owner three things about each of its values
//! ([`DemandedValues`]): the declarations that hold it, the declarations its
//! computation starts from, and how to evaluate it and store the result.
//! [`settle_in_demand_order`] treats every value alike from there.

use std::sync::Arc;
use worker_budget::prelude::*;

use crate::source_state::references::DeclarationSelection;
use declaration_scope::PackageDeclarationScope;
use diagnostics::{Diagnostic, DriverRefusalKind};
use prepared_source::ValueInputs;
use source_text::SourceSpan;
use symbols::SymbolHandle;

use super::demand_order::{DemandOrder, Round};
use super::{
    FixedLayoutTargetScope, InvocationSourceConsent, PlannedCall, PreparedBuildMachineEntry,
    PreparedBuildMachineProgram, SourceCompletionAccounting,
};
use crate::source_state::TypedTrees;
use crate::source_state::references::ComputationDependencyRows;

/// The evaluated Product rows available to a source constant. A row becomes
/// an execution input only if the initializer's checked call graph selects it.
#[derive(Clone, Copy, Default)]
pub(crate) struct ConstantProviderInputs<'a> {
    pub targets: &'a [&'a str],
    pub build: &'a [provider_choice_inputs::ProviderSelection],
    pub defaults: &'a [provider_choice_inputs::TargetProviderDefaults],
    pub native_bindings: &'a [provider_choice_inputs::NativeBuildSupply],
}

/// The request whose compile-time values are evaluated, with the custody
/// every evaluation runs under.
pub(crate) struct ValueDemand<'request> {
    pub compilation: lowered_source_publication::Compilation<'request>,
    pub deferred_subject_machines: Option<&'request DeclarationSelection>,
    pub layout_scopes: &'request [FixedLayoutTargetScope],
    pub constant_providers: ConstantProviderInputs<'request>,
    pub authority: Option<Arc<PackageDeclarationScope>>,
    pub source_consent: Option<Arc<dyn InvocationSourceConsent>>,
}

/// The values of one kind that a request demands, numbered from zero.
pub(super) trait DemandedValues {
    fn len(&self) -> usize;

    /// The declarations that hold `value`. Another value that reads one of
    /// them waits until this one has its result.
    fn holders(&self, value: usize) -> &[SymbolHandle];

    /// The declarations the computation of `value` starts from.
    fn roots(&self, value: usize) -> &[SymbolHandle];

    /// Report (reader, prerequisite) pairs within this kind. These reads
    /// select a particular value without executing its holding declaration.
    fn direct_dependencies(&self, _program: &TypedTrees, _add: &mut dyn FnMut(usize, usize)) {}

    /// Tells the kind every declaration `value` reaches from its roots,
    /// sorted. Called once, before any evaluation.
    fn reaches(&mut self, _program: &TypedTrees, _value: usize, _reached: &[SymbolHandle]) {}

    /// Names `value` for a person, as in "constant `WIDTH`".
    fn description(&self, program: &TypedTrees, value: usize) -> String;

    /// Where `value` is written.
    fn source_span(&self, program: &TypedTrees, value: usize) -> Option<SourceSpan>;

    /// Whether a value of this kind whose computation reaches its own holder
    /// waits for itself, and so is refused as a circle. A kind answers
    /// `false` only when its value is judged with its own result absent and
    /// every use inside that computation which needs the result is refused
    /// at the use: then reaching the holder alone asks nothing of it.
    fn waits_for_itself(&self) -> bool {
        true
    }

    /// Whether a settled value of this kind serves a request recorded on its
    /// holders (`frontier::refresh_evaluated_requests`).
    fn serves_recorded_requests(&self) -> bool {
        false
    }

    /// Names, before any value of `round` is evaluated, the calls `values`
    /// (this kind's values in the round) will make through `round.calls()`
    /// or `round.layout_policies()`. The round freezes their callers
    /// together (`calls::round_callers`). A value that cannot name its call
    /// yet leaves it empty and judges the actual call when it runs. Values
    /// that need their own program may freeze their callers there.
    fn plan_round(
        &mut self,
        _values: &mut [RoundDemand],
        _round: &RoundProgram,
        _program: &TypedTrees,
    ) {
    }

    /// The publication mode under which this kind checks its planned calls.
    fn call_program<'round>(
        &self,
        round: &'round RoundProgram,
    ) -> &'round PreparedBuildMachineProgram {
        round.calls()
    }

    /// Evaluates `value` in `round`'s program and stores the result in
    /// `program`. Called once per value, after every value it waits for.
    fn evaluate(
        &mut self,
        value: usize,
        round: &RoundProgram,
        judged: Option<JudgedCall<'_>>,
        program: &mut TypedTrees,
        accounting: &mut SourceCompletionAccounting,
    ) -> Result<(), Vec<Diagnostic>>;
}

/// One ready value, with the call its owner can identify before execution.
pub(super) struct RoundDemand {
    position: usize,
    kind: usize,
    pub value: usize,
    pub call: Option<PlannedCall>,
}

/// A judgment belongs to the exact call named before the round ran. A
/// value whose actual arguments differ still judges its actual call.
pub(super) struct JudgedCall<'plan> {
    program: &'plan PreparedBuildMachineProgram,
    plan: &'plan PlannedCall,
    result: Result<PreparedBuildMachineEntry, Vec<Diagnostic>>,
}

impl PreparedBuildMachineProgram {
    pub(super) fn demand_entry(
        &self,
        plan: &PlannedCall,
        judged: Option<JudgedCall<'_>>,
    ) -> Result<PreparedBuildMachineEntry, Vec<Diagnostic>> {
        match judged {
            Some(call) if std::ptr::eq(self, call.program) && call.plan == plan => call.result,
            _ => self.prepare_planned(plan),
        }
    }
}

/// The program every value of one round is judged in.
///
/// No value of a round waits for another, so storing one result cannot
/// change what another reads. They share this one immutable copy, and the
/// callers of their calls are frozen together in one more
/// ([`RoundProgram::share_calls`]). The next round copies the program
/// again, with this round's results in it.
pub(super) struct RoundProgram {
    number: usize,
    calls: PreparedBuildMachineProgram,
    layout_policies: PreparedBuildMachineProgram,
}

impl RoundProgram {
    fn from_calls(calls: PreparedBuildMachineProgram, number: usize) -> Self {
        Self {
            number,
            layout_policies: calls.for_layout_policies(),
            calls,
        }
    }

    /// Counts rounds from zero. A kind that derives data from the round's
    /// program derives it once per number.
    pub(super) fn number(&self) -> usize {
        self.number
    }

    pub(super) fn source(&self) -> &Arc<TypedTrees> {
        self.calls.source()
    }

    pub(super) fn calls(&self) -> &PreparedBuildMachineProgram {
        &self.calls
    }

    pub(super) fn layout_policies(&self) -> &PreparedBuildMachineProgram {
        &self.layout_policies
    }

    /// Freezes the callers of `plans` together for every call this round
    /// judges through `calls()` or `layout_policies()`.
    fn share_calls(&mut self, plans: Vec<PlannedCall>) {
        if plans.len() > 1 {
            self.calls.share_round_calls(plans);
            self.layout_policies = self.calls.for_layout_policies();
        }
    }

    /// Reserve callers in demand order before running the independent
    /// judgments. Equal plans still receive their own generated caller.
    fn judge_batch<'round>(
        &'round self,
        batch: &'round [RoundDemand],
        kinds: &[&mut dyn DemandedValues],
    ) -> Vec<Option<JudgedCall<'round>>> {
        if batch.len() <= 1 || batch.iter().all(|demand| demand.call.is_none()) {
            return (0..batch.len()).map(|_| None).collect();
        }
        let jobs: Vec<_> = batch
            .iter()
            .map(|demand| {
                let plan = demand.call.as_ref()?;
                let program = kinds[demand.kind].call_program(self);
                let judge = program.planned_judgment(plan);
                Some(move || JudgedCall {
                    program,
                    plan,
                    result: judge(),
                })
            })
            .collect();
        jobs.into_par_iter()
            .map(|job| job.map(|judge| judge()))
            .collect()
    }
}

/// What evaluating a request's values produced.
pub(crate) struct EvaluatedValues {
    /// The inputs stage 04 prepares: each computed argument, then each
    /// demanded constant.
    pub inputs: Vec<ValueInputs>,
    /// The declarations each evaluated constant's computation reached, as
    /// the order saw them. The receipt join compares exactly these.
    pub constant_reaches: super::constants::ConstantReaches,
    /// The transitive closure of declarations demanded by this request, reused
    /// by stage 04 to avoid specializing unused bundled-library trees.
    pub demanded: crate::source_state::references::DeclarationSelection,
}

fn key(symbol: SymbolHandle) -> (u32, u32) {
    (symbol.arena_index(), symbol.generation())
}

/// Read every reached declaration for source attribution, and record which
/// ones the computation uses. A reflected declaration contributes its identity;
/// its body and signature do not order the caller after their evaluated values.
fn computation_reach(
    program: &TypedTrees,
    dependencies: &ComputationDependencyRows,
    start: &[SymbolHandle],
    visited_stamp: &mut Vec<u32>,
    stamp: u32,
    pending: &mut Vec<SymbolHandle>,
    described: &mut Vec<SymbolHandle>,
    source: &mut Vec<SymbolHandle>,
) -> Vec<SymbolHandle> {
    pending.clear();
    described.clear();
    source.clear();
    if start.is_empty() {
        return Vec::new();
    }
    pending.extend_from_slice(start);
    let mut executed = Vec::new();
    // Drain executed dependencies before described ones. A declaration reached
    // both ways is visited once, with all of its computational dependencies.
    while let Some((symbol, executes)) = pending
        .pop()
        .map(|symbol| (symbol, true))
        .or_else(|| described.pop().map(|symbol| (symbol, false)))
    {
        if !program.symbols.symbols().nodes().is_valid(symbol) {
            continue;
        }
        let symbol = program.refusal_declaration(symbol);
        let idx = symbol.arena_index() as usize;
        if idx >= visited_stamp.len() {
            visited_stamp.resize(idx + 1, 0);
        }
        if visited_stamp[idx] == stamp {
            continue;
        }
        visited_stamp[idx] = stamp;
        source.push(symbol);
        if executes {
            executed.push(symbol);
        }
        if let Some((edges, only_described)) = dependencies.dependencies_of(program, symbol) {
            for &edge in edges {
                if executes
                    && (only_described.is_empty()
                        || only_described
                            .binary_search_by_key(&key(edge), |symbol| key(*symbol))
                            .is_err())
                {
                    pending.push(edge);
                } else {
                    described.push(edge);
                }
            }
        }
    }
    if source.len() > 1 && !source.is_sorted_by_key(|symbol| key(*symbol)) {
        source.sort_unstable_by_key(|symbol| key(*symbol));
    }
    if executed.len() > 1 && !executed.is_sorted_by_key(|symbol| key(*symbol)) {
        executed.sort_unstable_by_key(|symbol| key(*symbol));
    }
    executed
}

/// Evaluates every value of `kinds` once, each after the values it waits for.
/// `dependencies` must be built from `program` as it is now; they are
/// dropped before the first value changes it.
///
/// A value waits for another when its computation reaches a declaration that
/// holds the other. Values that wait for nothing unsettled form a round, are
/// judged in one copy of the program and store their results. Values that
/// all wait on each other are refused, each named in the diagnostic.
pub(super) fn settle_in_demand_order(
    program: &mut TypedTrees,
    demand: &ValueDemand<'_>,
    kinds: &mut [&mut dyn DemandedValues],
    dependencies: Arc<ComputationDependencyRows>,
    mut first_program: Option<PreparedBuildMachineProgram>,
    demanded: Option<Arc<crate::source_state::references::DeclarationSelection>>,
    accounting: &mut SourceCompletionAccounting,
    timings: &mut crate::CompileTimings,
) -> Result<(), Vec<Diagnostic>> {
    // A value's position in the order, as its kind and its number there.
    let total_places: usize = kinds.iter().map(|values| values.len()).sum();
    if total_places == 0 {
        return Ok(());
    }
    let mut places = Vec::with_capacity(total_places);
    let mut direct = Vec::new();
    for (kind, values) in kinds.iter().enumerate() {
        let start = places.len();
        values.direct_dependencies(program, &mut |reader, needed| {
            assert!(reader < values.len() && needed < values.len());
            direct.push((start + reader, start + needed));
        });
        for value in 0..values.len() {
            places.push((kind, value));
        }
    }
    let mut visited_stamp = vec![0u32; program.symbols.symbols().nodes().len()];
    let mut stamp = 0u32;
    let mut pending_scratch = Vec::new();
    let mut described_scratch = Vec::new();
    let mut source_scratch = Vec::new();
    let mut reads = Vec::with_capacity(places.len());
    for &(kind, value) in &places {
        stamp = stamp.wrapping_add(1);
        if stamp == 0 {
            visited_stamp.fill(0);
            stamp = 1;
        }
        let executed = computation_reach(
            program,
            &dependencies,
            kinds[kind].roots(value),
            &mut visited_stamp,
            stamp,
            &mut pending_scratch,
            &mut described_scratch,
            &mut source_scratch,
        );
        kinds[kind].reaches(program, value, &source_scratch);
        reads.push(executed);
    }
    let mut order = {
        let holders = places
            .iter()
            .map(|&(kind, value)| kinds[kind].holders(value))
            .collect::<Vec<_>>();
        let waits_for_itself = places
            .iter()
            .map(|&(kind, _)| kinds[kind].waits_for_itself())
            .collect::<Vec<_>>();
        DemandOrder::with_dependencies(&holders, &reads, &waits_for_itself, &mut direct)
    };
    drop(direct);
    drop(reads);
    // Every round holds at least one value and settles each value it holds,
    // and a round with no value refuses the request. So the loop takes at
    // most `places.len()` rounds, and no value is evaluated twice.
    let shared_layouts = first_program
        .as_ref()
        .and_then(PreparedBuildMachineProgram::shared_layouts);
    for number in 0.. {
        let round = match order.next_round() {
            Round::Finished => break,
            Round::NoFirstStep(circle) => {
                return Err(no_first_step(program, kinds, &places, &circle));
            }
            Round::Evaluate(round) => round,
        };
        // The bootstrap and the first round read the same typed declarations.
        let calls = match first_program.take() {
            Some(calls) => calls,
            None => PreparedBuildMachineProgram::prepare_for(
                program,
                demand.authority.clone(),
                demand.compilation.purpose,
                demand.source_consent.clone(),
            )?
            .with_demanded(demanded.clone())
            .with_source_dependencies(Some(Arc::clone(&dependencies)))
            .with_shared_layouts(shared_layouts.clone()),
        };
        let mut judged = RoundProgram::from_calls(calls, number);
        // Each kind names the calls its values in this round will make
        // before any of them is evaluated.
        let mut demands: Vec<_> = round
            .into_iter()
            .map(|position| {
                let (kind, value) = places[position];
                RoundDemand {
                    position,
                    kind,
                    value,
                    call: None,
                }
            })
            .collect();
        // DemandOrder returns positions in order, and places groups them by kind.
        for family in demands.chunk_by_mut(|a, b| a.kind == b.kind) {
            kinds[family[0].kind].plan_round(family, &judged, program);
        }
        let share_start = timings.is_enabled().then(std::time::Instant::now);
        let planned_calls = demands
            .iter()
            .filter(|demand| demand.call.is_some())
            .count();
        if planned_calls > 1 {
            let mut plans = Vec::with_capacity(planned_calls);
            for demand in &demands {
                if let Some(call) = &demand.call {
                    plans.push(call.clone());
                }
            }
            judged.share_calls(plans);
        }
        if let Some(start) = share_start {
            timings.add_completed(
                artifacts::compile_timings::StageMeta::new(
                    "preparation / share round callers",
                    "PlannedCalls",
                    "RoundCallers",
                ),
                start.elapsed().as_micros(),
            );
        }
        let mut served = false;
        // Keep at most one checked invocation per available worker before
        // installing results. Each job checks its own entry. Execution and
        // refusal reporting follow the same order as on a single worker.
        for batch in demands.chunks(worker_budget::current_workers()) {
            let start = timings.is_enabled().then(std::time::Instant::now);
            let results = judged.judge_batch(batch, kinds);
            if let Some(start) = start {
                timings.add_completed(
                    artifacts::compile_timings::StageMeta::new(
                        "preparation / judge value calls",
                        "PlannedCalls",
                        "JudgedCalls",
                    ),
                    start.elapsed().as_micros(),
                );
            }
            for (demand, call) in batch.iter().zip(results) {
                let (kind, value) = (demand.kind, demand.value);
                let phase = [
                    "preparation / execute layouts",
                    "preparation / evaluate access plans",
                    "preparation / evaluate const arguments",
                    "preparation / evaluate initializers",
                ][kind];
                timings.record_result(
                    artifacts::compile_timings::StageMeta::new(
                        phase,
                        "DemandedValue",
                        "EvaluatedValue",
                    ),
                    || kinds[kind].evaluate(value, &judged, call, program, accounting),
                )?;
                served |= kinds[kind].serves_recorded_requests();
                order.settle(demand.position);
            }
        }
        if served {
            super::frontier::refresh_evaluated_requests(program)?;
        }
    }
    Ok(())
}

/// The refusal for values that each wait for the next, the last for the
/// first. It points at the first and adds a note at each other one.
fn no_first_step(
    program: &TypedTrees,
    kinds: &[&mut dyn DemandedValues],
    places: &[(usize, usize)],
    circle: &[usize],
) -> Vec<Diagnostic> {
    let describe = |position: usize| {
        let (kind, value) = places[position];
        kinds[kind].description(program, value)
    };
    let span = |position: usize| {
        let (kind, value) = places[position];
        kinds[kind].source_span(program, value)
    };
    let Some((&first, rest)) = circle.split_first() else {
        return vec![
            Diagnostic::error("compile-time evaluation has no first step")
                .with_refusal_kind(DriverRefusalKind::CompileTimeEvaluationCycle),
        ];
    };
    let name = describe(first);
    let message = if rest.is_empty() {
        format!("{name} needs its own value, so its evaluation has no first step")
    } else {
        let mut message = format!("{name} needs ");
        for &position in rest {
            message.push_str(&describe(position));
            message.push_str(", which needs ");
        }
        message.push_str(&name);
        message.push_str(": none of them can be evaluated first");
        message
    };
    let mut error =
        Diagnostic::error(message).with_refusal_kind(DriverRefusalKind::CompileTimeEvaluationCycle);
    if let Some(span) = span(first) {
        error = error.with_source_span(span);
    }
    let mut diagnostics = Vec::with_capacity(1 + rest.len());
    diagnostics.push(error);
    for &position in rest {
        let mut note = Diagnostic::note(format!("{} is part of that circle", describe(position)));
        if let Some(span) = span(position) {
            note = note.with_source_span(span);
        }
        diagnostics.push(note);
    }
    diagnostics
}

/// Symbols of `reflect::callable` machines and their states, collected once
/// before scanning expressions so non-reflection calls avoid machine/state
/// table lookups and programs without `reflect::callable` skip the scan.
pub(crate) fn reflect_callable_targets(typed: &TypedTrees) -> Vec<SymbolHandle> {
    use language_core::core_vocabulary::{CoreVocabulary, ReflectionDeclaration};
    let mut targets = Vec::new();
    for machine in typed.machines() {
        if typed.core_vocabulary(machine.symbol)
            == Some(CoreVocabulary::Reflection(ReflectionDeclaration::Callable))
        {
            targets.push(machine.symbol);
            targets.extend(typed.machine_states(machine).iter().map(|s| s.symbol));
        }
    }
    targets
}

/// Pre-indexed `LayoutStorageData` declarations and closed generic-instance
/// data types whose `generic_instance` names one, letting flat
/// `type_reference_rows()` scans skip `layout_storage_arguments` on ordinary
/// `Named` and `Generic` types.
pub(crate) struct LayoutStorageCandidates {
    layout_data_symbols: Vec<SymbolHandle>,
    instance_symbols: Vec<SymbolHandle>,
}

impl LayoutStorageCandidates {
    pub(crate) fn of(typed: &TypedTrees) -> Self {
        use language_core::sealed_intrinsics::SealedIntrinsic;
        use typed_trees::source_state::types::TypeReferenceNode;

        let mut layout_data_symbols = Vec::new();
        for definition in typed.data_definitions() {
            if typed.core_layout_declaration(definition.symbol, SealedIntrinsic::LayoutStorageData)
            {
                layout_data_symbols.push(definition.symbol);
            }
        }
        let mut instance_symbols = Vec::new();
        if !layout_data_symbols.is_empty() {
            for definition in typed.data_definitions() {
                if let Some(instance) = definition.generic_instance
                    && let TypeReferenceNode::Generic { base_symbol, .. } =
                        typed.type_reference_table.type_reference(instance)
                    && layout_data_symbols.contains(base_symbol)
                {
                    instance_symbols.push(definition.symbol);
                }
            }
        }
        Self {
            layout_data_symbols,
            instance_symbols,
        }
    }

    pub(super) fn is_empty(&self) -> bool {
        self.layout_data_symbols.is_empty()
    }

    #[inline]
    fn contains_symbol(symbols: &[SymbolHandle], needle: &SymbolHandle) -> bool {
        match symbols {
            [] => false,
            [only] => only == needle,
            many => many.contains(needle),
        }
    }

    pub(crate) fn may_match(
        &self,
        typed: &TypedTrees,
        reference: typed_trees::source_state::types::TypeReferenceHandle,
        node: &typed_trees::source_state::types::TypeReferenceNode,
    ) -> bool {
        use typed_trees::source_state::types::TypeReferenceNode;
        if self.layout_data_symbols.is_empty() {
            return false;
        }
        let target = if matches!(node, TypeReferenceNode::Constrained { .. }) {
            let unconstrained = typed
                .type_reference_table
                .unconstrained_type_reference(reference);
            typed.type_reference_table.type_reference(unconstrained)
        } else {
            node
        };
        match target {
            TypeReferenceNode::Generic {
                base_symbol,
                lifetime_arguments,
                ..
            } => {
                lifetime_arguments.is_empty()
                    && Self::contains_symbol(&self.layout_data_symbols, base_symbol)
            }
            TypeReferenceNode::Named { symbol, .. } => {
                Self::contains_symbol(&self.instance_symbols, symbol)
            }
            _ => false,
        }
    }
}

/// Evaluates everything `demand` asks of `program`.
#[cfg(test)]
pub(crate) fn evaluate_demanded_values(
    program: &mut TypedTrees,
    demand: &ValueDemand<'_>,
    accounting: &mut SourceCompletionAccounting,
) -> Result<EvaluatedValues, Vec<Diagnostic>> {
    evaluate_demanded_values_with_timings(program, demand, accounting, &mut Default::default())
}

fn specialized_scopes(
    program: &TypedTrees,
    demand: &ValueDemand<'_>,
    entries: &[(prepared_source::EntryApplication, SymbolHandle)],
) -> Result<Vec<FixedLayoutTargetScope>, Vec<Diagnostic>> {
    let mut scopes = demand.layout_scopes.to_vec();
    for (application, closed) in entries {
        let handle = application.in_source(program).ok_or_else(|| {
            vec![
                Diagnostic::error("specialized layout entry belongs to another source")
                    .with_refusal_kind(DriverRefusalKind::FixedLayoutScopeInvalid),
            ]
        })?;
        let template = program
            .expression_table
            .static_machine_application(handle)
            .registration_operation;
        for scope in &mut scopes {
            if scope.entry_declarations.contains(&template)
                && !scope.entry_declarations.contains(closed)
            {
                scope.entry_declarations.push(*closed);
            }
        }
    }
    if program.captured_machine_applications.is_empty() {
        return Ok(scopes);
    }
    for scope in &mut scopes {
        for selection in &scope.provider_declarations {
            if !selection.provider_type.applied {
                continue;
            }
            let handle =
                provider_choice_inputs::source_application(selection.provider_type.application);
            if !program.product_operand_applications.is_valid(handle) {
                continue;
            }
            let operand = program.product_operand_applications.get(handle);
            let Some(record) = operand.implementation.as_ref() else {
                continue;
            };
            for (_, capture) in program.captured_machine_applications.iter() {
                if capture.conformance_application.declaration == record.declaration
                    && capture.conformance_application.identity_encoding == record.identity_encoding
                    && program
                        .expression_table
                        .static_machine_application(capture.binding_application())
                        .lexical_owner
                        == operand.owner
                {
                    for declaration in &capture.declarations {
                        if !scope.entry_declarations.contains(&declaration.instance) {
                            scope.entry_declarations.push(declaration.instance);
                        }
                    }
                }
            }
        }
    }
    Ok(scopes)
}

/// A machine or data specialization can close a const argument expression that
/// was open in its template (`u<bits::<T>()>`, `[u8; bits::<T>()]`). Settle
/// those newly closed expressions using the same checked evaluator and
/// accounting as the initial demand pass.
pub(crate) fn evaluate_specialized_const_arguments(
    program: &mut TypedTrees,
    demand: &ValueDemand<'_>,
    entries: &[(prepared_source::EntryApplication, SymbolHandle)],
    accounting: &mut SourceCompletionAccounting,
) -> Result<Vec<prepared_source::ValueInputs>, Vec<Diagnostic>> {
    let scopes = specialized_scopes(program, demand, entries)?;
    let dependencies = ComputationDependencyRows::of(program);
    let demanded = super::demanded_declarations(
        program,
        demand.compilation,
        &scopes,
        &dependencies,
        demand.deferred_subject_machines,
    )
    .map_err(|reason| {
        vec![
            Diagnostic::error(reason)
                .with_refusal_kind(DriverRefusalKind::CompileTimeInvocationFailed),
        ]
    })?;
    let mut arguments =
        super::constants::Arguments::demanded(program, &demanded, demand.constant_providers);
    if arguments.len() == 0 {
        return Ok(Vec::new());
    }
    settle_in_demand_order(
        program,
        demand,
        &mut [&mut arguments],
        std::sync::Arc::new(dependencies),
        None,
        Some(std::sync::Arc::new(demanded)),
        accounting,
        &mut Default::default(),
    )?;
    Ok(arguments.into_inputs())
}

/// A closed call can introduce a storage type that did not exist when its
/// template's constants were evaluated. Settle only missing target layouts,
/// using the same declaration closure, policy execution and accounting as the
/// original demands. Give stage 04 the layout tables alone.
pub(crate) fn evaluate_specialized_layouts(
    program: &TypedTrees,
    demand: &ValueDemand<'_>,
    entries: &[(prepared_source::EntryApplication, SymbolHandle)],
    accounting: &mut SourceCompletionAccounting,
) -> Result<Option<crate::source_state::layout_storage::EvaluatedLayoutTables>, Vec<Diagnostic>> {
    let scopes = specialized_scopes(program, demand, entries)?;
    if !super::fixed_layouts::has_missing_closed_storage(program, &scopes) {
        return Ok(None);
    }
    let dependencies = ComputationDependencyRows::of(program);
    let checked = super::demanded_declarations(
        program,
        demand.compilation,
        &scopes,
        &dependencies,
        demand.deferred_subject_machines,
    )
    .map_err(|reason| {
        vec![
            Diagnostic::error(reason).with_refusal_kind(DriverRefusalKind::FixedLayoutScopeInvalid),
        ]
    })?;
    let mut layouts =
        super::fixed_layouts::Layouts::inventory(program, &scopes, &checked, &dependencies)?;
    layouts.retain_missing_targets(program);
    if layouts.len() == 0 {
        return Ok(None);
    }
    let mut evaluated = program.clone();
    let shared_dependencies = std::sync::Arc::new(dependencies);
    settle_in_demand_order(
        &mut evaluated,
        demand,
        &mut [&mut layouts],
        shared_dependencies,
        None,
        Some(std::sync::Arc::new(checked)),
        accounting,
        &mut Default::default(),
    )?;
    Ok(Some(
        crate::source_state::layout_storage::EvaluatedLayoutTables::from_evaluated(evaluated),
    ))
}

pub(crate) fn evaluate_demanded_values_with_timings(
    program: &mut TypedTrees,
    demand: &ValueDemand<'_>,
    accounting: &mut SourceCompletionAccounting,
    timings: &mut crate::CompileTimings,
) -> Result<EvaluatedValues, Vec<Diagnostic>> {
    use artifacts::compile_timings::StageMeta;
    let start = timings.is_enabled().then(std::time::Instant::now);
    super::constants::retain_evaluation_entries(program)?;
    // Finding the demanded values changes no declaration's dependencies (a
    // layout demand only refreshes refusal rows), so one inventory of them
    // serves every kind and the demand order.
    let dependencies = ComputationDependencyRows::of(program);
    let demanded = super::demanded_declarations(
        program,
        demand.compilation,
        demand.layout_scopes,
        &dependencies,
        demand.deferred_subject_machines,
    )
    .map_err(|reason| {
        vec![
            Diagnostic::error(reason)
                .with_refusal_kind(DriverRefusalKind::CompileTimeInvocationFailed),
        ]
    })?;
    let mut layouts = super::fixed_layouts::Layouts::demanded(
        program,
        demand.layout_scopes,
        &demanded,
        &dependencies,
    )?;
    let layout_root_count: usize = (0..layouts.len())
        .map(|value| (&layouts as &dyn DemandedValues).roots(value).len())
        .sum();
    let mut layout_roots = Vec::with_capacity(layout_root_count);
    for value in 0..layouts.len() {
        layout_roots.extend_from_slice((&layouts as &dyn DemandedValues).roots(value));
    }
    let (mut plans, mut arguments, mut initializers) = if worker_budget::current_workers() > 1 {
        let (plans_res, (arguments, init_res)) = worker_budget::join(
            || {
                super::domain_access_plans::AccessPlans::demanded(
                    program,
                    demand.compilation,
                    demand.layout_scopes,
                    demand.constant_providers.build,
                    &layout_roots,
                    &dependencies,
                )
            },
            || {
                worker_budget::join(
                    || {
                        super::constants::Arguments::demanded(
                            program,
                            &demanded,
                            demand.constant_providers,
                        )
                    },
                    || {
                        super::constants::Initializers::demanded(
                            program,
                            &demanded,
                            demand.layout_scopes,
                            demand.constant_providers,
                            &dependencies,
                        )
                    },
                )
            },
        );
        let plans = plans_res.map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(DriverRefusalKind::DomainAccessPlanInvalid),
            ]
        })?;
        (plans, arguments, init_res?)
    } else {
        let plans = super::domain_access_plans::AccessPlans::demanded(
            program,
            demand.compilation,
            demand.layout_scopes,
            demand.constant_providers.build,
            &layout_roots,
            &dependencies,
        )
        .map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(DriverRefusalKind::DomainAccessPlanInvalid),
            ]
        })?;
        let arguments =
            super::constants::Arguments::demanded(program, &demanded, demand.constant_providers);
        let initializers = super::constants::Initializers::demanded(
            program,
            &demanded,
            demand.layout_scopes,
            demand.constant_providers,
            &dependencies,
        )?;
        (plans, arguments, initializers)
    };
    if let Some(start) = start {
        timings.add_completed(
            StageMeta::new(
                "preparation / discover values",
                "TypedTrees",
                "DemandedValues",
            ),
            start.elapsed().as_micros(),
        );
    }
    let demanded_shared = std::sync::Arc::new(demanded);
    let shared_dependencies = std::sync::Arc::new(dependencies);
    let first_program = timings.record_result(
        StageMeta::new(
            "preparation / check layout policies",
            "PolicyCalls",
            "CheckedPolicies",
        ),
        || {
            Ok::<_, Vec<Diagnostic>>(if layouts.len() == 0 {
                None
            } else {
                let non_layout_kinds: [&dyn DemandedValues; 3] =
                    [&plans, &arguments, &initializers];
                let holder_count: usize = non_layout_kinds
                    .iter()
                    .flat_map(|kind| (0..kind.len()).map(|value| kind.holders(value).len()))
                    .sum();
                let mut non_layout_holders = Vec::with_capacity(holder_count);
                for kind in non_layout_kinds {
                    for value in 0..kind.len() {
                        non_layout_holders.extend_from_slice(kind.holders(value));
                    }
                }
                let mut bootstrap = PreparedBuildMachineProgram::prepare_for(
                    program,
                    demand.authority.clone(),
                    demand.compilation.purpose,
                    demand.source_consent.clone(),
                )?
                .with_demanded(Some(std::sync::Arc::clone(&demanded_shared)))
                .with_source_dependencies(Some(std::sync::Arc::clone(&shared_dependencies)));
                let precompiled = layouts.precompile_plans(
                    program,
                    &bootstrap,
                    &non_layout_holders,
                    &shared_dependencies,
                );
                bootstrap.precompile_layout_policies(precompiled);
                Some(bootstrap)
            })
        },
    )?;
    settle_in_demand_order(
        program,
        demand,
        &mut [&mut layouts, &mut plans, &mut arguments, &mut initializers],
        shared_dependencies,
        first_program,
        Some(std::sync::Arc::clone(&demanded_shared)),
        accounting,
        timings,
    )?;
    let mut inputs = arguments.into_inputs();
    let (constants, constant_reaches) = initializers.into_inputs();
    accounting.record_constant_reaches(
        constant_reaches
            .rows()
            .iter()
            .map(|(symbol, reached)| (*symbol, reached.clone())),
    );
    inputs.extend(constants);
    let demanded =
        std::sync::Arc::try_unwrap(demanded_shared).unwrap_or_else(|shared| (*shared).clone());
    Ok(EvaluatedValues {
        inputs,
        constant_reaches,
        demanded,
    })
}
