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

use rayon::prelude::*;
use std::sync::Arc;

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
        if batch.len() == 1 {
            return vec![None];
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
    if !super::fixed_layouts::has_missing_closed_storage(program, &scopes) {
        return Ok(None);
    }
    let dependencies = ComputationDependencyRows::of(program);
    let checked = super::demanded_declarations(program, demand.compilation, &scopes, &dependencies)
        .map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(DriverRefusalKind::FixedLayoutScopeInvalid),
            ]
        })?;
    let mut layouts =
        super::fixed_layouts::Layouts::inventory(program, &scopes, &checked, &dependencies)?;
    layouts.retain_missing_targets(program);
    if layouts.len() == 0 {
        return Ok(None);
    }
    let mut evaluated = program.clone();
    settle_in_demand_order(
        &mut evaluated,
        demand,
        &mut [&mut layouts],
        dependencies,
        None,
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
    let mut plans = super::domain_access_plans::AccessPlans::demanded(program, &demanded);
    let mut arguments =
        super::constants::Arguments::demanded(program, &demanded, demand.constant_providers);
    let mut initializers = super::constants::Initializers::demanded(
        program,
        &demanded,
        demand.layout_scopes,
        demand.constant_providers,
        &dependencies,
    )?;
    let mut non_layout_holders = Vec::new();
    for kind in [&plans as &dyn DemandedValues, &arguments, &initializers] {
        for value in 0..kind.len() {
            non_layout_holders.extend_from_slice(kind.holders(value));
        }
    }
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
                let mut bootstrap = PreparedBuildMachineProgram::prepare_for(
                    program,
                    demand.authority.clone(),
                    demand.compilation.purpose,
                    demand.source_consent.clone(),
                )?;
                let precompiled = layouts.precompile_plans(
                    program,
                    &bootstrap,
                    &non_layout_holders,
                    &dependencies,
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
        dependencies,
        first_program,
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
    Ok(EvaluatedValues {
        inputs,
        constant_reaches,
    })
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
) -> (Vec<SymbolHandle>, Vec<SymbolHandle>) {
    let rows = dependencies.rows();
    let mut pending = start.to_vec();
    let mut described = Vec::new();
    let mut source = Vec::new();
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
        let Err(position) = source.binary_search_by_key(&key(symbol), |symbol| key(*symbol)) else {
            continue;
        };
        source.insert(position, symbol);
        if executes {
            executed.push(symbol);
        }
        if let Ok(index) = rows.binary_search_by_key(&key(symbol), |(symbol, _)| key(*symbol)) {
            let only_described = dependencies.described_dependencies(symbol);
            for &edge in &rows[index].1 {
                if executes
                    && only_described
                        .binary_search_by_key(&key(edge), |symbol| key(*symbol))
                        .is_err()
                {
                    pending.push(edge);
                } else {
                    described.push(edge);
                }
            }
        }
    }
    executed.sort_unstable_by_key(|symbol| key(*symbol));
    (source, executed)
}

/// Evaluates every value of `kinds` once, each after the values it waits for.
/// `dependencies` must be built from `program` as it is now; they are
/// dropped before the first value changes it.
///
/// A value waits for another when its computation reaches a declaration that
/// holds the other. Values that wait for nothing unsettled form a round, are
/// judged in one copy of the program and store their results. Values that
/// all wait on each other are refused, each named in the diagnostic.
fn settle_in_demand_order(
    program: &mut TypedTrees,
    demand: &ValueDemand<'_>,
    kinds: &mut [&mut dyn DemandedValues],
    dependencies: ComputationDependencyRows,
    mut first_program: Option<PreparedBuildMachineProgram>,
    accounting: &mut SourceCompletionAccounting,
    timings: &mut crate::CompileTimings,
) -> Result<(), Vec<Diagnostic>> {
    // A value's position in the order, as its kind and its number there.
    let places = kinds
        .iter()
        .enumerate()
        .flat_map(|(kind, values)| (0..values.len()).map(move |value| (kind, value)))
        .collect::<Vec<_>>();
    if places.is_empty() {
        return Ok(());
    }
    let mut reads = Vec::with_capacity(places.len());
    for &(kind, value) in &places {
        let (source, executed) =
            computation_reach(program, &dependencies, kinds[kind].roots(value));
        kinds[kind].reaches(program, value, &source);
        reads.push(executed);
    }
    drop(dependencies);
    let mut order = {
        let holders = places
            .iter()
            .map(|&(kind, value)| kinds[kind].holders(value))
            .collect::<Vec<_>>();
        let waits_for_itself = places
            .iter()
            .map(|&(kind, _)| kinds[kind].waits_for_itself())
            .collect::<Vec<_>>();
        DemandOrder::with_dependencies(&holders, &reads, &waits_for_itself, |_, _, _| true)
    };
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
        judged.share_calls(
            demands
                .iter()
                .filter_map(|demand| demand.call.clone())
                .collect(),
        );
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
    let mut diagnostics = vec![error];
    for &position in rest {
        let mut note = Diagnostic::note(format!("{} is part of that circle", describe(position)));
        if let Some(span) = span(position) {
            note = note.with_source_span(span);
        }
        diagnostics.push(note);
    }
    diagnostics
}
