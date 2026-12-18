// Advisory logical work analysis over published `TerminalModule` artifacts.
//
// Given a published entry (or a named published helper via `analyze_helper`), we
// walk its executable control-flow graph (`paths.rs`) and charge every operation
// and terminator according to `WorkSchedule::CURRENT`. Work accumulates across
// three disjoint exit channels (`Paths { normal, stopped, back }` in `work.rs`),
// each holding a symbolic `Bound` (`expr + offset`, optional numeric `maximum`,
// and `resolved` provenance flag). Unsigned scalar facts (`inputs.rs`) and
// byte/element/array view lengths (`views.rs`) flow forward along each path;
// entry scalar maxima come strictly from unconditional conjuncts in
// `machine.requires`.
//
// Each machine may contain at most one control cycle. When the walk enters a
// cycle header, we check that the header is a simple guard block, recognize a
// countdown or count-up `Traversal`, walk the body while verifying that every
// backedge steps the counter by 1 and preserves all other unsigned scalars and
// view lengths, and finally multiply the backedge cost by the traversal count.
// Successful, attribution-free callee walks are memoized in a 1024-slot
// direct-mapped table (`summaries.rs`).
//
// Every analysis runs under a bounded exploration budget (`Fuel`, default
// 250_000 steps, capped at 2_000_000). If the initial pass exhausts
// `INLINE_DEPTH` (80), we retry once on a scoped worker thread with a 64 MiB
// stack up to `MAX_DEPTH` (512), spending only the remaining fuel. If the entry
// walk still fails, we salvage partial evidence by analyzing up to 64 other
// published machines independently with equal shares of whatever fuel remains,
// without inferring reachability or call counts.

// Scope boundary: this module is strictly advisory and read-only over already
// published Psi. We never request compilation, touch source files, execute Psi,
// admit new roots, or weaken checked entry requirements. We also do not attempt
// general termination proofs or arbitrary loop bounds: multiple control cycles
// in one machine, recursion without a quantitative summary, indirect
// `CallMachine` calls, compound loop headers, and unverified counter transfers
// all fail closed to `Incomplete`. External boundaries that may block or suspend
// report no finite response guarantee; other foreign boundaries report a missing
// summary. When the work algebra cannot close a nested scan, `estimate.rs` may
// attach a best-effort prose estimate to `RenderDetails`, which never builds a
// `Bound` or enters `Evidence`.

// Why `Report` keeps structured `Evidence` separate from `RenderDetails`:
// `Report::review_against` has to ignore presentation tweaks and exploration
// step counts while catching any change to the schedule, entry identity, budget,
// work ceiling, symbolic expression, input provenance, or attributions—and must
// refuse to clear review whenever either report is incomplete or carries an
// unresolved input origin.
//
// Why we retry `Failure::Depth` on a dedicated 64 MiB worker thread instead of
// always spawning one or raising `INLINE_DEPTH`: most published modules finish
// within 80 frames on the caller's stack with no thread-spawn overhead; only
// deep call/CFG chains pay for the scoped thread, and restarting from fresh
// state keeps the retry bounded by the same overall fuel budget.

mod estimate;
mod inputs;
mod paths;
mod summaries;
mod views;
mod work;

use inputs::{Facts, Number, Traversal};
use semantic_vocabulary::{
    BlockId, InvocationSite, MachineId, TargetMachineCallable, WorkScheduleIdentity,
};
use std::fmt::{self, Write};
use terminal_psi::{TerminalMachine, TerminalModule};
use terminal_work::WorkSchedule;
use work::{Bound, InputOrigin, Paths};

const SCHEDULE: WorkSchedule = WorkSchedule::CURRENT;
const DEFAULT_LIMIT: u64 = 250_000; // Default exploration fuel; `analyze_entry` hard-caps at 2_000_000.
const INLINE_DEPTH: usize = 80; // First-pass recursion ceiling on the caller's thread stack.
const MAX_DEPTH: usize = 512; // Retry recursion ceiling on the dedicated 64 MiB worker thread.
const DEEP_STACK_BYTES: usize = 64 * 1024 * 1024;
const MAX_ATTRIBUTIONS: usize = 64; // Cap per report; exceeding sets `attribution_truncated`.
const MAX_PARTIAL_HELPERS: usize = 64; // Cap on independent helper fallbacks after entry failure.
const MAX_ATTRIBUTION_ANCESTOR_NODES: usize = 2048; // Bounds ancestor AST cloning in nested loops.

/// Resolved identity of the published entry or helper machine analyzed by a report.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EntryIdentity {
    pub machine: MachineId,
    pub callable_path: String,
}

impl fmt::Display for EntryIdentity {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(output, "{}[m{}]", self.callable_path, self.machine.get())
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct CallStep {
    site: InvocationSite,
    callee: EntryIdentity,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct CallSite {
    entry: EntryIdentity,
    steps: Vec<CallStep>,
}

impl fmt::Display for CallSite {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(output, "{}", self.entry)?;
        for step in &self.steps {
            match step.site {
                InvocationSite::Operation(operation) => {
                    write!(output, " op {}", operation.get())?;
                }
                InvocationSite::Cleanup {
                    edge,
                    action_ordinal,
                } => {
                    write!(
                        output,
                        " cleanup edge {} action {action_ordinal}",
                        edge.get()
                    )?;
                }
                InvocationSite::InvokeNoNormal(edge) | InvocationSite::ExternalCompletion(edge) => {
                    write!(output, " edge {}", edge.get())?;
                }
            }
            write!(output, " → {}", step.callee)?;
        }
        Ok(())
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Attribution {
    CleanupCall {
        site: CallSite,
    },
    Traversal {
        site: CallSite,
        block: BlockId,
        extent: Bound,
    },
    TriangularVisits {
        site: CallSite,
        block: BlockId,
        ancestors: Vec<Bound>,
        outer: Bound,
        maximum_pairs: Option<u64>,
    },
    FixedInnerTraversal {
        site: CallSite,
        block: BlockId,
        ancestors: Vec<Bound>,
        outer: Bound,
        inner: Bound,
        maximum_visits: Option<u64>,
    },
    RepeatedTraversal {
        site: CallSite,
        block: BlockId,
        ancestors: Vec<Bound>,
        outer: Bound,
        inner: Bound,
        maximum_visits: Option<u64>,
    },
}

impl Attribution {
    fn collect_origins(&self, origins: &mut Vec<InputOrigin>) {
        match self {
            Self::CleanupCall { .. } => {}
            Self::Traversal { extent, .. } => extent.collect_origins(origins),
            Self::TriangularVisits {
                ancestors, outer, ..
            } => {
                for ancestor in ancestors {
                    ancestor.collect_origins(origins);
                }
                outer.collect_origins(origins);
            }
            Self::FixedInnerTraversal {
                ancestors,
                outer,
                inner,
                ..
            }
            | Self::RepeatedTraversal {
                ancestors,
                outer,
                inner,
                ..
            } => {
                for ancestor in ancestors {
                    ancestor.collect_origins(origins);
                }
                outer.collect_origins(origins);
                inner.collect_origins(origins);
            }
        }
    }
}

impl fmt::Display for Attribution {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::CleanupCall { site } => write!(output, "cleanup call {site}"),
            Self::Traversal {
                site,
                block,
                extent,
            } => {
                write!(
                    output,
                    "traversal {site} block {} ≤ {extent} (maximum {})",
                    block.get(),
                    DisplayMaximum(extent.maximum)
                )
            }
            Self::TriangularVisits {
                site,
                block,
                ancestors,
                outer,
                maximum_pairs,
            } => {
                write!(
                    output,
                    "triangular visits at {site} block {} ≤ ",
                    block.get()
                )?;
                for ancestor in ancestors {
                    write!(output, "{} × ", ancestor.display_factor())?;
                }
                let visits = if ancestors.is_empty() {
                    ""
                } else {
                    "visits to "
                };
                write!(
                    output,
                    "choose({outer}, 2) · maximum {} {visits}unordered distinct index pairs (separate from scheduled work)",
                    DisplayMaximum(*maximum_pairs)
                )
            }
            Self::FixedInnerTraversal {
                site,
                block,
                ancestors,
                outer,
                inner,
                maximum_visits,
            } => {
                write!(
                    output,
                    "fixed inner traversal at {site} block {} ≤ ",
                    block.get()
                )?;
                for ancestor in ancestors {
                    write!(output, "{} × ", ancestor.display_factor())?;
                }
                write!(
                    output,
                    "{} × {} (inner visit bound {inner} per outer iteration, maximum {} visits per site)",
                    outer.display_factor(),
                    inner.display_factor(),
                    DisplayMaximum(*maximum_visits)
                )
            }
            Self::RepeatedTraversal {
                site,
                block,
                ancestors,
                outer,
                inner,
                maximum_visits,
            } => {
                write!(
                    output,
                    "repeated traversal at {site} block {} ≤ ",
                    block.get()
                )?;
                for ancestor in ancestors {
                    write!(output, "{} × ", ancestor.display_factor())?;
                }
                write!(
                    output,
                    "{} × {} (maximum {} visits per site)",
                    outer.display_factor(),
                    inner.display_factor(),
                    DisplayMaximum(*maximum_visits)
                )
            }
        }
    }
}

struct DisplayMaximum(Option<u64>);

impl fmt::Display for DisplayMaximum {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.0 {
            Some(value) => write!(output, "{value}"),
            None => output.write_str("unknown"),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum FailureKind {
    Depth,
    Limit,
    Overflow,
    Unsupported,
    External,
    MissingSummary,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum IncompleteReason {
    NoEntry,
    UnresolvedTraversalInput,
    AttributionTruncated,
    Failure(FailureKind),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Completeness {
    Complete,
    Incomplete(IncompleteReason),
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Evidence {
    schedule: WorkScheduleIdentity,
    entry: Option<EntryIdentity>,
    budget: Option<u64>,
    completeness: Completeness,
    work_bound: Option<Bound>,
    input_provenance: Vec<InputOrigin>, // Sorted, deduplicated origins across `work_bound` and `attributions`.
    attributions: Vec<Attribution>,
    attribution_truncated: bool, // Forces `is_complete()` false so truncated reports cannot clear review.
}

impl Evidence {
    fn is_complete(&self) -> bool {
        self.completeness == Completeness::Complete
            && !self.attribution_truncated
            && self.entry.is_some()
            && self.work_bound.as_ref().is_some_and(|bound| bound.resolved)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum PartialHelperOutcome {
    Numeric(u64),
    Symbolic(Bound),
    UnresolvedInput,
    Failed(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct PartialHelperSummary {
    site: CallSite,
    outcome: PartialHelperOutcome,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct RenderDetails {
    estimate: Option<String>,
    failure_message: Option<String>,
    failure_site: Option<CallSite>,
    partial_helpers: Vec<PartialHelperSummary>,
    partial_helpers_truncated: bool,
    steps_used: u64,
    step_limit: u64,
}

#[derive(Debug)]
enum Failure {
    Depth,
    Limit,
    Overflow,
    Unsupported(&'static str),
    External(String),
    MissingSummary(String),
}

impl Failure {
    fn kind(&self) -> FailureKind {
        match self {
            Failure::Depth => FailureKind::Depth,
            Failure::Limit => FailureKind::Limit,
            Failure::Overflow => FailureKind::Overflow,
            Failure::Unsupported(_) => FailureKind::Unsupported,
            Failure::External(_) => FailureKind::External,
            Failure::MissingSummary(_) => FailureKind::MissingSummary,
        }
    }

    fn message(&self) -> String {
        match self {
            Failure::Depth => "Unknown: analysis nesting limit exhausted".into(),
            Failure::Limit => "Unknown: analysis limit exhausted".into(),
            Failure::Overflow => "Unknown: logical work overflow".into(),
            Failure::Unsupported(reason) => format!("Unknown: {reason}"),
            Failure::MissingSummary(site) => {
                format!("Unknown: missing foreign summary for {site}")
            }
            Failure::External(site) => format!(
                "No finite response guarantee: possible wait at {site}. Logical work unknown without a completion summary"
            ),
        }
    }
}

/// Qualified callable path from the published Psi declaration, when present.
pub fn display_path(module: &TerminalModule, id: MachineId) -> String {
    module
        .machine(id)
        .and_then(|machine| machine.declaration.as_ref())
        .and_then(|declaration| module.identities.text(declaration.callable))
        .filter(|text| text.len() < 4096)
        .map(application_identity::type_identity::callable_display_path)
        .unwrap_or_default()
        .into_owned()
}

struct Fuel(u64);
impl Fuel {
    fn pay(&mut self, amount: usize) -> Result<(), Failure> {
        self.0 = self.0.checked_sub(amount as u64).ok_or(Failure::Limit)?;
        Ok(())
    }
}

struct Analysis<'module> {
    module: &'module TerminalModule,
    fuel: Fuel,
    depth_limit: usize,
    stack: Vec<MachineId>, // Active call chain; any repeat fails closed as unannotated recursion.
    summaries: summaries::Summaries,
    entry_identity: EntryIdentity,
    call_steps: Vec<CallStep>,
    attributions: Vec<Attribution>,
    attribution_truncated: bool,
    estimate: Option<String>,
    // :TraversalSerial — Monotonic counter incremented whenever we enter a
    // recognized traversal or reuse a cached callee summary that traversed a
    // loop. `paths.rs` compares `serial` before and after walking a block so
    // any suffix that depended on loop bindings is kept out of the
    // context-free `Frame::suffixes` table.
    serial: usize,
    loops: Vec<(usize, Bound)>, // Enclosing `(serial, count)` stack for nested/triangular attribution.
    unresolved_input: bool, // Sticky flag; any unresolved traversal extent marks the report incomplete.
}

struct Frame<'module> {
    machine: &'module TerminalMachine,
    cycle: Vec<BlockId>, // Members of this machine's single control cycle, or empty if acyclic.
    header: Option<BlockId>, // Active cycle header while walking its body; `None` outside the cycle.
    // Acyclic suffixes with no traversal cannot depend on scalar bindings.
    suffixes: Vec<Option<Paths>>, // Indexed by `BlockId - 1`; populated only when `:TraversalSerial` is unchanged.
    traversal: Option<Traversal>, // Recognized loop counter/bound for the active `header`.
    header_lengths: Vec<(semantic_vocabulary::PlaceId, views::Length)>, // View lengths captured on header entry; backedges must match.
}

impl Analysis<'_> {
    fn entry_identity(&self, machine: MachineId) -> EntryIdentity {
        EntryIdentity {
            machine,
            callable_path: display_path(self.module, machine),
        }
    }

    fn current_call_site(&self) -> CallSite {
        CallSite {
            entry: self.entry_identity.clone(),
            steps: self.call_steps.clone(),
        }
    }

    fn record_attribution(&mut self, attribution: Attribution) {
        if self.attributions.len() < MAX_ATTRIBUTIONS {
            self.attributions.push(attribution);
        } else {
            self.attribution_truncated = true;
        }
    }

    fn invoke(
        &mut self,
        id: MachineId,
        arguments: &[Option<Number>],
        lengths: &[Option<views::Length>],
        depth: usize,
    ) -> Result<Paths, Failure> {
        if depth > self.depth_limit {
            return Err(Failure::Depth);
        }
        if self.stack.contains(&id) {
            return Err(Failure::Unsupported(
                "recursive call without a quantitative summary",
            ));
        }
        let context = summaries::Context {
            id,
            depth,
            enclosing: self.loops.last().map(|(serial, _)| *serial),
        };
        if let Some((paths, traversed)) = self.summaries.get(context, arguments, lengths) {
            self.fuel.pay(1)?;
            // :TraversalSerial — a cached callee that traversed a loop still
            // depended on incoming facts, so keep callers from caching its
            // enclosing block in the context-free suffix table.
            if traversed {
                self.serial += 1;
            }
            return Ok(paths);
        }
        let initial_serial = self.serial;
        let initial_attributions = self.attributions.len();
        let initial_truncated = self.attribution_truncated;
        let machine = self
            .module
            .machine(id)
            .ok_or(Failure::Unsupported("missing machine"))?;
        self.stack.push(id);
        self.fuel.pay(machine.blocks.len())?;
        for block in &machine.blocks {
            self.fuel.pay(block.operations.len())?;
            self.fuel.pay(block.parameters.len())?;
            for _ in block.terminator.edges() {
                self.fuel.pay(1)?;
            }
        }
        let mut cycles = terminal_semantics::control_graph::control_cycle_members(machine)
            .map_err(|_| Failure::Unsupported("control graph unavailable"))?;
        if cycles.len() > 1 {
            return Err(Failure::Unsupported(
                "multiple control cycles in one machine",
            ));
        }
        let mut facts = Facts::default();
        facts.lengths.bind(
            &machine.structural_parameters,
            if depth == 0 {
                views::Bindings::Entry(self.module)
            } else {
                views::Bindings::Transfer(lengths)
            },
            &mut self.fuel,
        )?;
        self.fuel.pay(machine.parameters.len())?;
        for (index, parameter) in machine.parameters.iter().enumerate() {
            if !inputs::unsigned(parameter) {
                continue;
            }
            let maximum = inputs::maximum(&machine.requires, parameter.id, &mut self.fuel)?;
            let mut number = if let Some(Some(argument)) = arguments.get(index) {
                let mut actual = argument.clone();
                if let Some(limit) = maximum
                    && actual.bound.maximum.is_none_or(|current| current > limit)
                {
                    actual.bound = actual.bound.capped(limit);
                }
                actual
            } else {
                let argument_index = index + 1;
                Number::new(if depth == 0 {
                    Bound::input(
                        InputOrigin::EntryScalar {
                            machine: id,
                            argument_index,
                        },
                        maximum,
                    )
                } else {
                    Bound::unresolved(
                        InputOrigin::UnresolvedCalleeScalar {
                            machine: id,
                            argument_index,
                        },
                        maximum,
                    )
                })
            };
            number.transfer = None;
            facts.set(parameter.id, Some(number), &mut self.fuel)?;
        }
        let mut frame = Frame {
            machine,
            cycle: cycles.pop().unwrap_or_default(),
            header: None,
            suffixes: vec![None; machine.blocks.len()],
            traversal: None,
            header_lengths: vec![],
        };
        let result = self.walk(&mut frame, machine.entry, facts, depth + 1, false)?;
        self.stack.pop();
        // Revisit attributed bodies until the report has reached its attribution
        // limit. Once truncated, a report stays truncated.
        if depth != 0
            && initial_attributions == self.attributions.len()
            && initial_truncated == self.attribution_truncated
        {
            self.summaries.remember(
                context,
                arguments,
                lengths,
                &result,
                initial_serial != self.serial,
            );
        }
        Ok(result)
    }

    fn describe(&mut self, traversal: &Traversal, block: BlockId) -> Result<(), Failure> {
        let extent = &traversal.count;
        self.unresolved_input |= !extent.resolved;
        if self.attributions.len() >= MAX_ATTRIBUTIONS {
            self.attribution_truncated = true;
            return Ok(());
        }
        let site = self.current_call_site();
        self.record_attribution(Attribution::Traversal {
            site: site.clone(),
            block,
            extent: extent.clone(),
        });
        if let Some(((serial, outer), ancestors)) = self.loops.split_last() {
            // A site in a callee runs once per enclosing traversal path.
            // Keep the immediate pair separate for triangular counts.
            self.fuel.pay(ancestors.len())?;
            let mut ancestor_bounds = Vec::with_capacity(ancestors.len());
            let mut ancestor_nodes = 0usize;
            let mut multiplier = Some(1u64);
            for (_, ancestor) in ancestors {
                self.fuel.pay(ancestor.storage_steps()?)?;
                ancestor_nodes = ancestor_nodes.saturating_add(ancestor.node_count());
                if ancestor_nodes > MAX_ATTRIBUTION_ANCESTOR_NODES {
                    return Err(Failure::Limit);
                }
                multiplier = multiply_maxima(multiplier, ancestor.maximum)?;
                ancestor_bounds.push(ancestor.clone());
            }
            if traversal.parent == Some(*serial) && traversal.step == -1 {
                let pairs = outer
                    .maximum
                    .map(|value| {
                        let product = u128::from(value) * u128::from(value.saturating_sub(1));
                        u64::try_from(product / 2).map_err(|_| Failure::Overflow)
                    })
                    .transpose()?;
                let maximum_pairs = multiply_maxima(multiplier, pairs)?;
                self.record_attribution(Attribution::TriangularVisits {
                    site,
                    block,
                    ancestors: ancestor_bounds,
                    outer: outer.clone(),
                    maximum_pairs,
                });
            } else {
                let maximum_visits =
                    multiply_maxima(multiplier, multiply_maxima(outer.maximum, extent.maximum)?)?;
                if extent.is_constant() {
                    self.record_attribution(Attribution::FixedInnerTraversal {
                        site,
                        block,
                        ancestors: ancestor_bounds,
                        outer: outer.clone(),
                        inner: extent.clone(),
                        maximum_visits,
                    });
                } else {
                    self.record_attribution(Attribution::RepeatedTraversal {
                        site,
                        block,
                        ancestors: ancestor_bounds,
                        outer: outer.clone(),
                        inner: extent.clone(),
                        maximum_visits,
                    });
                }
            }
        }
        Ok(())
    }
}

fn multiply_maxima(left: Option<u64>, right: Option<u64>) -> Result<Option<u64>, Failure> {
    left.zip(right)
        .map(|(first, second)| first.checked_mul(second).ok_or(Failure::Overflow))
        .transpose()
}

fn collect_input_provenance(
    work_bound: Option<&Bound>,
    attributions: &[Attribution],
) -> Vec<InputOrigin> {
    let mut origins = Vec::new();
    if let Some(bound) = work_bound {
        bound.collect_origins(&mut origins);
    }
    for attribution in attributions {
        attribution.collect_origins(&mut origins);
    }
    origins.sort_unstable();
    origins.dedup();
    origins
}

fn render(evidence: &Evidence, details: &RenderDetails) -> String {
    let mut output = format!(
        "Advisory Psi logical work · schedule {} · units per invocation under checked entry requirements\n",
        evidence.schedule.marker()
    );
    let Some(entry) = &evidence.entry else {
        output.push_str("Unknown: no executable entry. Select --machine.\n");
        return output;
    };
    let _ = writeln!(output, "Entry {entry}");
    match &evidence.work_bound {
        Some(bound) => {
            for attribution in &evidence.attributions {
                let _ = writeln!(output, "  {attribution}");
            }
            if evidence.attribution_truncated {
                output.push_str("  further attribution omitted\n");
            }
            if matches!(
                evidence.completeness,
                Completeness::Incomplete(IncompleteReason::UnresolvedTraversalInput)
            ) || !bound.resolved
            {
                output.push_str("Comparison incomplete: unresolved traversal input origin\n");
            }
            if let Some(maximum) = bound.maximum {
                let _ = writeln!(
                    output,
                    "Work ceiling ≤ {bound} units (at maxima: {maximum})"
                );
                if let Some(budget) = evidence.budget {
                    let comparison = if maximum <= budget {
                        "covered by ceiling"
                    } else {
                        "ceiling above budget, overrun not established"
                    };
                    let _ = writeln!(output, "Budget {budget} units · {comparison}");
                }
            } else {
                let _ = writeln!(
                    output,
                    "Unknown maximum: missing input bound or capacity. Symbolic work ≤ {bound} units"
                );
            }
        }
        None => {
            if let Some(estimate) = &details.estimate {
                let _ = writeln!(output, "{estimate}");
            }
            if let (Some(message), Some(site)) = (&details.failure_message, &details.failure_site) {
                let _ = writeln!(output, "{message} at {site}");
            }
            for attribution in &evidence.attributions {
                let _ = writeln!(output, "  {attribution}");
            }
            if evidence.attribution_truncated {
                output.push_str("  further attribution omitted\n");
            }
            if !details.partial_helpers.is_empty() || details.partial_helpers_truncated {
                output.push_str("Partial evidence · published helpers per independent invocation · reachability and call counts unknown\n");
                for helper in &details.partial_helpers {
                    match &helper.outcome {
                        PartialHelperOutcome::Numeric(maximum) => {
                            let _ = writeln!(output, "  {} ≤ {maximum} units", helper.site);
                        }
                        PartialHelperOutcome::Symbolic(bound) => {
                            let _ = writeln!(
                                output,
                                "  {} symbolic ≤ {bound} units (missing input bound)",
                                helper.site
                            );
                        }
                        PartialHelperOutcome::UnresolvedInput => {
                            let _ = writeln!(output, "  {} unknown traversal input", helper.site);
                        }
                        PartialHelperOutcome::Failed(message) => {
                            let _ = writeln!(output, "  {} · {message}", helper.site);
                        }
                    }
                }
                if details.partial_helpers_truncated {
                    output.push_str("  further helpers omitted\n");
                }
            }
        }
    }
    let _ = writeln!(
        output,
        "Analysis steps {} of {}",
        details.steps_used, details.step_limit
    );
    output
}

/// Analyze a published entry. The analysis limit pays for exploration, not Psi execution.
pub fn report(module: &TerminalModule, budget: Option<u64>, analysis_limit: Option<u64>) -> String {
    analyze(module, budget, analysis_limit).text
}

/// A rendered report backed by structured evidence for comparison.
/// Only complete evidence can compare unchanged. The schedule, selected entry,
/// call sites, expression, input provenance, maximum and optional budget all
/// participate independently of rendered prose or exploration counters.
pub struct Report {
    evidence: Evidence,
    text: String,
}

impl Report {
    fn from_evidence(evidence: Evidence, details: &RenderDetails) -> Self {
        let text = render(&evidence, details);
        Self { evidence, text }
    }

    pub fn text(&self) -> &str {
        &self.text
    }

    pub fn entry(&self) -> Option<&EntryIdentity> {
        self.evidence.entry.as_ref()
    }

    /// Return a review reason. This compares structured evidence, not rendered text or elapsed time.
    pub fn review_against(&self, baseline: &Self) -> Option<&'static str> {
        if !baseline.evidence.is_complete() || !self.evidence.is_complete() {
            return Some("incomplete analysis");
        }
        let (Some(before_bound), Some(after_bound)) = (
            baseline.evidence.work_bound.as_ref(),
            self.evidence.work_bound.as_ref(),
        ) else {
            return Some("incomplete analysis");
        };
        match (before_bound.maximum, after_bound.maximum) {
            (Some(before), Some(after)) if after > before => Some("work ceiling increased"),
            (Some(before), Some(after)) if after < before => Some("work ceiling decreased"),
            (None, Some(_)) | (Some(_), None) => Some("numeric coverage changed"),
            _ if baseline.evidence != self.evidence => {
                Some("entry, attribution or expression changed")
            }
            _ => None,
        }
    }
}

/// Analyze once and retain the result for comparison after releasing the module.
pub fn analyze(
    module: &TerminalModule,
    budget: Option<u64>,
    analysis_limit: Option<u64>,
) -> Report {
    analyze_entry(module, module.entry, budget, analysis_limit)
}

/// Select only from the published program. This cannot admit a new root or
/// bypass the product's checked interface.
pub fn analyze_helper(
    module: &TerminalModule,
    name: &str,
    budget: Option<u64>,
    analysis_limit: Option<u64>,
) -> Result<Report, String> {
    let mut matches = module.machines.iter().filter(|machine| {
        let path = display_path(module, machine.id);
        !path.is_empty()
            && (path == name
                || path
                    .rsplit_once("::")
                    .is_some_and(|(_, short)| short == name))
    });
    let helper = matches
        .next()
        .ok_or_else(|| format!("no published helper named {name}"))?;
    if matches.next().is_some() {
        return Err(format!(
            "ambiguous published helper {name}, specify its qualified path"
        ));
    }
    Ok(analyze_entry(
        module,
        Some(TargetMachineCallable::Machine(helper.id)),
        budget,
        analysis_limit,
    ))
}

fn analyze_entry(
    module: &TerminalModule,
    root: Option<TargetMachineCallable>,
    budget: Option<u64>,
    analysis_limit: Option<u64>,
) -> Report {
    let limit = analysis_limit.unwrap_or(DEFAULT_LIMIT).min(2_000_000);
    let schedule = SCHEDULE.identity();
    let Some(TargetMachineCallable::Machine(entry)) = root else {
        let evidence = Evidence {
            schedule,
            entry: None,
            budget,
            completeness: Completeness::Incomplete(IncompleteReason::NoEntry),
            work_bound: None,
            input_provenance: Vec::new(),
            attributions: Vec::new(),
            attribution_truncated: false,
        };
        return Report::from_evidence(evidence, &RenderDetails::default());
    };
    let start = |machine_id, remaining, depth_limit| Analysis {
        module,
        fuel: Fuel(remaining),
        depth_limit,
        stack: vec![],
        summaries: summaries::Summaries::default(),
        entry_identity: EntryIdentity {
            machine: machine_id,
            callable_path: display_path(module, machine_id),
        },
        call_steps: vec![],
        attributions: vec![],
        attribution_truncated: false,
        estimate: None,
        serial: 0,
        loops: vec![],
        unresolved_input: false,
    };
    let mut analysis = start(entry, limit, INLINE_DEPTH);
    let mut result = analysis.invoke(entry, &[], &[], 0).and_then(Paths::total);
    if matches!(result, Err(Failure::Depth)) {
        // A single retry on a bounded stack. Drop all partial facts and
        // summaries. The first attempt has already spent part of the limit.
        analysis = start(entry, analysis.fuel.0, MAX_DEPTH);
        result = std::thread::scope(|scope| {
            let worker = std::thread::Builder::new()
                .stack_size(DEEP_STACK_BYTES)
                .spawn_scoped(scope, || {
                    analysis.invoke(entry, &[], &[], 0).and_then(Paths::total)
                })
                .map_err(|_| Failure::Unsupported("analysis stack unavailable"))?;
            worker
                .join()
                .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
        });
    }
    let completeness = match &result {
        Ok(bound) if analysis.unresolved_input || !bound.resolved => {
            Completeness::Incomplete(IncompleteReason::UnresolvedTraversalInput)
        }
        Ok(_) if analysis.attribution_truncated => {
            Completeness::Incomplete(IncompleteReason::AttributionTruncated)
        }
        Ok(_) => Completeness::Complete,
        Err(failure) => Completeness::Incomplete(IncompleteReason::Failure(failure.kind())),
    };
    let mut details = RenderDetails {
        estimate: analysis.estimate.take(),
        step_limit: limit,
        ..RenderDetails::default()
    };
    let work_bound = match result {
        Ok(bound) => Some(bound),
        Err(reason) => {
            details.failure_message = Some(reason.message());
            details.failure_site = Some(analysis.current_call_site());
            // A failed walk can leave an active loop or caller on its stack.
            // Each helper gets fresh facts and a share of the *remaining*
            // entry fuel. No inferred reachability or invocation count.
            let mut remaining_helpers = module.machines.len().saturating_sub(1);
            for machine in &module.machines {
                if machine.id == entry {
                    continue;
                }
                if analysis.fuel.pay(1).is_err()
                    || details.partial_helpers.len() >= MAX_PARTIAL_HELPERS
                {
                    details.partial_helpers_truncated = true;
                    break;
                }
                let share = analysis.fuel.0 / (remaining_helpers.max(1) as u64);
                remaining_helpers = remaining_helpers.saturating_sub(1);
                let mut helper = start(machine.id, share, INLINE_DEPTH);
                let helper_bound = helper
                    .invoke(machine.id, &[], &[], 0)
                    .and_then(Paths::total);
                analysis.fuel.0 -= share - helper.fuel.0;
                let outcome = match helper_bound {
                    Ok(bound) if !helper.unresolved_input && bound.resolved => {
                        match bound.maximum {
                            Some(maximum) => PartialHelperOutcome::Numeric(maximum),
                            None => PartialHelperOutcome::Symbolic(bound),
                        }
                    }
                    Ok(_) => PartialHelperOutcome::UnresolvedInput,
                    Err(helper_reason) => PartialHelperOutcome::Failed(helper_reason.message()),
                };
                details.partial_helpers.push(PartialHelperSummary {
                    site: helper.current_call_site(),
                    outcome,
                });
            }
            None
        }
    };
    details.steps_used = limit - analysis.fuel.0;
    let input_provenance = collect_input_provenance(work_bound.as_ref(), &analysis.attributions);
    let evidence = Evidence {
        schedule,
        entry: Some(analysis.entry_identity),
        budget,
        completeness,
        work_bound,
        input_provenance,
        attributions: analysis.attributions,
        attribution_truncated: analysis.attribution_truncated,
    };
    Report::from_evidence(evidence, &details)
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::OperationId;

    fn sample_entry() -> EntryIdentity {
        EntryIdentity {
            machine: MachineId::new(1).expect("machine id"),
            callable_path: "main.omg::repeated".into(),
        }
    }

    fn sample_bound(maximum: Option<u64>) -> Bound {
        let origin = InputOrigin::EntryScalar {
            machine: MachineId::new(1).expect("machine id"),
            argument_index: 1,
        };
        Bound::input(origin, maximum)
            .times(&Bound::units(4))
            .expect("multiply")
            .plus(&Bound::units(2))
            .expect("add")
    }

    fn sample_evidence() -> Evidence {
        let entry = sample_entry();
        let bound = sample_bound(Some(10));
        let attribution = Attribution::Traversal {
            site: CallSite {
                entry: entry.clone(),
                steps: vec![CallStep {
                    site: InvocationSite::Operation(OperationId::new(7).expect("operation id")),
                    callee: EntryIdentity {
                        machine: MachineId::new(2).expect("callee machine id"),
                        callable_path: "main.omg::search".into(),
                    },
                }],
            },
            block: BlockId::new(2).expect("block id"),
            extent: Bound::input(
                InputOrigin::EntryScalar {
                    machine: MachineId::new(1).expect("machine id"),
                    argument_index: 1,
                },
                Some(10),
            ),
        };
        let attributions = vec![attribution];
        let input_provenance = collect_input_provenance(Some(&bound), &attributions);
        Evidence {
            schedule: SCHEDULE.identity(),
            entry: Some(entry),
            budget: Some(100),
            completeness: Completeness::Complete,
            work_bound: Some(bound),
            input_provenance,
            attributions,
            attribution_truncated: false,
        }
    }

    fn sample_details(steps_used: u64, step_limit: u64) -> RenderDetails {
        RenderDetails {
            steps_used,
            step_limit,
            ..RenderDetails::default()
        }
    }

    #[test]
    fn review_against_is_independent_of_rendered_text_and_exploration_steps() {
        let evidence = sample_evidence();
        let baseline = Report::from_evidence(evidence.clone(), &sample_details(12, 250_000));
        let mut candidate = Report::from_evidence(evidence, &sample_details(9_999, 500_000));
        assert_ne!(baseline.text(), candidate.text());
        assert_eq!(candidate.review_against(&baseline), None);

        candidate.text = "completely arbitrary presentation text\n".into();
        assert_eq!(candidate.review_against(&baseline), None);
        assert_eq!(baseline.review_against(&candidate), None);
    }

    #[test]
    fn review_against_detects_every_structured_evidence_field_change() {
        let base_evidence = sample_evidence();
        let baseline = Report::from_evidence(base_evidence.clone(), &sample_details(10, 250_000));

        // 1. schedule
        let mut changed_schedule = base_evidence.clone();
        changed_schedule.schedule = WorkScheduleIdentity::new(2).expect("schedule 2");
        let report = Report::from_evidence(changed_schedule, &sample_details(10, 250_000));
        assert_eq!(
            report.review_against(&baseline),
            Some("entry, attribution or expression changed")
        );

        // 2. entry.machine and entry.callable_path
        let mut changed_entry_machine = base_evidence.clone();
        changed_entry_machine.entry.as_mut().expect("entry").machine =
            MachineId::new(9).expect("machine 9");
        let report = Report::from_evidence(changed_entry_machine, &sample_details(10, 250_000));
        assert_eq!(
            report.review_against(&baseline),
            Some("entry, attribution or expression changed")
        );

        let mut changed_entry_path = base_evidence.clone();
        changed_entry_path
            .entry
            .as_mut()
            .expect("entry")
            .callable_path = "main.omg::other".into();
        let report = Report::from_evidence(changed_entry_path, &sample_details(10, 250_000));
        assert_eq!(
            report.review_against(&baseline),
            Some("entry, attribution or expression changed")
        );

        // 3. budget
        let mut changed_budget = base_evidence.clone();
        changed_budget.budget = Some(200);
        let report = Report::from_evidence(changed_budget, &sample_details(10, 250_000));
        assert_eq!(
            report.review_against(&baseline),
            Some("entry, attribution or expression changed")
        );

        // 4. work_bound: ceiling increased, decreased, numeric coverage changed, expression changed
        let mut higher = base_evidence.clone();
        higher.work_bound = Some(sample_bound(Some(20)));
        assert_eq!(
            Report::from_evidence(higher, &sample_details(10, 250_000)).review_against(&baseline),
            Some("work ceiling increased")
        );

        let mut lower = base_evidence.clone();
        lower.work_bound = Some(sample_bound(Some(5)));
        assert_eq!(
            Report::from_evidence(lower, &sample_details(10, 250_000)).review_against(&baseline),
            Some("work ceiling decreased")
        );

        let mut symbolic = base_evidence.clone();
        symbolic.work_bound = Some(sample_bound(None));
        let symbolic_report = Report::from_evidence(symbolic, &sample_details(10, 250_000));
        assert_eq!(
            symbolic_report.review_against(&baseline),
            Some("numeric coverage changed")
        );
        assert_eq!(
            baseline.review_against(&symbolic_report),
            Some("numeric coverage changed")
        );

        let mut different_expression = base_evidence.clone();
        different_expression.work_bound = Some(
            Bound::input(InputOrigin::EntryViewLength { view_index: 1 }, Some(10))
                .times(&Bound::units(4))
                .expect("multiply")
                .plus(&Bound::units(2))
                .expect("add"),
        );
        assert_eq!(
            Report::from_evidence(different_expression, &sample_details(10, 250_000))
                .review_against(&baseline),
            Some("entry, attribution or expression changed")
        );

        // 5. input_provenance
        let mut changed_provenance = base_evidence.clone();
        changed_provenance
            .input_provenance
            .push(InputOrigin::EntryViewLength { view_index: 2 });
        assert_eq!(
            Report::from_evidence(changed_provenance, &sample_details(10, 250_000))
                .review_against(&baseline),
            Some("entry, attribution or expression changed")
        );

        // 6. attributions
        let mut changed_attributions = base_evidence.clone();
        changed_attributions.attributions.clear();
        assert_eq!(
            Report::from_evidence(changed_attributions, &sample_details(10, 250_000))
                .review_against(&baseline),
            Some("entry, attribution or expression changed")
        );

        // 7. completeness
        let mut changed_completeness = base_evidence;
        changed_completeness.completeness =
            Completeness::Incomplete(IncompleteReason::AttributionTruncated);
        assert_eq!(
            Report::from_evidence(changed_completeness, &sample_details(10, 250_000))
                .review_against(&baseline),
            Some("incomplete analysis")
        );
    }

    #[test]
    fn incomplete_evidence_and_unresolved_bounds_never_clear_review() {
        let complete = Report::from_evidence(sample_evidence(), &sample_details(10, 250_000));

        for reason in [
            IncompleteReason::NoEntry,
            IncompleteReason::UnresolvedTraversalInput,
            IncompleteReason::AttributionTruncated,
            IncompleteReason::Failure(FailureKind::Limit),
            IncompleteReason::Failure(FailureKind::Overflow),
            IncompleteReason::Failure(FailureKind::External),
        ] {
            let mut incomplete_evidence = sample_evidence();
            incomplete_evidence.completeness = Completeness::Incomplete(reason);
            let incomplete =
                Report::from_evidence(incomplete_evidence, &sample_details(10, 250_000));
            assert_eq!(
                incomplete.review_against(&complete),
                Some("incomplete analysis")
            );
            assert_eq!(
                complete.review_against(&incomplete),
                Some("incomplete analysis")
            );
            assert_eq!(
                incomplete.review_against(&incomplete),
                Some("incomplete analysis")
            );
        }

        // Defense-in-depth: an unresolved Bound can never pass even if completeness was set to Complete.
        let mut unresolved_bound_evidence = sample_evidence();
        let unresolved_bound = Bound::unresolved(
            InputOrigin::UnresolvedCalleeScalar {
                machine: MachineId::new(2).expect("machine id"),
                argument_index: 1,
            },
            Some(42),
        );
        unresolved_bound_evidence.work_bound = Some(unresolved_bound);
        let unresolved_report =
            Report::from_evidence(unresolved_bound_evidence, &sample_details(10, 250_000));
        assert_eq!(
            unresolved_report.review_against(&complete),
            Some("incomplete analysis")
        );
        assert_eq!(
            unresolved_report.review_against(&unresolved_report),
            Some("incomplete analysis")
        );
        assert!(
            unresolved_report
                .text()
                .contains("Comparison incomplete: unresolved traversal input origin")
        );
    }

    #[test]
    fn entry_accessor_returns_structured_entry_identity() {
        let complete = Report::from_evidence(sample_evidence(), &sample_details(5, 250_000));
        assert_eq!(complete.entry(), Some(&sample_entry()));

        let mut no_entry = sample_evidence();
        no_entry.entry = None;
        no_entry.completeness = Completeness::Incomplete(IncompleteReason::NoEntry);
        let missing = Report::from_evidence(no_entry, &RenderDetails::default());
        assert_eq!(missing.entry(), None);
        assert!(missing.text().contains("Unknown: no executable entry"));
    }
}
