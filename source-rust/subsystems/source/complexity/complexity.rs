//! Advisory work only. No compiler requests, source access or execution.
mod estimate;
mod inputs;
mod paths;
mod summaries;
mod views;
mod work;

use inputs::{Facts, Number, Traversal};
use semantic_vocabulary::{BlockId, MachineId, TargetMachineCallable};
use std::fmt::Write;
use terminal_psi::{TerminalMachine, TerminalModule};
use terminal_work::WorkSchedule;
use work::{Bound, Paths};

const SCHEDULE: WorkSchedule = WorkSchedule::CURRENT;
const DEFAULT_LIMIT: u64 = 250_000;
const MAX_DEPTH: usize = 80;
const NOTE_LIMIT: usize = 8192;

#[derive(Debug)]
enum Failure {
    Limit,
    Overflow,
    Unsupported(&'static str),
    External(String),
    MissingSummary(String),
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
    stack: Vec<MachineId>,
    summaries: summaries::Summaries,
    chain: String,
    notes: String,
    estimate: Option<String>,
    serial: usize,
    loops: Vec<(usize, Bound)>,
}

struct Frame<'module> {
    machine: &'module TerminalMachine,
    cycle: Vec<BlockId>,
    header: Option<BlockId>,
    // Acyclic suffixes with no traversal cannot depend on scalar bindings.
    suffixes: Vec<Option<Paths>>,
    traversal: Option<Traversal>,
    header_lengths: Vec<(semantic_vocabulary::PlaceId, u64)>,
}

impl Analysis<'_> {
    fn name(&self, id: MachineId) -> String {
        let name = self
            .module
            .machine(id)
            .and_then(|machine| machine.declaration.as_ref())
            .and_then(|declaration| self.module.identities.text(declaration.callable))
            .filter(|text| text.len() < 4096)
            .map(application_identity::type_identity::callable_display_path)
            .unwrap_or_default();
        format!("{name}[m{}]", id.get())
    }

    fn note(&mut self, message: &str) {
        if self.notes.len() < NOTE_LIMIT {
            let _ = writeln!(self.notes, "  {message}");
            if self.notes.len() >= NOTE_LIMIT {
                self.notes.push_str("  further attribution omitted\n");
            }
        }
    }

    fn invoke(
        &mut self,
        id: MachineId,
        arguments: &[Option<Number>],
        lengths: &[Option<u64>],
        depth: usize,
    ) -> Result<Paths, Failure> {
        if depth > MAX_DEPTH {
            return Err(Failure::Limit);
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
            // A path through a traversal still depends on the incoming facts.
            // Keep it out of the context-free block suffix cache.
            if traversed {
                self.serial += 1;
            }
            return Ok(paths);
        }
        let initial_serial = self.serial;
        let initial_notes = self.notes.len();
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
        facts
            .lengths
            .bind(&machine.structural_parameters, lengths, &mut self.fuel)?;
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
                    actual.bound =
                        Bound::input(format!("min({},{limit})", actual.bound), Some(limit));
                }
                actual
            } else {
                Number::new(Bound::input(
                    format!("m{}.arg{}", id.get(), index + 1),
                    maximum,
                ))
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
        // Revisit attributed bodies until the report has no space for
        // further sites. Once truncated, a report stays truncated.
        if depth != 0 && initial_notes == self.notes.len() {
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
        let at = format!("{} block {}", self.chain, block.get());
        let maximum = |bound: &Bound| {
            bound
                .maximum
                .map_or("unknown".into(), |value| value.to_string())
        };
        self.note(&format!(
            "traversal {at} ≤ {extent} (maximum {})",
            maximum(extent)
        ));
        if let Some((serial, outer)) = self.loops.last() {
            if traversal.parent == Some(*serial) && traversal.step == -1 {
                let pairs = outer
                    .maximum
                    .map(|value| {
                        let product = u128::from(value) * u128::from(value.saturating_sub(1));
                        u64::try_from(product / 2).map_err(|_| Failure::Overflow)
                    })
                    .transpose()?;
                let count = pairs.map_or("unknown".into(), |value| value.to_string());
                self.note(&format!("triangular visits at {at} ≤ choose({outer}, 2) · maximum {count} unordered distinct index pairs (separate from scheduled work)"));
            } else if extent.is_constant() {
                let product = outer.times(extent)?;
                self.note(&format!("fixed inner traversal at {at} ≤ {outer} × {extent} (inner visit bound {extent} per outer iteration, maximum {} visits per site)", maximum(&product)));
            } else {
                let product = outer.times(extent)?;
                self.note(&format!(
                    "repeated traversal at {at} ≤ {outer} × {extent} (maximum {} visits per site)",
                    maximum(&product)
                ));
            }
        }
        Ok(())
    }
}

/// Analyze a published entry. The analysis limit pays for exploration, not Psi execution.
pub fn report(module: &TerminalModule, budget: Option<u64>, analysis_limit: Option<u64>) -> String {
    analyze(module, budget, analysis_limit).text
}

/// A rendered report with a comparison boundary before the exploration counter.
/// Only complete evidence can compare unchanged. The schedule, selected entry,
/// call sites, expression, maximum and optional budget all participate.
pub struct Report {
    text: String,
    evidence_end: usize,
    conclusion: Conclusion,
}

#[derive(Clone, Copy)]
enum Conclusion {
    Numeric(u64),
    Symbolic,
    Incomplete,
}

impl Report {
    pub fn text(&self) -> &str {
        &self.text
    }

    /// Return a review reason. This compares evidence, not elapsed time.
    pub fn review_against(&self, baseline: &Self) -> Option<&'static str> {
        use Conclusion::*;
        match (baseline.conclusion, self.conclusion) {
            (Incomplete, _) | (_, Incomplete) => Some("incomplete analysis"),
            (Numeric(before), Numeric(after)) if after > before => Some("work ceiling increased"),
            (Numeric(before), Numeric(after)) if after < before => Some("work ceiling decreased"),
            (Symbolic, Numeric(_)) | (Numeric(_), Symbolic) => Some("numeric coverage changed"),
            _ if baseline.text[..baseline.evidence_end] != self.text[..self.evidence_end] => {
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
    let limit = analysis_limit.unwrap_or(DEFAULT_LIMIT).min(2_000_000);
    let mut analysis = Analysis {
        module,
        fuel: Fuel(limit),
        stack: vec![],
        summaries: summaries::Summaries::default(),
        chain: String::new(),
        notes: String::new(),
        estimate: None,
        serial: 0,
        loops: vec![],
    };
    let mut output = format!(
        "Advisory Psi logical work · schedule {} · units per invocation under checked entry requirements\n",
        SCHEDULE.identity().marker()
    );
    let Some(TargetMachineCallable::Machine(entry)) = module.entry else {
        output.push_str("Unknown: no executable entry. Select --machine.\n");
        return Report {
            text: output,
            evidence_end: 0,
            conclusion: Conclusion::Incomplete,
        };
    };
    analysis.chain = analysis.name(entry);
    let _ = writeln!(output, "Entry {}", analysis.chain);
    let result = analysis.invoke(entry, &[], &[], 0).and_then(Paths::total);
    let conclusion = match &result {
        Ok(bound) if analysis.notes.len() < NOTE_LIMIT => bound
            .maximum
            .map_or(Conclusion::Symbolic, Conclusion::Numeric),
        _ => Conclusion::Incomplete,
    };
    match result {
        Ok(bound) => {
            output.push_str(&analysis.notes);
            if let Some(maximum) = bound.maximum {
                let _ = writeln!(
                    output,
                    "Work ceiling ≤ {bound} units (at maxima: {maximum})"
                );
                if let Some(budget) = budget {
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
        Err(reason) => {
            if let Some(estimate) = analysis.estimate {
                let _ = writeln!(output, "{estimate}");
            }
            let message = match reason {
                Failure::Limit => "Unknown: analysis limit exhausted".into(),
                Failure::Overflow => "Unknown: logical work overflow".into(),
                Failure::Unsupported(reason) => format!("Unknown: {reason}"),
                Failure::MissingSummary(site) => {
                    format!("Unknown: missing foreign summary for {site}")
                }
                Failure::External(site) => format!(
                    "No finite response guarantee: possible wait at {site}. Logical work unknown without a completion summary"
                ),
            };
            let _ = writeln!(output, "{message} at {}", analysis.chain);
        }
    }
    let evidence_end = output.len();
    let _ = writeln!(
        output,
        "Analysis steps {} of {limit}",
        limit - analysis.fuel.0
    );
    Report {
        text: output,
        evidence_end,
        conclusion,
    }
}
