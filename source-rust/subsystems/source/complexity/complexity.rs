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
const INLINE_DEPTH: usize = 80;
const MAX_DEPTH: usize = 512;
const DEEP_STACK_BYTES: usize = 64 * 1024 * 1024;
const NOTE_LIMIT: usize = 8192;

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
    fn message(self) -> String {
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
    stack: Vec<MachineId>,
    summaries: summaries::Summaries,
    chain: String,
    notes: String,
    estimate: Option<String>,
    serial: usize,
    loops: Vec<(usize, Bound)>,
    unresolved_input: bool,
}

struct Frame<'module> {
    machine: &'module TerminalMachine,
    cycle: Vec<BlockId>,
    header: Option<BlockId>,
    // Acyclic suffixes with no traversal cannot depend on scalar bindings.
    suffixes: Vec<Option<Paths>>,
    traversal: Option<Traversal>,
    header_lengths: Vec<(semantic_vocabulary::PlaceId, views::Length)>,
}

impl Analysis<'_> {
    fn name(&self, id: MachineId) -> String {
        let name = display_path(self.module, id);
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
                let label = format!("m{}.arg{}", id.get(), index + 1);
                Number::new(if depth == 0 {
                    Bound::input(label, maximum)
                } else {
                    Bound::unresolved(label, maximum)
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
        self.unresolved_input |= !extent.resolved;
        if self.notes.len() >= NOTE_LIMIT {
            return Ok(());
        }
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
        if let Some(((serial, outer), ancestors)) = self.loops.split_last() {
            // A site in a callee runs once per enclosing traversal path.
            // Keep the immediate pair separate for triangular counts.
            self.fuel.pay(ancestors.len())?;
            let mut prefix = String::new();
            let mut multiplier = Some(1u64);
            for (_, ancestor) in ancestors {
                self.fuel.pay(ancestor.storage_steps()?)?;
                let _ = write!(prefix, "{} × ", ancestor.factor());
                if prefix.len() > NOTE_LIMIT {
                    return Err(Failure::Limit);
                }
                multiplier = multiply_maxima(multiplier, ancestor.maximum)?;
            }
            let count = |value| -> Result<String, Failure> {
                Ok(multiply_maxima(multiplier, value)?
                    .map_or("unknown".into(), |total| total.to_string()))
            };
            if traversal.parent == Some(*serial) && traversal.step == -1 {
                let pairs = outer
                    .maximum
                    .map(|value| {
                        let product = u128::from(value) * u128::from(value.saturating_sub(1));
                        u64::try_from(product / 2).map_err(|_| Failure::Overflow)
                    })
                    .transpose()?;
                let count = count(pairs)?;
                let visits = if ancestors.is_empty() {
                    ""
                } else {
                    "visits to "
                };
                self.note(&format!("triangular visits at {at} ≤ {prefix}choose({outer}, 2) · maximum {count} {visits}unordered distinct index pairs (separate from scheduled work)"));
            } else {
                let visits = count(multiply_maxima(outer.maximum, extent.maximum)?)?;
                let factors = format!("{prefix}{} × {}", outer.factor(), extent.factor());
                if extent.is_constant() {
                    self.note(&format!("fixed inner traversal at {at} ≤ {factors} (inner visit bound {extent} per outer iteration, maximum {visits} visits per site)"));
                } else {
                    self.note(&format!(
                        "repeated traversal at {at} ≤ {factors} (maximum {visits} visits per site)"
                    ));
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
    let mut matches = module.machines.iter().filter(|m| {
        let path = display_path(module, m.id);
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
    let mut output = format!(
        "Advisory Psi logical work · schedule {} · units per invocation under checked entry requirements\n",
        SCHEDULE.identity().marker()
    );
    let Some(TargetMachineCallable::Machine(entry)) = root else {
        output.push_str("Unknown: no executable entry. Select --machine.\n");
        return Report {
            text: output,
            evidence_end: 0,
            conclusion: Conclusion::Incomplete,
        };
    };
    let start = |remaining, depth_limit| Analysis {
        module,
        fuel: Fuel(remaining),
        depth_limit,
        stack: vec![],
        summaries: summaries::Summaries::default(),
        chain: String::new(),
        notes: String::new(),
        estimate: None,
        serial: 0,
        loops: vec![],
        unresolved_input: false,
    };
    let mut analysis = start(limit, INLINE_DEPTH);
    analysis.chain = analysis.name(entry);
    let _ = writeln!(output, "Entry {}", analysis.chain);
    let mut result = analysis.invoke(entry, &[], &[], 0).and_then(Paths::total);
    if matches!(result, Err(Failure::Depth)) {
        // A single retry on a bounded stack. Drop all partial facts and
        // summaries. The first attempt has already spent part of the limit.
        analysis = start(analysis.fuel.0, MAX_DEPTH);
        analysis.chain = analysis.name(entry);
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
    let conclusion = match &result {
        Ok(bound) if !analysis.unresolved_input && analysis.notes.len() < NOTE_LIMIT => bound
            .maximum
            .map_or(Conclusion::Symbolic, Conclusion::Numeric),
        _ => Conclusion::Incomplete,
    };
    match result {
        Ok(bound) => {
            output.push_str(&analysis.notes);
            if analysis.unresolved_input {
                output.push_str("Comparison incomplete: unresolved traversal input origin\n");
            }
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
            let message = reason.message();
            let _ = writeln!(output, "{message} at {}", analysis.chain);
            output.push_str(&analysis.notes);
            // A failed walk can leave an active loop or caller on its stack.
            // Each helper gets fresh facts and a share of the *remaining*
            // entry fuel. No inferred reachability or invocation count.
            let mut partial = String::new();
            let mut left = module.machines.len().saturating_sub(1);
            for machine in &module.machines {
                if machine.id == entry {
                    continue;
                }
                if analysis.fuel.pay(1).is_err() || partial.len() >= NOTE_LIMIT {
                    partial.push_str("  further helpers omitted\n");
                    break;
                }
                let share = analysis.fuel.0 / (left.max(1) as u64);
                left = left.saturating_sub(1);
                let mut helper = start(share, INLINE_DEPTH);
                helper.chain = helper.name(machine.id);
                let bound = helper
                    .invoke(machine.id, &[], &[], 0)
                    .and_then(Paths::total);
                analysis.fuel.0 -= share - helper.fuel.0;
                match bound {
                    Ok(bound) if !helper.unresolved_input => match bound.maximum {
                        Some(maximum) => {
                            let _ = writeln!(partial, "  {} ≤ {maximum} units", helper.chain);
                        }
                        None => {
                            let _ = writeln!(
                                partial,
                                "  {} symbolic ≤ {bound} units (missing input bound)",
                                helper.chain
                            );
                        }
                    },
                    Ok(_) => {
                        let _ = writeln!(partial, "  {} unknown traversal input", helper.chain);
                    }
                    Err(reason) => {
                        let _ = writeln!(partial, "  {} · {}", helper.chain, reason.message());
                    }
                }
            }
            if !partial.is_empty() {
                output.push_str("Partial evidence · published helpers per independent invocation · reachability and call counts unknown\n");
                output.push_str(&partial);
            }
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
