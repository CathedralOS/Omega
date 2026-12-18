// Advisory, opt-in analysis queries over a checked Psi module.
// `analyze` and `analyze_timed` run up to three independent rules in one pass
// with per-invocation scratch: `layout.padding` (wasted record bytes),
// `access.sparse_fields` (cycles touching a small fraction of a record), and
// `allocation.in_loop` (storage requests inside cyclic blocks). Shared work is
// computed once per call: native record layouts are built once for both
// padding and sparse-access, and each machine's control-flow cycles
// (`control_cycle_members`) are extracted once for both loop rules. Findings
// are then sorted by rule, byte savings, and source location, and deduplicated
// when a mutually recursive family publishes the same cycle under several entry
// machines.

// Scope boundary: everything here is strictly advisory. We never reject a
// module or mutate `Psi`, and every rule must still work from semantic
// identities alone when callers pass `&()` for `Origins` (for example, on a
// standalone decoded Psi artifact without source locations or checked-ranking
// metadata).

#![forbid(unsafe_code)]
#[path = "access/access.rs"]
mod access;
#[path = "allocation/allocation.rs"]
mod allocation;
#[path = "layout/layout.rs"]
mod layout;
mod model;
mod timings;
pub use timings::{Stage, Timings};
#[path = "wire/wire.rs"]
pub mod wire;
pub use model::*;
use semantic_vocabulary::{BlockId, MachineId, OperationId, StructuralTypeId};

/// Optional display metadata. Rules must work with semantic identities alone.
pub trait Origins {
    /// Only a unique logical path can stand in for a captured source identity.
    fn unique_source_path(&self, _path: &str) -> bool {
        false
    }

    /// Set only for source products whose ranking obligations the compiler checked.
    fn checked_rankings(&self) -> bool {
        false
    }
    fn machine_name(&self, _id: MachineId) -> Option<String> {
        None
    }
    fn record_name(&self, _id: StructuralTypeId) -> Option<String> {
        None
    }
    fn field_name(&self, _id: StructuralTypeId, _ordinal: usize) -> Option<String> {
        None
    }
    fn record_location(&self, _id: StructuralTypeId) -> Option<Location> {
        None
    }
    fn block_location(&self, _machine: MachineId, _block: BlockId) -> Option<Location> {
        None
    }
    fn operation_location(&self, _machine: MachineId, _operation: OperationId) -> Option<Location> {
        None
    }
    fn source_lines(&self) -> Option<u64> {
        None
    }
}
impl Origins for () {}

use application_identity::type_identity::{callable_display_path, display_type};
use target::TargetProfile;
use terminal_psi::{Psi, StructuralTypeDeclaration, TerminalMachine};

fn machine_name(module: &Psi, machine: &TerminalMachine, origins: &dyn Origins) -> String {
    origins
        .machine_name(machine.id)
        .or_else(|| {
            let text = module
                .identities
                .text(machine.declaration.as_ref()?.callable)?;
            Some(callable_display_path(text).into_owned())
        })
        .filter(|name| !name.is_empty())
        .unwrap_or_else(|| format!("machine #{}", machine.id.get()))
}

fn record_name(module: &Psi, record: &StructuralTypeDeclaration, origins: &dyn Origins) -> String {
    origins
        .record_name(record.id)
        .or_else(|| module.identities.text(record.identity).map(display_type))
        .filter(|name| !name.is_empty())
        .unwrap_or_else(|| format!("record #{}", record.id.get()))
}

fn field_name(
    module: &Psi,
    record: &StructuralTypeDeclaration,
    ordinal: usize,
    origins: &dyn Origins,
) -> String {
    origins
        .field_name(record.id, ordinal)
        .or_else(|| {
            let field = record.shape.record_fields()?.get(ordinal)?;
            module.identities.text(field.identity).map(str::to_owned)
        })
        .filter(|name| !name.is_empty())
        .unwrap_or_else(|| format!("field #{}", ordinal + 1))
}

impl Config {
    pub fn validate(&self) -> Result<(), String> {
        if !(self.padding || self.sparse || self.allocations) {
            return Err("select at least one analysis rule".into());
        }
        if self.min_padding_percent > 100 || self.max_access_percent > 100 {
            return Err("analysis percentages must be between 0 and 100".into());
        }
        Ok(())
    }
}

/// Pass `&()` as origins for a standalone module from the Psi decoder.
pub fn analyze(
    module: &Psi,
    target: TargetProfile,
    origins: &dyn Origins,
    config: Config,
) -> Result<Report, String> {
    run(module, target, origins, config, false).map(|(report, _)| report)
}

/// Time the same traversal as `analyze`, including shared work only once.
pub fn analyze_timed(
    module: &Psi,
    target: TargetProfile,
    origins: &dyn Origins,
    config: Config,
) -> Result<(Report, Timings), String> {
    run(module, target, origins, config, true)
}

fn run(
    module: &Psi,
    target: TargetProfile,
    origins: &dyn Origins,
    config: Config,
    timed: bool,
) -> Result<(Report, Timings), String> {
    config.validate()?;
    let mut times = Timings::default();
    let mut findings = Vec::new();
    let layouts = (config.padding || config.sparse)
        .then(|| {
            times
                .layout
                .measure(timed, |_| layout::Layouts::new(module, target))
        })
        .transpose()?;
    if config.padding
        && let Some(layouts) = &layouts
    {
        times.padding.measure(timed, |peak| {
            layout::findings(module, layouts, origins, &config, &mut findings, peak);
        });
    }
    let allocations = config.allocations.then(|| {
        times.allocations.measure(timed, |peak| {
            let index = allocation::AllocationIndex::new(module);
            *peak = index.scratch_bytes();
            index
        })
    });
    let mut cycles = 0;
    if config.sparse || config.allocations {
        for machine in &module.machines {
            let regions = times
                .cycles
                .measure(timed, |_| {
                    terminal_semantics::control_graph::control_cycle_members(machine)
                })
                .map_err(|error| {
                    format!(
                        "cannot inspect cycles in machine #{}: {error:?}",
                        machine.id.get()
                    )
                })?;
            cycles += regions.len() as u64;
            for region in &regions {
                if config.sparse
                    && let Some(layouts) = &layouts
                {
                    times.sparse.measure(timed, |peak| {
                        let bytes = access::findings(
                            module,
                            machine,
                            region,
                            layouts,
                            origins,
                            &config,
                            &mut findings,
                        );
                        *peak = (*peak).max(bytes);
                    });
                }
                if let Some(index) = &allocations {
                    times.allocations.measure(timed, |_| {
                        index.findings(machine, region, origins, &config, &mut findings);
                    });
                }
            }
        }
    }
    let report = times.report.measure(timed, |_| {
        let before = findings.len();
        findings.sort_unstable_by(|left, right| {
            left.order()
                .cmp(&right.order())
                .then_with(|| left.evidence.cmp(&right.evidence))
                .then_with(|| left.cmp(right))
        });
        findings.dedup_by(|later, first| duplicate(module, origins, first, later));
        Report {
            target: target.target_name().into(),
            config,
            types: module.types.structural_types.len() as u64,
            machines: module.machines.len() as u64,
            cycles,
            source_lines: origins.source_lines(),
            duplicates: (before - findings.len()) as u64,
            findings,
        }
    });
    Ok((report, times))
}

// A mutually recursive family can publish the same cycle under several entry
// machines. We collapse two findings only when the complete observation agrees
// (location, evidence, observation/advice confidence) AND we can prove they
// refer to the same underlying entity:
//   - Padding: same non-absent `declaration_identity` across specializations.
//   - Cycle rules with source info: a unique logical source path plus equal
//     evidence (including the semantic element ID for sparse accesses) is
//     enough even when entry bindings differ.
//   - Standalone Psi without unique source paths: equal local operation IDs
//     alone are not enough, so we require identical block bodies after the
//     entry jump into the family.
fn duplicate(module: &Psi, origins: &dyn Origins, first: &Finding, later: &Finding) -> bool {
    if first == later {
        return true;
    }
    if first.location != later.location
        || first.evidence != later.evidence
        || first.observation != later.observation
        || first.advice != later.advice
    {
        return false;
    }
    if first.rule() == Rule::Padding {
        let owner = |id| {
            module
                .structural_type(StructuralTypeId::new(id)?)
                .map(|record| record.declaration_identity)
        };
        return owner(first.subject_id)
            .is_some_and(|id| !id.is_absent() && Some(id) == owner(later.subject_id));
    }
    if first
        .location
        .as_ref()
        .is_some_and(|site| origins.unique_source_path(&site.path))
    {
        return true;
    }
    let machine = |id| module.machine(MachineId::new(id)?);
    let (Some(left), Some(right)) = (machine(first.subject_id), machine(later.subject_id)) else {
        return false;
    };
    let body = |machine: &TerminalMachine| {
        let entry = machine.blocks.first()?;
        if entry.id != machine.entry || !entry.operations.is_empty() {
            return None;
        }
        let terminal_psi::Terminator::Jump { target, .. } = entry.terminator else {
            return None;
        };
        Some(target)
    };
    let (Some(left_start), Some(right_start)) = (body(left), body(right)) else {
        return false;
    };
    left_start != right_start && left.blocks[1..] == right.blocks[1..]
}
