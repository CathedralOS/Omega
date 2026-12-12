//! Advisory, opt-in queries over a checked Psi module. All scratch is per invocation.
#![forbid(unsafe_code)]
mod access;
mod allocation;
mod layout;
mod model;
pub mod wire;
pub use model::*;
use semantic_vocabulary::{BlockId, MachineId, OperationId, StructuralTypeId};

/// Optional display metadata. Rules must work with semantic identities alone.
pub trait Origins {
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
    config.validate()?;
    let mut findings = Vec::new();
    let layouts = (config.padding || config.sparse)
        .then(|| layout::Layouts::new(module, target))
        .transpose()?;
    if config.padding
        && let Some(layouts) = &layouts
    {
        layout::findings(module, layouts, origins, &config, &mut findings);
    }
    let allocations = config
        .allocations
        .then(|| allocation::AllocationIndex::new(module));
    let mut cycles = 0;
    if config.sparse || config.allocations {
        for machine in &module.machines {
            let regions = terminal_semantics::control_graph::control_cycle_members(machine)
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
                    access::findings(
                        module,
                        machine,
                        region,
                        layouts,
                        origins,
                        &config,
                        &mut findings,
                    );
                }
                if let Some(index) = &allocations {
                    index.findings(machine, region, origins, &config, &mut findings);
                }
            }
        }
    }
    let before = findings.len();
    findings.sort_unstable_by(|left, right| {
        left.order()
            .cmp(&right.order())
            .then_with(|| left.cmp(right))
    });
    findings.dedup();
    Ok(Report {
        target: target.target_name().into(),
        config,
        types: module.types.structural_types.len() as u64,
        machines: module.machines.len() as u64,
        cycles,
        source_lines: origins.source_lines(),
        duplicates: (before - findings.len()) as u64,
        findings,
    })
}
