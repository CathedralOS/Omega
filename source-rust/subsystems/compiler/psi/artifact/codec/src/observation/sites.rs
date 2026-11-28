//! Reconstruct observable sites from the closed program. The row keeps the declaration by
//! reference so its argument schema and route guards come from the same boundary as its identity.

mod classification;
mod encoding;

use semantic_vocabulary::{BlockId, MachineId, ScalarType};
use std::cell::OnceCell;
use terminal_psi::{
    BoundaryMachineDeclaration, CrashCause, CrashRouteBucket, TerminalModule, Terminator,
};
use terminal_semantics::{SortedValueTypes, ValueTypes};

#[derive(Default)]
struct Sites<'a> {
    crashes: Vec<Site<CrashCause>>,
    boundary_crashes: Vec<Site<(&'a BoundaryMachineDeclaration, &'a CrashRouteBucket)>>,
    traps: Vec<Site<Trap>>,
    events: Vec<Site<Event<'a>>>,
    exits: Vec<Site<&'a BoundaryMachineDeclaration>>,
}

struct Site<T> {
    machine: MachineId,
    block: BlockId,
    position: u64,
    value: T,
}

struct Location {
    machine: MachineId,
    block: BlockId,
    position: u64,
}

impl Location {
    fn observing<T>(&self, value: T) -> Site<T> {
        Site {
            machine: self.machine,
            block: self.block,
            position: self.position,
            value,
        }
    }
}

enum Trap {
    Integer {
        primitive: terminal_psi::TrappingIntegerPrimitive,
        result: semantic_vocabulary::IntegerType,
        operand: semantic_vocabulary::IntegerType,
    },
    NonFinite(semantic_vocabulary::IeeeFloatFormat),
}

enum Event<'a> {
    Boundary(&'a BoundaryMachineDeclaration),
    PortWrite(&'a terminal_psi::ServiceDeclaration),
}

pub(super) fn encode_sites(
    module: &TerminalModule,
    emit: &mut impl FnMut(&[u8]) -> Result<(), String>,
) -> Result<(), String> {
    use classification::Observation;
    if !module.access.access_view_plans.is_empty()
        || !module.access.access_lifecycle_plans.is_empty()
    {
        return Err("observation of governed access plans is unsupported".into());
    }
    let mut sites = Sites::default();
    for machine in &module.machines {
        let types = OnceCell::new();
        let value_types = || {
            types
                .get_or_init(|| {
                    SortedValueTypes::new(
                        machine
                            .scalar_values()
                            .map(|v| (v.id, v.scalar_type))
                            .collect(),
                    )
                })
                .as_ref()
                .ok_or("duplicate scalar declaration in observed machine")
        };
        for block in &machine.blocks {
            for op in &block.operations {
                let site = Location {
                    machine: machine.id,
                    block: block.id,
                    position: op.id.get(),
                };
                match classification::operation(&op.kind) {
                    Observation::Internal => {}
                    Observation::Unsupported(kind) => {
                        return Err(format!(
                            "unsupported {kind} observation at machine {}, block {}, operation {}",
                            site.machine.get(),
                            site.block.get(),
                            site.position
                        ));
                    }
                    Observation::Boundary(id) => {
                        let boundary = module
                            .boundary_machine(id)
                            .ok_or("missing observed boundary")?;
                        if boundary.completion
                            != semantic_vocabulary::BoundaryCompletion::NormalReturn
                        {
                            return Err(
                                "ordinary event calls an externally terminating boundary".into()
                            );
                        }
                        sites.events.push(site.observing(Event::Boundary(boundary)));
                        for route in &boundary.crash_routes {
                            sites
                                .boundary_crashes
                                .push(site.observing((boundary, route)));
                        }
                    }
                    Observation::PortWrite(id) => {
                        let service = module.service(id).ok_or("missing observed port service")?;
                        sites.events.push(site.observing(Event::PortWrite(service)));
                    }
                    Observation::Integer(primitive) => {
                        let values = value_types()?;
                        let semantics = terminal_semantics::trapping_integer_semantics(op, values)
                            .map_err(|error| {
                                format!(
                                    "invalid trapping integer at operation {}: {error:?}",
                                    op.id.get()
                                )
                            })?
                            .ok_or("missing trapping integer semantics")?;
                        let (result_type, operand_type) = semantics.failure_carriers();
                        sites.traps.push(site.observing(Trap::Integer {
                            primitive: primitive.primitive(),
                            result: result_type,
                            operand: operand_type,
                        }));
                    }
                    Observation::NonFinite(raw) => {
                        let values = value_types()?;
                        let Some(ScalarType::IeeeFloat(format)) = values.value_type(raw) else {
                            return Err("trapping float has no IEEE operand format".into());
                        };
                        if op.result.scalar().map(|v| v.scalar_type)
                            != Some(ScalarType::IeeeFloat(format))
                        {
                            return Err("trapping float result and operand formats disagree".into());
                        }
                        sites.traps.push(site.observing(Trap::NonFinite(format)));
                    }
                }
            }
            let edge_site = |position| Location {
                machine: machine.id,
                block: block.id,
                position,
            };
            match &block.terminator {
                Terminator::Crash { edge, cause, .. } => {
                    sites.crashes.push(edge_site(edge.get()).observing(*cause))
                }
                Terminator::ExternalCompletion {
                    edge,
                    boundary,
                    kind,
                    arguments,
                    structural_arguments,
                    ..
                } => {
                    let boundary = module
                        .boundary_machine(*boundary)
                        .ok_or("missing external completion boundary")?;
                    let status = match kind {
                        semantic_vocabulary::ExternalCompletionKind::ProcessExit => {
                            ScalarType::Integer(
                                semantic_vocabulary::IntegerType::new(
                                    semantic_vocabulary::IntegerSign::Signed,
                                    32,
                                )
                                .unwrap(),
                            )
                        }
                    };
                    let values = value_types()?;
                    if boundary.completion
                        != semantic_vocabulary::BoundaryCompletion::External(*kind)
                        || !matches!(arguments.as_slice(), [arg] if values.value_type(*arg) == Some(status))
                        || boundary.scalar_parameters != [status]
                        || !structural_arguments.is_empty()
                        || !boundary.structural_parameters.is_empty()
                    {
                        return Err("invalid external completion signature".into());
                    }
                    let requirement = module
                        .boundary_machine(boundary.external_completion_requirement())
                        .ok_or("missing public external completion requirement")?;
                    if requirement.completion != boundary.completion
                        || requirement.scalar_parameters != [status]
                        || !requirement.structural_parameters.is_empty()
                    {
                        return Err(
                            "external completion differs from its public requirement".into()
                        );
                    }
                    sites
                        .exits
                        .push(edge_site(edge.get()).observing(requirement));
                }
                Terminator::Return { .. }
                | Terminator::ReturnUnit { .. }
                | Terminator::ReturnStructural { .. }
                | Terminator::Jump { .. }
                | Terminator::Conditional { .. }
                | Terminator::StructuralCase { .. }
                | Terminator::InvokeNoNormal { .. }
                | Terminator::EliminateEmpty { .. } => {}
            }
        }
    }
    sites.encode(module, emit)
}

#[cfg(test)]
mod tests;
