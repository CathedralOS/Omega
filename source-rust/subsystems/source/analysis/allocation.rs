//! Report storage requests in cyclic blocks, never the mere presence of locals.
mod lifetime;
mod visits;

use super::{
    Allocation, AllocationKind, Confidence, Config, Evidence, Finding, Lifetime, Origins,
    machine_name,
};
use application_identity::type_identity::display_type;
use semantic_vocabulary::{BlockId, IntegerValue, MachineId, OperationId, ValueId};
use terminal_psi::{Operation, OperationKind, Psi, TargetMachineCallable, TerminalMachine};

/// A helper's activation cannot survive a normal return. Keep distinct request sites
/// apart even when their bounds agree, without expanding the call graph recursively.
struct Claim {
    machine: MachineId,
    operation: OperationId,
    bound: u64,
    requested: Option<u64>,
    parameter: Option<usize>,
}

pub(crate) struct AllocationIndex<'module> {
    module: &'module Psi,
    claims: Vec<Claim>,
}

impl<'module> AllocationIndex<'module> {
    pub(super) fn scratch_bytes(&self) -> usize {
        super::timings::bytes(&self.claims)
    }

    pub(crate) fn new(module: &'module Psi) -> Self {
        let mut claims = Vec::new();
        for machine in &module.machines {
            for operation in machine.operations() {
                if let OperationKind::EstablishActivationClaim {
                    bound, committed, ..
                } = operation.kind
                {
                    claims.push(Claim {
                        machine: machine.id,
                        operation: operation.id,
                        bound,
                        requested: literal(machine, committed),
                        parameter: machine
                            .parameters
                            .iter()
                            .position(|formal| formal.id == committed),
                    });
                }
            }
        }
        claims.sort_unstable_by_key(|claim| (claim.machine, claim.operation));
        Self { module, claims }
    }

    pub(crate) fn findings(
        &self,
        machine: &TerminalMachine,
        cycle: &[BlockId],
        origins: &dyn Origins,
        config: &Config,
        output: &mut Vec<Finding>,
    ) {
        let checked = origins.checked_rankings();
        let max_visits = std::cell::LazyCell::new(|| {
            if checked {
                visits::upper_bound(machine, cycle)
            } else {
                None
            }
        });
        for block in cycle.iter().filter_map(|block| machine.block(block)) {
            for operation in &block.operations {
                let mut emit = |kind, requested, bound, via, lifetime| {
                    if !eligible(requested, bound, config.min_allocation) {
                        return;
                    }
                    output.push(Finding {
                        subject_id: machine.id.get(),
                        subject: machine_name(self.module, machine, origins),
                        location: origins
                            .operation_location(machine.id, operation.id)
                            .or_else(|| origins.block_location(machine.id, block.id)),
                        observation: if kind == AllocationKind::Activation {
                            Confidence::Established
                        } else {
                            Confidence::Heuristic
                        },
                        advice: Confidence::Heuristic,
                        evidence: Evidence::Allocation(Allocation {
                            max_visits: *max_visits,
                            block: block.id.get(),
                            operation: operation.id.get(),
                            cycle: cycle[0].get(),
                            kind,
                            requested,
                            bound,
                            via,
                            lifetime: if checked { lifetime } else { Lifetime::Unknown },
                        }),
                    });
                };
                if let OperationKind::EstablishActivationClaim {
                    bound,
                    committed,
                    established_case,
                    ..
                } = operation.kind
                {
                    emit(
                        AllocationKind::Activation,
                        literal(machine, committed),
                        Some(bound),
                        None,
                        lifetime::activation(machine, cycle, block, operation, established_case),
                    );
                    continue;
                }
                if let Some((kind, path, requested)) =
                    library_request(self.module, machine, operation)
                {
                    emit(
                        kind,
                        requested,
                        None,
                        Some(path),
                        lifetime::library(machine, cycle, block, operation),
                    );
                    continue;
                }
                let Some(call) = operation.module_invocation() else {
                    continue;
                };
                let start = self
                    .claims
                    .partition_point(|claim| claim.machine < call.callee);
                for claim in self.claims[start..]
                    .iter()
                    .take_while(|claim| claim.machine == call.callee)
                {
                    let Some(callee) = self.module.machine(call.callee) else {
                        continue;
                    };
                    let requested = claim.requested.or_else(|| {
                        let argument = call.arguments.get(claim.parameter?)?;
                        literal(machine, *argument)
                    });
                    let via = format!(
                        "{} (operation {})",
                        machine_name(self.module, callee, origins),
                        claim.operation.get()
                    );
                    emit(
                        AllocationKind::Activation,
                        requested,
                        Some(claim.bound),
                        Some(via),
                        Lifetime::Call,
                    );
                }
            }
        }
    }
}

// A positive minimum requires evidence of that many requested bytes, not just
// an upper bound. Oversized activation requests necessarily take rejection.
fn eligible(requested: Option<u64>, bound: Option<u64>, minimum: u64) -> bool {
    match requested {
        Some(bytes) => bytes > 0 && bytes >= minimum && bound.is_none_or(|limit| bytes <= limit),
        None => minimum == 0 && bound != Some(0),
    }
}

fn literal(machine: &TerminalMachine, value: ValueId) -> Option<u64> {
    let producer = machine.operations().find(|operation| {
        operation
            .result
            .scalar_ref()
            .is_some_and(|result| result.id == value)
    })?;
    match producer.kind {
        OperationKind::IntegerConstant {
            value: IntegerValue::Unsigned(bytes),
        } => bytes.try_into().ok(),
        _ => None,
    }
}

/// These calls have no dedicated Psi opcode. Require the checked file, declaration,
/// scalar and structural operand counts and a structural result. Another package
/// could still provide an identically shaped operation, so this remains heuristic.
fn library_request(
    module: &Psi,
    machine: &TerminalMachine,
    operation: &Operation,
) -> Option<(AllocationKind, String, Option<u64>)> {
    operation.result.structural()?;
    let call = operation.declared_invocation()?;
    let first = *call.arguments.first()?;
    let declaration = match call.callee {
        TargetMachineCallable::Machine(callee) => module
            .invocation_machine_contract(callee, call.required_contract)?
            .declaration
            .as_ref()?,
        TargetMachineCallable::Boundary(boundary) => {
            &module
                .boundary_machine(boundary)?
                .declaration
                .as_ref()?
                .source
        }
    };
    let identity = declaration
        .specialization
        .as_ref()
        .map_or(&declaration.machine, |specialization| {
            &specialization.template
        });
    let path = display_type(module.identities.text(identity.identity())?);
    let (kind, width) = library_kind(&path, call.arguments.len(), call.structural_arguments.len())?;
    let requested = literal(machine, first).and_then(|count| count.checked_mul(width));
    Some((kind, path, requested))
}

fn library_kind(path: &str, scalars: usize, structures: usize) -> Option<(AllocationKind, u64)> {
    match (path, scalars, structures) {
        ("bump/bump.omg::allocate", 2, 1) | ("bump/bump.omg::try_allocate", 1, 1) => {
            Some((AllocationKind::Bump, 1))
        }
        ("vec/vec.omg::try_grow_with_bump", 1, 2) => Some((AllocationKind::CollectionGrowth, 1)),
        // The bundled BumpContainer requests four bytes per slot.
        ("container.omg::try_grow_with_bump", 1, 2) | ("container.omg::grow_with_bump", 2, 2) => {
            Some((AllocationKind::CollectionGrowth, 4))
        }
        (
            "virtual_memory.omg::VirtualMemoryHost::allocate"
            | "virtual_memory.omg::VirtualMemoryHost::try_allocate",
            1,
            0,
        ) => Some((AllocationKind::VirtualMemory, 1)),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn thresholds_use_the_request_and_exclude_rejected_attempts() {
        assert!(eligible(Some(64), Some(64), 64));
        assert!(!eligible(Some(63), Some(128), 64));
        assert!(!eligible(Some(65), Some(64), 0));
        assert!(!eligible(Some(0), None, 0));
        assert!(!eligible(None, Some(0), 0));
        assert!(eligible(None, Some(64), 0));
        assert!(!eligible(None, Some(64), 1));
    }

    #[test]
    fn growth_requires_backing_acquisition_and_the_matching_call_shape() {
        assert_eq!(
            library_kind("container.omg::try_grow_with_bump", 1, 2),
            Some((AllocationKind::CollectionGrowth, 4))
        );
        assert_eq!(
            library_kind("vec/vec.omg::try_grow_with_bump", 1, 2),
            Some((AllocationKind::CollectionGrowth, 1))
        );
        assert_eq!(
            library_kind("bump/bump.omg::try_allocate", 1, 1),
            Some((AllocationKind::Bump, 1))
        );
        assert_eq!(
            library_kind("virtual_memory.omg::VirtualMemoryHost::allocate", 1, 0),
            Some((AllocationKind::VirtualMemory, 1))
        );
        assert_eq!(library_kind("bump/bump.omg::allocate", 1, 1), None);
        assert_eq!(library_kind("user.omg::allocate", 2, 1), None);
        assert_eq!(library_kind("vec/vec.omg::grow", 0, 2), None);
        assert_eq!(library_kind("vec/vec.omg::push", 0, 2), None);
    }
}
