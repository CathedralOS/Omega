// Loop-allocation analysis (`allocation.in_loop`) over published Psi control cycles.
// We report actual storage requests executed inside cyclic blocks — never the
// mere presence of stack locals. `AllocationIndex::new` pre-scans every
// machine once for `EstablishActivationClaim` operations and sorts them by
// `(machine, operation)`. When `findings` inspects a cycle, it checks three
// request sources:
//   1. Direct `EstablishActivationClaim` operations inside the cycle, whose
//      lifetime (`Iteration` vs `Activation`) comes from `ModuleActivationFlow`.
//   2. Calls to recognized bundled library allocators (`bump`, `vec`,
//      `container`, `virtual_memory`), whose escape is probed by `lifetime::library`.
//   3. Direct calls to another module machine that owns indexed activation
//      claims; those always get `Lifetime::Call` because a callee's activation
//      cannot outlive a normal return.
// Visit upper bounds (`visits::upper_bound`) and activation-flow analysis are
// lazily computed per cycle and gated on `origins.checked_rankings()`.

// Scope boundary: we deliberately stop at one call hop for callee activation
// claims instead of expanding the transitive call graph. Recognized library
// allocators have no dedicated Psi opcode, so matching them by declaration path
// and operand arity remains `Confidence::Heuristic` — another package could
// define an identically shaped operation.

mod lifetime;
mod visits;

use super::{
    Allocation, AllocationKind, Confidence, Config, Evidence, Finding, Lifetime, Origins,
    machine_name,
};
use application_identity::type_identity::display_type;
use semantic_vocabulary::{BlockId, IntegerValue, MachineId, OperationId, ValueId};
use std::cell::OnceCell;
use terminal_psi::{Operation, OperationKind, Psi, TargetMachineCallable, TerminalMachine};
use terminal_semantics::activation_storage::{
    CycleClaimLifetime, MachineActivationFlow, ModuleActivationFlow,
};
use terminal_semantics::{MachineScalarIndex, scalar_operation_literal};

/// A helper's activation cannot survive a normal return. Keep distinct request sites
/// apart even when their bounds agree, without expanding the call graph recursively.
struct Claim {
    machine: MachineId,
    operation: OperationId,
    bound: u64,               // Upper bound from `EstablishActivationClaim`.
    requested: Option<u64>,   // Known literal `committed` byte count, if constant in the callee.
    parameter: Option<usize>, // Callee formal index when `committed` is forwarded from a parameter.
}

pub(crate) struct AllocationIndex<'module> {
    module: &'module Psi,
    claims: Vec<Claim>, // Sorted by `(machine, operation)` for binary search per call site.
    activation_flow: OnceCell<Option<ModuleActivationFlow<'module>>>, // Built lazily on checked modules.
}

impl<'module> AllocationIndex<'module> {
    pub(super) fn scratch_bytes(&self) -> usize {
        super::timings::bytes(&self.claims)
    }

    pub(crate) fn new(module: &'module Psi) -> Self {
        let mut claims = Vec::new();
        for machine in &module.machines {
            let scalar_index = OnceCell::new();
            for operation in machine.operations() {
                if let OperationKind::EstablishActivationClaim {
                    bound, committed, ..
                } = operation.kind
                {
                    claims.push(Claim {
                        machine: machine.id,
                        operation: operation.id,
                        bound,
                        requested: unsigned_literal(machine, &scalar_index, committed),
                        parameter: machine
                            .parameters
                            .iter()
                            .position(|formal| formal.id == committed),
                    });
                }
            }
        }
        claims.sort_unstable_by_key(|claim| (claim.machine, claim.operation));
        Self {
            module,
            claims,
            activation_flow: OnceCell::new(),
        }
    }

    fn machine_activation_flow(&self, machine: &TerminalMachine) -> Option<MachineActivationFlow> {
        let prepared = self
            .activation_flow
            .get_or_init(|| ModuleActivationFlow::new(self.module).ok())
            .as_ref()?;
        prepared.analyze_machine(machine).ok()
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
        let scalar_index = OnceCell::new();
        let max_visits = std::cell::LazyCell::new(|| {
            if checked {
                visits::upper_bound(machine, &scalar_index, cycle)
            } else {
                None
            }
        });
        let activation_flow = std::cell::LazyCell::new(|| {
            if checked {
                self.machine_activation_flow(machine)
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
                    bound, committed, ..
                } = operation.kind
                {
                    let claim_lifetime = if checked {
                        match activation_flow.as_ref().map(|flow| {
                            flow.cycle_claim_lifetime(machine, operation.id, block.id, cycle)
                        }) {
                            Some(CycleClaimLifetime::Iteration) => Lifetime::Iteration,
                            Some(CycleClaimLifetime::Activation) | None => Lifetime::Activation,
                        }
                    } else {
                        Lifetime::Unknown
                    };
                    emit(
                        AllocationKind::Activation,
                        unsigned_literal(machine, &scalar_index, committed),
                        Some(bound),
                        None,
                        claim_lifetime,
                    );
                    continue;
                }
                if let Some((kind, path, requested)) =
                    library_request(self.module, machine, &scalar_index, operation)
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
                        unsigned_literal(machine, &scalar_index, *argument)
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

// A positive `minimum` requires proof of that many requested bytes, not just
// an upper `bound`. When `bytes > limit`, the activation claim is guaranteed to
// take the rejection path so we do not report it as a live allocation.
fn eligible(requested: Option<u64>, bound: Option<u64>, minimum: u64) -> bool {
    match requested {
        Some(bytes) => bytes > 0 && bytes >= minimum && bound.is_none_or(|limit| bytes <= limit),
        None => minimum == 0 && bound != Some(0),
    }
}

pub(super) fn unsigned_literal<'machine>(
    machine: &'machine TerminalMachine,
    scalar_index: &OnceCell<MachineScalarIndex<'machine>>,
    value: ValueId,
) -> Option<u64> {
    let index = scalar_index.get_or_init(|| MachineScalarIndex::new(machine));
    index
        .definitions(value)
        .find_map(|operation| scalar_operation_literal(operation, value))
        .and_then(|(_, literal)| match literal {
            IntegerValue::Unsigned(bytes) => bytes.try_into().ok(),
            IntegerValue::Signed(_) => None,
        })
}

/// These calls have no dedicated Psi opcode. Require the checked file, declaration,
/// scalar and structural operand counts and a structural result. Another package
/// could still provide an identically shaped operation, so this remains heuristic.
fn library_request<'machine>(
    module: &Psi,
    machine: &'machine TerminalMachine,
    scalar_index: &OnceCell<MachineScalarIndex<'machine>>,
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
    let requested =
        unsigned_literal(machine, scalar_index, first).and_then(|count| count.checked_mul(width));
    Some((kind, path, requested))
}

// @Volatile: bundled library declaration paths, scalar/structural operand
// counts, and per-slot byte widths must stay in sync with `source/library/`.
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
        assert_eq!(
            library_kind("bump/bump.omg::allocate", 2, 1),
            Some((AllocationKind::Bump, 1))
        );
        assert_eq!(library_kind("bump/bump.omg::try_allocate", 2, 1), None);
        assert_eq!(library_kind("bump/bump.omg::allocate", 1, 1), None);
        assert_eq!(library_kind("user.omg::allocate", 2, 1), None);
        assert_eq!(library_kind("vec/vec.omg::grow", 0, 2), None);
        assert_eq!(library_kind("vec/vec.omg::push", 0, 2), None);
    }
}
