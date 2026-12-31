// Support module for installation-admission: verifies that every installed
// handler's RAM obligation resolves to an admitted helper or a unique concrete
// call inside the installed body closure.

use provider_cohorts::{AdmittedInstalledEntryExecution, AdmittedInstalledInterruptCohort};
use semantic_vocabulary::MachineId;
use target_vocabulary::publication::{EmissionProgramFacts, RamSource};
use target_vocabulary::{AbstractCallTarget, CallSiteOwner};

pub fn validate(
    source: &EmissionProgramFacts,
    selected: &machine_code::call_origins::PhysicalCallOrigins,
    cohort: &AdmittedInstalledInterruptCohort,
    execution: &AdmittedInstalledEntryExecution,
    machines: &[MachineId],
) -> Result<(), Error> {
    if source.psi != cohort.psi() || source.entry != execution.entry().entry().machine() {
        return Err(Error::Mismatch(
            "installed RAM closure changed its admitted entry",
        ));
    }
    let sorted_bodies = if source.functions.len() > 1
        && !source
            .functions
            .windows(2)
            .all(|pair| pair[0].machine < pair[1].machine)
    {
        let mut bodies: Vec<_> = source.functions.iter().collect();
        if !bodies.is_sorted_by_key(|body| body.machine) {
            bodies.sort_unstable_by_key(|body| body.machine);
        }
        if bodies
            .windows(2)
            .any(|pair| pair[0].machine == pair[1].machine)
        {
            return Err(Error::Mismatch("installed RAM source body is duplicated"));
        }
        Some(bodies)
    } else {
        None
    };
    let mut helpers: Vec<_> = cohort
        .helpers()
        .iter()
        .filter(|helper| {
            helper.installation_machine() == execution.scope().machine()
                && helper.installation() == execution.scope().operation()
                && helper.callback_application() == execution.entry().placement.application_index
        })
        .collect();
    if helpers.len() > 1 {
        if !helpers.is_sorted_by_key(|helper| (helper.machine(), helper.operation())) {
            helpers.sort_unstable_by_key(|helper| (helper.machine(), helper.operation()));
        }
        if helpers.windows(2).any(|pair| {
            (pair[0].machine(), pair[0].operation()) == (pair[1].machine(), pair[1].operation())
        }) {
            return Err(Error::Mismatch(
                "installed RAM helper identity is duplicated",
            ));
        }
    }
    let sorted_machines = sorted_machine_closure(machines);
    let mut sorted_calls = Vec::new();
    for function in selected.functions.iter() {
        let body = if let Some(bodies) = &sorted_bodies {
            bodies
                .binary_search_by_key(&function.machine, |body| body.machine)
                .ok()
                .map(|index| bodies[index])
        } else {
            source
                .functions
                .binary_search_by_key(&function.machine, |body| body.machine)
                .ok()
                .map(|index| &source.functions[index])
        }
        .ok_or(Error::Mismatch(
            "installed RAM closure has no exact original body",
        ))?;
        if body.ram_obligations.is_empty() {
            continue;
        }
        let calls_sorted_direct =
            function.calls.len() <= 1 || function.calls.is_sorted_by_key(|call| call.owner);
        if !calls_sorted_direct {
            sorted_calls.clear();
            sorted_calls.extend(function.calls.iter());
            sorted_calls.sort_unstable_by_key(|call| call.owner);
        }
        for obligation in body.ram_obligations.iter() {
            let fail = |reason| Error::InstalledMemorySource {
                machine: body.machine,
                operation: obligation.operation,
                reason,
            };
            let owner = match obligation.source {
                RamSource::PlacedBacking => {
                    return Err(fail(
                        "external placed backing needs its own mapped-residence proof",
                    ));
                }
                RamSource::Boundary(operation) => {
                    let psi_operation = &operation;
                    if let Ok(index) = helpers
                        .binary_search_by_key(&(body.machine, *psi_operation), |helper| {
                            (helper.machine(), helper.operation())
                        })
                    {
                        // Arrival-token helpers are closed by the installation
                        // scope itself; nested `Install` cannot act as a closed Context source.
                        match helpers[index].kind() {
                            language_core::static_interrupts::StaticInterruptOperation::Context
                            | language_core::static_interrupts::StaticInterruptOperation::ArrivalFrame
                            | language_core::static_interrupts::StaticInterruptOperation::BeginCompletion
                            | language_core::static_interrupts::StaticInterruptOperation::FinishCompletion => continue,
                            language_core::static_interrupts::StaticInterruptOperation::Install => {
                                return Err(fail("nested installation is not a closed Context source"));
                            }
                        }
                    }
                    CallSiteOwner::Operation(*psi_operation)
                }
                RamSource::ExternalCompletion(psi_edge) => {
                    CallSiteOwner::ExternalCompletion(psi_edge)
                }
            };
            let unique_call = if calls_sorted_direct {
                let first = function.calls.partition_point(|call| call.owner < owner);
                function.calls.get(first).filter(|call| {
                    call.owner == owner
                        && function
                            .calls
                            .get(first + 1)
                            .is_none_or(|next| next.owner != owner)
                })
            } else {
                let first = sorted_calls.partition_point(|call| call.owner < owner);
                sorted_calls.get(first).copied().filter(|call| {
                    call.owner == owner
                        && sorted_calls
                            .get(first + 1)
                            .is_none_or(|next| next.owner != owner)
                })
            };
            let Some(call) = unique_call else {
                return Err(fail(
                    "boundary has no unique concrete RAM-preserving body call",
                ));
            };
            if !matches!(call.call.target, AbstractCallTarget::Machine(machine)
                if contains_machine(machines, sorted_machines.as_deref(), machine))
            {
                return Err(fail(
                    "boundary may introduce backing outside the installed body closure",
                ));
            }
        }
    }
    Ok(())
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Error {
    Mismatch(&'static str),
    InstalledMemorySource {
        machine: MachineId,
        operation: Option<semantic_vocabulary::OperationId>,
        reason: &'static str,
    },
}
impl std::fmt::Display for Error {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Mismatch(reason) => formatter.write_str(reason),
            Self::InstalledMemorySource {
                machine,
                operation,
                reason,
            } => write!(
                formatter,
                "installed handler {machine:?} operation {operation:?} has no closed RAM source: {reason}"
            ),
        }
    }
}
impl std::error::Error for Error {}

fn sorted_machine_closure(machines: &[MachineId]) -> Option<Vec<MachineId>> {
    if machines.len() > 1 && !machines.is_sorted() {
        let mut sorted = machines.to_vec();
        sorted.sort_unstable();
        Some(sorted)
    } else {
        None
    }
}

fn contains_machine(
    machines: &[MachineId],
    sorted_machines: Option<&[MachineId]>,
    machine: MachineId,
) -> bool {
    sorted_machines
        .unwrap_or(machines)
        .binary_search(&machine)
        .is_ok()
}

#[cfg(test)]
mod tests {
    use super::{contains_machine, sorted_machine_closure};
    use semantic_vocabulary::MachineId;

    fn machine(raw: u64) -> MachineId {
        MachineId::new(raw).unwrap()
    }

    #[test]
    fn machine_closure_lookup_handles_sorted_and_unsorted_slices() {
        let sorted = [machine(1), machine(4), machine(9)];
        let sorted_copy = sorted_machine_closure(&sorted);
        assert!(sorted_copy.is_none());
        assert!(contains_machine(
            &sorted,
            sorted_copy.as_deref(),
            machine(4)
        ));
        assert!(!contains_machine(
            &sorted,
            sorted_copy.as_deref(),
            machine(5)
        ));

        let unsorted = [machine(9), machine(1), machine(4)];
        let unsorted_copy = sorted_machine_closure(&unsorted);
        assert!(unsorted_copy.is_some());
        for present in [machine(1), machine(4), machine(9)] {
            assert!(contains_machine(
                &unsorted,
                unsorted_copy.as_deref(),
                present
            ));
        }
        assert!(!contains_machine(
            &unsorted,
            unsorted_copy.as_deref(),
            machine(2)
        ));
    }
}
