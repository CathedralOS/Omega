// Support module for installation-admission: re-composes retained handler stack
// measurements against the final physical program and frame plan to seal
// `BoundInstallationAuthority`.
use crate::{PlannedInstallationResources, arrival};
use bound_installations::BoundInstalledEntry;
use frame_admission::frame_layout::ValidatedTargetFrameLayout;
use installation_conditions::{InstalledInterruptStackRequirement, InstalledPhysicalStackRoot};
use machine_code::TargetFrameLayoutPlan;
use post_allocation_machine::{PostAllocationMachinePlanHandle, PostAllocationMachineProgram};
use std::sync::Arc;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundInstallationAuthority {
    resources: Arc<PlannedInstallationResources>,
    post_allocation_machine: PostAllocationMachinePlanHandle, // Verified physical machine plan handle.
    frame_layout: Arc<TargetFrameLayoutPlan>, // Shared frame plan tying this receipt to the register-allocated machine.
}

impl BoundInstallationAuthority {
    /// Whether this authority was issued for `machine` and the frame plan
    /// `frame`. Shared plans compare by pointer first, then field by field.
    pub fn matches_frame(
        &self,
        machine: &PostAllocationMachinePlanHandle,
        frame: &Arc<TargetFrameLayoutPlan>,
    ) -> bool {
        self.post_allocation_machine == *machine
            && (Arc::ptr_eq(&self.frame_layout, frame) || self.frame_layout == *frame)
    }

    /// Compare the uncomposed measurements from the retained private bodies
    /// with the guards already present in this physical program. The physical
    /// frame plan ties the result to the same register-allocated machine.
    pub fn verify(
        physical: &PostAllocationMachineProgram,
        frame: &ValidatedTargetFrameLayout,
        resources: Arc<PlannedInstallationResources>,
        mut actual: Vec<InstalledInterruptStackRequirement>,
        root: Option<InstalledPhysicalStackRoot>,
    ) -> Result<Self, &'static str> {
        let entry = BoundInstalledEntry {
            psi: physical.psi,
            target: physical.machine.target,
            machine: physical.entry,
        };
        let plan = frame.plan();
        if entry != resources.program()
            || root.is_some_and(|root| root.adapter != entry.machine)
            || plan.target != entry.target
            || !plan.post_allocation_machine.names(&physical.machine)
            || physical.psi != physical.machine.selected.psi
            || physical.work_schedule != physical.machine.selected.work_schedule
            || physical.entry != physical.machine.selected.entry
        {
            return Err(
                "installation resources differ from the final physical program, target or entry",
            );
        }
        let expected = resources.installed_stack_requirements();
        if actual.len() != expected.len() {
            return Err("installed stack guard has no retained physical handler");
        }
        for (measured, guard) in actual.iter().zip(expected) {
            if measured.arrival.is_some()
                || measured.own_bytes().is_none()
                || !measured.alignment.is_power_of_two()
            {
                return Err("retained handler measurement is not a finite uncomposed stack demand");
            }
            if (
                measured.installation_machine,
                measured.operation,
                measured.placement_index,
            ) != (
                guard.installation_machine,
                guard.operation,
                guard.placement_index,
            ) {
                return Err("installed stack guard differs from the retained handler measurement");
            }
        }
        let scopes = resources.installed_interrupts().scopes();
        let cohort_entries = resources.installed_interrupts().entries();
        let indexed_entries: Option<
            Vec<(
                (
                    semantic_vocabulary::MachineId,
                    semantic_vocabulary::OperationId,
                ),
                usize,
            )>,
        > = (scopes.len() > 1 && cohort_entries.len() > 8).then(|| {
            let mut rows: Vec<_> = cohort_entries
                .iter()
                .enumerate()
                .map(|(index, entry)| ((entry.machine, entry.operation), index))
                .collect();
            if rows.len() > 1 && !rows.is_sorted() {
                rows.sort_unstable();
            }
            rows
        });
        let mut entries = Vec::new();
        for scope in scopes {
            let first = actual.partition_point(|row| {
                (row.installation_machine, row.operation) < (scope.machine(), scope.operation())
            });
            let end = first
                + actual[first..].partition_point(|row| {
                    (row.installation_machine, row.operation)
                        <= (scope.machine(), scope.operation())
                });
            if first == end {
                continue;
            }
            entries.clear();
            if let Some(indexed) = &indexed_entries {
                let key = (scope.machine(), scope.operation());
                let start = indexed.partition_point(|row| row.0 < key);
                for &(row_key, entry_index) in &indexed[start..] {
                    if row_key != key {
                        break;
                    }
                    entries.push(&cohort_entries[entry_index]);
                }
            } else {
                entries.extend(cohort_entries.iter().filter(|entry| {
                    entry.machine == scope.machine() && entry.operation == scope.operation()
                }));
            }
            arrival::compose(scope, &entries, &mut actual[first..end], root).map_err(|error| {
                match error {
                    arrival::ArrivalCompositionError::Mismatch(reason) => reason,
                    arrival::ArrivalCompositionError::Overflow => {
                        "installed arrival stack overflows"
                    }
                }
            })?;
        }
        if actual != expected {
            return Err(
                "installed stack guard differs from the retained body, bridge, fault premises or arrival demand",
            );
        }
        Ok(Self {
            resources,
            post_allocation_machine: PostAllocationMachinePlanHandle::of(&physical.machine),
            frame_layout: frame.shared_plan(),
        })
    }
}
impl std::ops::Deref for BoundInstallationAuthority {
    type Target = PlannedInstallationResources;
    fn deref(&self) -> &Self::Target {
        &self.resources
    }
}
