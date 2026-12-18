// Scalar application demand across the emitted machines and boundaries of a native scope.
//
// `ScalarDemand` collects the deduplicated set of `ScalarApplicationId`s that
// must be resolved before target lowering:
// 1. Storage-extent scalar applications required by structural types used in
//    in-scope machines and boundaries (computed in `storage.rs`).
// 2. Direct `OperationKind::ReadScalarApplication` reads inside in-scope
//    machines.
// 3. `ScalarApplication::Evaluate` entries whose target machine is in scope
//    and which appear as a subject in `scalar_applications.conditions`.
use native_execution_reach::ExecutionReach;
use semantic_vocabulary::{BoundaryMachineId, MachineId};
use terminal_psi::{OperationKind, TerminalModule};

pub(super) struct ScalarDemand<'scope> {
    pub(super) emitted: Option<&'scope ExecutionReach>, // `None` includes every machine and boundary in the module.
    pub(super) execution_owners: &'scope [runtime_abi::ExecutionOwnerHome],
    pub(super) owned_sequence_bounds: &'scope [(semantic_vocabulary::StructuralTypeId, u64)],
}

impl ScalarDemand<'_> {
    fn contains_machine(&self, machine: MachineId) -> bool {
        self.emitted
            .is_none_or(|scope| scope.contains_machine(machine))
    }

    fn contains_boundary(&self, boundary: BoundaryMachineId) -> bool {
        self.emitted
            .is_none_or(|scope| scope.contains_boundary(boundary))
    }

    pub(super) fn scalar_application_demand(
        &self,
        module: &TerminalModule,
        layouts: &psi_target_layouts::AdmittedTargetLayouts,
    ) -> Result<Vec<semantic_vocabulary::ScalarApplicationId>, String> {
        let mut demanded = self.storage_extent_demand(module, layouts)?;
        for machine in module
            .machines
            .iter()
            .filter(|machine| self.contains_machine(machine.id))
        {
            for operation in machine.operations() {
                if let OperationKind::ReadScalarApplication { application } = operation.kind {
                    demanded.push(application);
                }
            }
        }
        let catalog = &module.scalars.scalar_applications;
        for (position, declaration) in catalog.declarations().iter().enumerate() {
            let terminal_psi::ScalarApplication::Evaluate { entry, .. } = declaration else {
                continue;
            };
            let terminal_psi::TargetMachineCallable::Machine(machine) = entry else {
                continue;
            };
            let machine = *machine;
            if !self.contains_machine(machine) {
                continue;
            }
            let application = u64::try_from(position)
                .ok()
                .and_then(|position| position.checked_add(1))
                .and_then(semantic_vocabulary::ScalarApplicationId::new)
                .ok_or("native scalar application coordinate exceeds its catalog")?;
            if catalog.conditions.contains_subject(
                terminal_psi::ScalarConditionSubject::Application(application),
            ) {
                demanded.push(application);
            }
        }
        if demanded.len() > 1 {
            demanded.sort_unstable();
            demanded.dedup();
        }
        Ok(demanded)
    }
}

mod storage;
