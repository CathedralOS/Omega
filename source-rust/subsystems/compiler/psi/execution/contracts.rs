// Resolves declaration contracts, required preconditions, and structural
// parameters for `Psi` call targets.
use crate::*;
use semantic_vocabulary::{MachineId, Proposition};

impl Psi {
    pub fn declaration_contract(
        &self,
        id: semantic_vocabulary::ContractId,
    ) -> Option<&crate::MachineContract> {
        let contracts = &self.execution.declaration_contracts;
        let first = contracts.first()?;
        if id < first.id {
            return None;
        }
        if id == first.id {
            return Some(first);
        }
        let last_index = contracts.len() - 1;
        let last = &contracts[last_index];
        if id > last.id {
            return None;
        }
        if id == last.id {
            return Some(last);
        }
        if last_index <= 1 {
            return None;
        }
        // Probe the 1-based dense slot and the offset from `first.id` before
        // falling back to binary search over the interior slice.
        if let Some(slot) = id
            .get()
            .checked_sub(1)
            .and_then(|slot| usize::try_from(slot).ok())
            && let Some(row) = contracts.get(slot)
            && row.id == id
        {
            return Some(row);
        }
        if let Some(offset) = id
            .get()
            .checked_sub(first.id.get())
            .and_then(|slot| usize::try_from(slot).ok())
            && let Some(row) = contracts.get(offset)
            && row.id == id
        {
            return Some(row);
        }
        contracts[1..last_index]
            .binary_search_by_key(&id, |contract| contract.id)
            .ok()
            .map(|offset| &contracts[1 + offset])
    }

    /// Read the public contract of this call without changing the body being
    /// executed. The selected association is checked with the module's other
    /// conformance records; finding a header here grants no permission.
    pub fn invocation_machine_contract(
        &self,
        callee: MachineId,
        required: Option<semantic_vocabulary::ContractId>,
    ) -> Option<&crate::MachineContract> {
        let body = self.machine(callee)?;
        let Some(required) = required else {
            return Some(&body.contract);
        };
        let contract = self.declaration_contract(required)?;
        let selected = contract.selected_application.as_ref()?;
        (selected.realization == callee).then_some(contract)
    }

    /// Read the written contract of the exact declaration a call names. A
    /// boundary contributes its interface contract, never a fabricated body
    /// or a body-derived result summary. Provider admission remains separate.
    pub fn invocation_requires(
        &self,
        callee: crate::TargetMachineCallable,
        required: Option<semantic_vocabulary::ContractId>,
    ) -> Option<&[Proposition]> {
        match callee {
            crate::TargetMachineCallable::Machine(callee) => {
                Some(&self.invocation_machine_contract(callee, required)?.requires)
            }
            // Boundaries have no selected realization body, so a `required`
            // declaration contract cannot apply to them.
            crate::TargetMachineCallable::Boundary(_) if required.is_some() => None,
            crate::TargetMachineCallable::Boundary(boundary) => {
                Some(&self.boundary_machine(boundary)?.scalar_requires)
            }
        }
    }

    pub fn invocation_structural_parameters(
        &self,
        callee: crate::TargetMachineCallable,
        required: Option<semantic_vocabulary::ContractId>,
    ) -> Option<&[StructuralParameterDeclaration]> {
        match callee {
            crate::TargetMachineCallable::Machine(callee) => Some(
                &self
                    .invocation_machine_contract(callee, required)?
                    .structural_parameters,
            ),
            // Boundaries have no selected realization body, so a `required`
            // declaration contract cannot apply to them.
            crate::TargetMachineCallable::Boundary(_) if required.is_some() => None,
            crate::TargetMachineCallable::Boundary(_) => {
                self.callable_structural_parameters(callee)
            }
        }
    }

    pub fn callable_structural_parameters(
        &self,
        callable: crate::TargetMachineCallable,
    ) -> Option<&[StructuralParameterDeclaration]> {
        match callable {
            crate::TargetMachineCallable::Machine(machine) => {
                Some(&self.machine(machine)?.structural_parameters)
            }
            crate::TargetMachineCallable::Boundary(boundary) => {
                Some(&self.boundary_machine(boundary)?.structural_parameters)
            }
        }
    }
}
