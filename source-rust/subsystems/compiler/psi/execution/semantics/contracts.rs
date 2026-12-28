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
        let unique_at = |index: usize| {
            let row = contracts.get(index)?;
            let duplicate_prev = index > 0 && contracts[index - 1].id == id;
            let duplicate_next = contracts.get(index + 1).is_some_and(|next| next.id == id);
            (row.id == id && !duplicate_prev && !duplicate_next).then_some(row)
        };
        let first = contracts.first()?;
        if id < first.id {
            return None;
        }
        if id == first.id {
            return unique_at(0);
        }
        let last_index = contracts.len() - 1;
        let last = &contracts[last_index];
        if id > last.id {
            return None;
        }
        if id == last.id {
            return unique_at(last_index);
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
            && contracts.get(slot).is_some_and(|row| row.id == id)
        {
            return unique_at(slot);
        }
        if let Some(offset) = id
            .get()
            .checked_sub(first.id.get())
            .and_then(|slot| usize::try_from(slot).ok())
            && contracts.get(offset).is_some_and(|row| row.id == id)
        {
            return unique_at(offset);
        }
        let offset = contracts[1..last_index]
            .binary_search_by_key(&id, |contract| contract.id)
            .ok()?;
        unique_at(1 + offset)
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

#[cfg(test)]
mod tests {
    use super::*;

    fn contract_id(raw: u64) -> semantic_vocabulary::ContractId {
        semantic_vocabulary::ContractId::new(raw).unwrap()
    }

    fn psi_with_contract_ids(ids: &[u64]) -> Psi {
        let mut psi = Psi::declarations();
        psi.execution.declaration_contracts = ids
            .iter()
            .copied()
            .map(|id| MachineContract::empty(contract_id(id)))
            .collect();
        psi
    }

    #[test]
    fn declaration_contract_finds_unique_rows_and_rejects_duplicates() {
        // Dense table: first, interior, last, and out-of-range lookups.
        let dense = psi_with_contract_ids(&[1, 2, 3, 4]);
        for id in [1, 2, 3, 4] {
            assert_eq!(
                dense
                    .declaration_contract(contract_id(id))
                    .map(|contract| contract.id),
                Some(contract_id(id))
            );
        }
        assert!(dense.declaration_contract(contract_id(5)).is_none());

        // Sparse table: exercises binary search and offset probes.
        let sparse = psi_with_contract_ids(&[10, 20, 35, 50]);
        for id in [10, 20, 35, 50] {
            assert_eq!(
                sparse
                    .declaration_contract(contract_id(id))
                    .map(|contract| contract.id),
                Some(contract_id(id))
            );
        }
        for missing in [5, 15, 25, 40, 60] {
            assert!(sparse.declaration_contract(contract_id(missing)).is_none());
        }

        // Duplicate at first, dense interior, offset-hit interior, sparse interior, and last.
        let dup_first = psi_with_contract_ids(&[1, 1, 2, 3]);
        assert!(dup_first.declaration_contract(contract_id(1)).is_none());
        assert!(dup_first.declaration_contract(contract_id(2)).is_some());

        let dup_dense_interior = psi_with_contract_ids(&[1, 2, 2, 3]);
        assert!(
            dup_dense_interior
                .declaration_contract(contract_id(2))
                .is_none()
        );
        assert!(
            dup_dense_interior
                .declaration_contract(contract_id(1))
                .is_some()
        );

        let dup_offset_interior = psi_with_contract_ids(&[10, 11, 11, 12]);
        assert!(
            dup_offset_interior
                .declaration_contract(contract_id(11))
                .is_none()
        );

        let dup_sparse_interior = psi_with_contract_ids(&[10, 20, 20, 30, 40]);
        assert!(
            dup_sparse_interior
                .declaration_contract(contract_id(20))
                .is_none()
        );
        assert!(
            dup_sparse_interior
                .declaration_contract(contract_id(30))
                .is_some()
        );

        let dup_last = psi_with_contract_ids(&[1, 2, 3, 3]);
        assert!(dup_last.declaration_contract(contract_id(3)).is_none());
        assert!(dup_last.declaration_contract(contract_id(2)).is_some());
    }
}
