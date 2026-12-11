//! Keep a caller's other callback fields when every location a lent
//! package may modify can be placed in the caller's live storage.
#[cfg(test)]
use super::super::borrowed_call_frame::numeric_storage;
use super::super::borrowed_call_frame::{
    BorrowedCallFrame, closed_callback, numeric_storage_indexed, parameter_place_set,
};
use super::*;
use crate::descriptor_lifetimes::StructuralTypeIndex;
use crate::descriptor_results::DescriptorContentsQuery;
use crate::{SharedMutation, packages::CheckedPackageSites, shared_mutation_indexed};
#[cfg(test)]
use semantic_vocabulary::ScalarType;
use terminal_psi::{Operation, StructuralPathSegment as Step, TerminalMachine, TerminalModule};

enum MachineBlockLookup {
    Dense(arena::IdTable<semantic_vocabulary::BlockId, usize>),
    Sparse(Vec<(semantic_vocabulary::BlockId, usize)>),
}

impl MachineBlockLookup {
    fn new(machine: &TerminalMachine) -> Self {
        let max_entries = machine.blocks.len().saturating_mul(2).max(16);
        if let Ok(table) = arena::IdTable::from_rows_with_gaps(
            machine
                .blocks
                .iter()
                .enumerate()
                .map(|(idx, block)| (block.id, idx)),
            max_entries,
        ) {
            return Self::Dense(table);
        }
        let mut pairs: Vec<_> = machine
            .blocks
            .iter()
            .enumerate()
            .map(|(idx, block)| (block.id, idx))
            .collect();
        pairs.sort_unstable_by_key(|&(id, _)| id);
        Self::Sparse(pairs)
    }

    fn get(&self, id: semantic_vocabulary::BlockId) -> Option<usize> {
        match self {
            Self::Dense(table) => table.get(id).copied(),
            Self::Sparse(pairs) => pairs
                .binary_search_by_key(&id, |&(key, _)| key)
                .ok()
                .map(|idx| pairs[idx].1),
        }
    }
}

pub(super) fn refine_package_writes(
    module: &TerminalModule,
    type_index: &StructuralTypeIndex<'_>,
    graph: &mut [DescriptorMachine],
    packages: &CheckedPackageSites,
) {
    if module.execution.packages.schemas.is_empty() {
        return;
    }
    let mut package_records = arena::IdSet::<StructuralTypeId>::new();
    for schema in &module.execution.packages.schemas {
        package_records.insert(schema.record);
    }
    // Read every cut against the original conservative graph. One refinement
    // must never become the evidence for another.
    let mut changes = Vec::new();
    let mut references = DescriptorAnalysis::with_reference_slots_indexed(
        &module.types.structural_types,
        type_index,
        &*graph,
    );
    for (ordinal, flow) in graph.iter().enumerate() {
        let Some(machine) = module.machine(flow.id) else {
            continue;
        };
        let mut block_lookup: Option<MachineBlockLookup> = None;
        let mut parameter_places: Option<arena::IdSet<PlaceId>> = None;
        for (&at, writes) in &flow.payload_invalidations {
            if !writes.iter().any(Option::is_none) || flow.unresolved_contents_writes.contains(&at)
            {
                continue;
            }
            let block_lookup = block_lookup.get_or_insert_with(|| MachineBlockLookup::new(machine));
            let operation = block_lookup
                .get(at.0)
                .and_then(|idx| machine.blocks[idx].operations.get(at.1 as usize));
            if let Some(footprint) = operation.and_then(|op| {
                if op.kind.callable_invocation().is_some() {
                    local_opened_callback(module, packages, machine, op, at, &mut references)
                } else {
                    let parameter_places =
                        parameter_places.get_or_insert_with(|| parameter_place_set(flow));
                    local_package_arguments(
                        module,
                        type_index,
                        packages,
                        &package_records,
                        parameter_places,
                        machine,
                        flow,
                        op,
                        at,
                        &mut references,
                    )
                }
            }) {
                changes.push((ordinal, at, footprint));
            }
        }
    }
    for (ordinal, at, footprint) in changes {
        graph[ordinal].payload_invalidations.insert(at, footprint);
    }
}

fn read_only_numeric_storage(type_index: &StructuralTypeIndex<'_>, id: StructuralTypeId) -> bool {
    numeric_storage_indexed(type_index, id)
        && shared_mutation_indexed(type_index, id, &[]) == SharedMutation::None
}

/// Recover the checked lender of every opened input. A mutable borrow of
/// local data-only storage can write through that lender but cannot follow
/// another reference. A shared input also needs a read-only storage policy.
fn local_opened_callback(
    module: &TerminalModule,
    packages: &CheckedPackageSites,
    machine: &TerminalMachine,
    operation: &Operation,
    at: DescriptorPosition,
    references: &mut DescriptorAnalysis<'_>,
) -> Option<Vec<Option<DescriptorContentsQuery>>> {
    let call = operation.kind.callable_invocation()?;
    let contract = packages.invocation_contract(machine.id, operation.id)?;
    if call.contract != contract
        || !closed_callback(&module.execution.callables.contract(contract)?.envelope)
        || !call.arguments.is_empty()
        || !call.claim_transfers.is_empty()
        || call.structural_arguments.is_empty()
    {
        return None;
    }
    let homes = crate::packages::opened_call_homes(
        module,
        packages,
        machine.id,
        operation.id,
        at,
        references,
    );
    if homes.len() != call.structural_arguments.len() {
        return None;
    }
    let type_index = references.type_index();
    let mut writes = Vec::new();
    for (actual, (_, home)) in call.structural_arguments.iter().zip(homes) {
        let root = machine.structural_place_type(home.root)?;
        let path = type_index.descriptor_path(root, &home.path)?;
        let concrete = crate::runtime_structural_path_tip(type_index, root, &path)?;
        match actual.access {
            StructuralAccess::SharedBorrow
                if read_only_numeric_storage(type_index, concrete.id) => {}
            StructuralAccess::MutableBorrow
                if machine.structural_parameter(home.root).is_none()
                    && path
                        .iter()
                        .all(|step| matches!(step, Step::Field(_) | Step::FixedIndex(_)))
                    && numeric_storage_indexed(type_index, concrete.id) =>
            {
                writes.push(Some(DescriptorContentsQuery::from_location(&home)));
            }
            _ => return None,
        }
    }
    Some(writes)
}

#[allow(clippy::too_many_arguments)]
fn local_package_arguments(
    module: &TerminalModule,
    type_index: &StructuralTypeIndex<'_>,
    packages: &CheckedPackageSites,
    package_records: &arena::IdSet<StructuralTypeId>,
    parameter_places: &arena::IdSet<PlaceId>,
    machine: &TerminalMachine,
    flow: &DescriptorMachine,
    operation: &Operation,
    at: DescriptorPosition,
    references: &mut DescriptorAnalysis<'_>,
) -> Option<Vec<Option<DescriptorContentsQuery>>> {
    let call = terminal_psi::direct_call_parts(&operation.kind)?;
    if !call.arguments.is_empty() {
        return None;
    }
    BorrowedCallFrame {
        types: type_index,
        catalog: &module.execution.callables,
        flow,
        parameter_places,
        at,
    }
    .argument_writes(
        call.callee,
        call.structural_arguments,
        references,
        |record| package_records.contains(record),
        |references, actual, path, _, _| {
            crate::packages::local_mutable_field_homes(
                module,
                machine,
                at,
                references,
                actual,
                path,
                Some(packages),
            )
        },
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use terminal_psi::{
        StructuralFieldDeclaration, StructuralFieldType, StructuralMultiplicity,
        StructuralRecordStorage, StructuralTypeDeclaration, StructuralTypeShape,
        TerminalIdentityIndex,
    };

    #[test]
    fn a_shared_callback_can_mutate_an_atomic_numeric_field() {
        let mut module = TerminalModule::for_entry(semantic_vocabulary::MachineId::new(1).unwrap());
        let id = StructuralTypeId::new(1).unwrap();
        let record = |ty| StructuralTypeDeclaration {
            id,
            identity: TerminalIdentityIndex(1),
            declaration_identity: Default::default(),
            requires: vec![],
            quotient_carrier: None,
            owns_linear_claim: false,
            no_code_affine_cleanup: true,
            multiplicity: StructuralMultiplicity::Unrestricted,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
            shape: StructuralTypeShape::Record {
                fields: vec![StructuralFieldDeclaration {
                    id: semantic_vocabulary::StructuralFieldId::new(1).unwrap(),
                    identity: TerminalIdentityIndex(2),
                    declaration_identity: Default::default(),
                    inline_carrier: None,
                    relevance: language_core::BindingRelevance::Relevant,
                    storage: None,
                    field_type: ty,
                }],
                storage: StructuralRecordStorage::Packed,
            },
        };
        module
            .types
            .structural_types
            .push(record(StructuralFieldType::Scalar(ScalarType::Boolean)));
        assert!(read_only_numeric_storage(
            &StructuralTypeIndex::new(&module.types.structural_types),
            id
        ));
        module.types.structural_types[0] = record(StructuralFieldType::Atomic(ScalarType::Boolean));
        assert!(numeric_storage(&module.types.structural_types, id));
        assert!(!read_only_numeric_storage(
            &StructuralTypeIndex::new(&module.types.structural_types),
            id
        ));
    }
}
