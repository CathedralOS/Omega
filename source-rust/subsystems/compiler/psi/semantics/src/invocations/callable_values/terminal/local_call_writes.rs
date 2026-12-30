// Narrows conservative call-site payload invalidations for Terminal package
// calls whose lent storage can be bounded to local data-only homes
// (`callable_values::terminal` submodule).

#[cfg(test)]
use super::super::borrowed_call_frame::numeric_storage;
use super::super::borrowed_call_frame::{
    BorrowedCallFrame, closed_callback, numeric_storage_indexed, parameter_place_set,
};
use super::*;
use crate::descriptor_lifetimes::StructuralTypeIndex;
use crate::descriptor_results::DescriptorContentsQuery;
use crate::descriptor_results::terminal_flow::BlockLookup;
use crate::{SharedMutation, packages::CheckedPackageSites, shared_mutation_indexed};
#[cfg(test)]
use semantic_vocabulary::ScalarType;
use terminal_psi::{Operation, StructuralPathSegment as Step, TerminalMachine, TerminalModule};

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
        let mut block_lookup = None;
        let mut parameter_places: Option<arena::IdSet<PlaceId>> = None;
        for (&at, writes) in &flow.payload_invalidations {
            if !writes.iter().any(Option::is_none) || flow.unresolved_contents_writes.contains(&at)
            {
                continue;
            }
            let blocks = block_lookup.get_or_insert_with(|| BlockLookup::new(&machine.blocks));
            let operation = blocks
                .unique(at.0)
                .and_then(|block| block.operations.get(at.1 as usize));
            if let Some(footprint) = operation.and_then(|operation| {
                if operation.kind.callable_invocation().is_some() {
                    local_opened_callback(module, packages, machine, operation, at, &mut references)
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
                        operation,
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

// A shared borrow of numeric storage is only read-only when it has no interior
// (e.g. atomic) mutation; otherwise a closed callback could still write through it.
fn read_only_numeric_storage(type_index: &StructuralTypeIndex<'_>, id: StructuralTypeId) -> bool {
    numeric_storage_indexed(type_index, id)
        && shared_mutation_indexed(type_index, id, &[]) == SharedMutation::None
}

// A shared input contributes no write. A mutable input contributes
// exactly one if its local home passes the checks below.
fn opened_write_count(arguments: &[terminal_psi::StructuralArgument]) -> Option<usize> {
    let mut count = 0;
    for argument in arguments {
        match argument.access {
            StructuralAccess::SharedBorrow => {}
            StructuralAccess::MutableBorrow => count += 1,
            StructuralAccess::Owned | StructuralAccess::WriteOnlyBorrow => return None,
        }
    }
    Some(count)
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
    let write_count = opened_write_count(call.structural_arguments)?;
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
    let mut writes = Vec::with_capacity(write_count);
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
    fn opened_writes_count_only_mutable_borrows() {
        use terminal_psi::StructuralArgument;
        let argument =
            |place, access| StructuralArgument::whole(PlaceId::new(place).unwrap(), access);
        let mut arguments = [
            argument(1, StructuralAccess::SharedBorrow),
            argument(2, StructuralAccess::MutableBorrow),
            argument(3, StructuralAccess::MutableBorrow),
        ];
        assert_eq!(opened_write_count(&arguments[..1]), Some(0));
        assert_eq!(opened_write_count(&arguments), Some(2));
        arguments[2].access = StructuralAccess::Owned;
        assert_eq!(opened_write_count(&arguments), None);
        arguments[2].access = StructuralAccess::WriteOnlyBorrow;
        assert_eq!(opened_write_count(&arguments), None);
    }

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
            .push(record(StructuralFieldType::Scalar(
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            )));
        assert!(read_only_numeric_storage(
            &StructuralTypeIndex::new(&module.types.structural_types),
            id
        ));
        module.types.structural_types[0] = record(StructuralFieldType::Atomic(
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ));
        assert!(numeric_storage(&module.types.structural_types, id));
        assert!(!read_only_numeric_storage(
            &StructuralTypeIndex::new(&module.types.structural_types),
            id
        ));
    }
}
