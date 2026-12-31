// Support file for `packages`: proves whether a package's storage version
// (and any separately materialized reference) stays live between a projection
// and a later use, with a same-block fast path before full descriptor replay.
use super::*;

// A saved descriptor may be reused across blocks or intervening writes when
// every incoming path retains this package's storage. Reuse the descriptor
// replay that already accounts for field overlap, call write frames and loans.
pub(super) fn same_storage_version(
    module: &TerminalModule,
    type_index: &StructuralTypeIndex<'_>,
    machine: &TerminalMachine,
    opened: &TerminalPackageOpening,
    projection: OperationId,
    call: OperationId,
    materialized: Option<semantic_vocabulary::PlaceId>,
) -> bool {
    use crate::descriptors::descriptor_results::payload_versions::require_preserved_observed_storage;
    use crate::descriptors::descriptor_results::{
        DescriptorPayloadTarget, terminal_borrowed_storage_graph_from,
    };
    let (mut read, mut use_site, mut read_block_index) = (None, None, None);
    for (block_index, block) in machine.blocks.iter().enumerate() {
        for (index, operation) in block.operations.iter().enumerate() {
            if read.is_none() && operation.id == projection {
                let Ok(offset) = u32::try_from(index) else {
                    return false;
                };
                read = Some((block.id, offset));
                read_block_index = Some(block_index);
            }
            if use_site.is_none() && operation.id == call {
                let Ok(offset) = u32::try_from(index) else {
                    return false;
                };
                use_site = Some((block.id, offset));
            }
            if read.is_some() && use_site.is_some() {
                break;
            }
        }
        if read.is_some() && use_site.is_some() {
            break;
        }
    }
    let (Some(read), Some(use_site), Some(read_block_index)) = (read, use_site, read_block_index)
    else {
        return false;
    };
    // Same-block fast path: avoid constructing the full borrowed-storage graph
    // when every intervening instruction is a pure scalar op or a same-opening
    // call that only borrows the stored reference and disjoint primitive inputs.
    if read.0 == use_site.0 && read.1 < use_site.1 {
        let block = &machine.blocks[read_block_index];
        let between = &block.operations[read.1 as usize + 1..use_site.1 as usize];
        let subject_has_runtime_index = opened
            .subject
            .path
            .iter()
            .any(|step| matches!(step, StructuralPathSegment::RuntimeIndex { .. }));
        if between.iter().all(|operation| match &operation.kind {
            OperationKind::PrimitiveScalarRead { .. }
            | OperationKind::BooleanConstant { .. }
            | OperationKind::IntegerConstant { .. } => true,
            // Calling the stored machine on a fresh reborrow can mutate its
            // pointee, while neither stored field was given to the callee
            // for replacement. Other effects still require ordinary replay.
            OperationKind::CallMachine {
                contract,
                structural_arguments,
                ..
            } => module
                .execution
                .callables
                .contract(*contract)
                .is_some_and(|contract| {
                    if !contract.envelope.service_reach.is_empty()
                        || !contract.envelope.invocations.is_empty()
                        || contract.envelope.suspends
                        || contract.envelope.blocks
                        || structural_arguments.len() != contract.structural_parameters.len()
                        || !contract
                            .structural_parameters
                            .iter()
                            .any(|formal| opened.witnesses.contains(&formal.structural_type))
                    {
                        return false;
                    }
                    let sites = &module.execution.packages.sites;
                    let same_opening = sites
                        .binary_search_by_key(&(machine.id, operation.id), |site| {
                            (site.machine, site.operation)
                        })
                        .ok()
                        .and_then(|index| match sites[index].event {
                            TerminalPackageEvent::Invoke { opening: index } => {
                                opening(module, machine.id, index).ok()
                            }
                            _ => None,
                        })
                        == Some(opened);
                    same_opening
                        && structural_arguments
                            .iter()
                            .zip(&contract.structural_parameters)
                            .all(|(arg, formal)| {
                                arg.access != StructuralAccess::Owned
                                    && formal.access == arg.access
                                    && if opened.witnesses.contains(&formal.structural_type) {
                                        opening::subject_reference(
                                            module,
                                            type_index,
                                            machine,
                                            operation,
                                            opened,
                                            arg,
                                            opening::FieldMatch::StoredReference,
                                        )
                                        .is_some()
                                    } else {
                                        !subject_has_runtime_index
                                            && separate_primitive_input(
                                                type_index,
                                                machine,
                                                opened,
                                                materialized,
                                                arg,
                                                formal.structural_type,
                                            )
                                    }
                            })
                }),
            _ => false,
        }) {
            return true;
        }
    }
    let resolve_location = |place, path: &[StructuralPathSegment]| {
        let root = machine.structural_place_type(place)?;
        type_index.descriptor_location(place, root, path, None)
    };
    let Some(subject_location) = resolve_location(opened.subject.place, &opened.subject.path)
    else {
        return false;
    };
    let materialized_location = match materialized {
        Some(place) => match resolve_location(place, &[]) {
            Some(location) => Some(location),
            None => return false,
        },
        None => None,
    };
    let Ok(graph) = terminal_borrowed_storage_graph_from(module, [machine.id], &[]) else {
        return false;
    };
    let preserved = |location, witness: bool| {
        require_preserved_observed_storage(
            &module.types.structural_types,
            &graph,
            machine.id,
            read,
            use_site,
            &DescriptorPayloadTarget::current(location),
            |(block, position)| {
                witness
                    && machine
                        .block(&block)
                        .and_then(|block| block.operations.get(position as usize))
                        .is_some_and(|operation| {
                            preserves_package_witness(
                                module, type_index, machine, opened, operation,
                            )
                        })
            },
        )
        .is_ok()
    };
    // Field replacement preserves the package association, while an independently
    // materialized reference must also survive as its own unchanged storage.
    preserved(subject_location, true)
        && !materialized_location.is_some_and(|location| !(preserved(location, false)))
}

/// Updating one member keeps the witness. Whole-package writes, indirect selectors
/// and changes of the separately materialized carrier still require ordinary replay.
fn preserves_package_witness(
    module: &TerminalModule,
    type_index: &StructuralTypeIndex<'_>,
    machine: &TerminalMachine,
    opened: &TerminalPackageOpening,
    operation: &Operation,
) -> bool {
    if !matches!(
        operation.kind,
        OperationKind::StructuralScalarFieldStore { .. }
            | OperationKind::StoreStructuralField { .. }
    ) {
        return false;
    }
    if !opened.subject.path.iter().all(|step| {
        matches!(
            step,
            StructuralPathSegment::Field(_)
                | StructuralPathSegment::Case(_)
                | StructuralPathSegment::FixedIndex(_)
        )
    }) {
        return false;
    }
    let sites = &module.execution.packages.sites;
    if let Ok(index) = sites.binary_search_by_key(&(machine.id, operation.id), |site| {
        (site.machine, site.operation)
    }) {
        // Every Store in the returned module must independently prove its exact
        // destination, source and witness. Whole-package replacements cannot
        // supply this receipt, even when they write another value of the same type.
        return matches!(sites[index].event,
            TerminalPackageEvent::Store { opening: index, .. }
                if opening(module, machine.id, index).ok() == Some(opened));
    }
    let OperationKind::StructuralScalarFieldStore {
        destination,
        path,
        field,
        ..
    } = &operation.kind
    else {
        return false;
    };
    // An ordinary scalar member such as a tag needs no opening evidence.
    *destination == opened.subject.place
        && crate::structural_paths_select_same_location(path, &opened.subject.path)
        && fields_indexed(type_index, opened.record).is_ok_and(|fields| {
            fields.iter().any(|decl| {
                decl.id == *field
                    && matches!(decl.field_type, StructuralFieldType::Scalar(_))
                    && !decl.relevance.is_erased()
                    && !fields::field_needs_opening(module, type_index, opened.record, decl)
            })
        })
}

/// A separate scalar or scalar collection can lend its elements without
/// lending storage for this package, its references or its callbacks. A dynamic selector may depend
/// on mutable backing, so its version still needs ordinary storage replay.
fn separate_primitive_input(
    type_index: &StructuralTypeIndex<'_>,
    machine: &TerminalMachine,
    opened: &TerminalPackageOpening,
    materialized: Option<semantic_vocabulary::PlaceId>,
    argument: &StructuralArgument,
    formal: StructuralTypeId,
) -> bool {
    argument.path.is_empty()
        && argument.place != opened.subject.place
        && Some(argument.place) != materialized
        && machine.structural_parameters.iter().any(|parameter| {
            parameter.place == argument.place
                && parameter.structural_type == formal
                && terminal_psi::structural_access_covers(parameter.access, argument.access)
        })
        && primitive_output_storage(type_index, formal)
}

fn primitive_output_storage(
    type_index: &StructuralTypeIndex<'_>,
    formal: StructuralTypeId,
) -> bool {
    let Some(declared) = type_index.find(formal) else {
        return false;
    };
    let (element, target_declaration) = match declared.shape {
        StructuralTypeShape::ByteSequence(_) => return true,
        StructuralTypeShape::ElementView { element, .. } => (element, type_index.find(element)),
        _ => (formal, Some(declared)),
    };
    let scalar = match target_declaration.map(|ty| &ty.shape) {
        Some(StructuralTypeShape::PrimitiveScalar(scalar)) => Some(*scalar),
        Some(StructuralTypeShape::FixedArray { .. }) => {
            crate::scalars::scalar_array::scalar_array_leaf_shape_indexed(type_index, element)
                .map(|(scalar, _)| scalar)
        }
        _ => None,
    };
    match scalar {
        Some(ScalarType::BooleanBits(_) | ScalarType::IeeeFloat(_)) => true,
        Some(ScalarType::Integer(integer)) => !integer.is_address(),
        Some(ScalarType::UnsizedBoolean | ScalarType::Callable(_)) | None => false,
    }
}
