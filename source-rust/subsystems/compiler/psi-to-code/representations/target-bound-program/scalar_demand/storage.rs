// Computes structural storage-extent scalar application demands for in-scope machines and boundaries.

use super::ScalarDemand;
use calling_conventions::terminal_layout::TerminalLayoutError;
use semantic_vocabulary::ScalarApplicationId;
use terminal_psi::{StructuralAccess, StructuralTypeShape, TerminalModule};
use terminal_semantics::descriptor_results::FlatIdMap;

fn transports_borrow_without_inline_storage(
    shape: &StructuralTypeShape,
    access: StructuralAccess,
) -> bool {
    use calling_conventions::terminal_layout::{borrowed_slice_element, opaque_borrow_transport};
    opaque_borrow_transport(shape, access).is_some()
        || borrowed_slice_element(shape, access).is_some()
}

/// Selecting a checked hidden borrow loads the stored reference. The
/// selected callee knows the concrete pointee; the caller needs only the
/// geometry leading to the reference itself.
fn call_argument_storage<'a>(
    storage: terminal_psi::StructuralStorageUse<'a>,
    arguments: &[terminal_psi::StructuralArgument],
    checked_borrow: impl Fn(usize) -> bool,
) -> terminal_psi::StructuralStorageUse<'a> {
    let terminal_psi::StructuralStorageUse::Projection(mut projection) = storage else {
        return storage;
    };
    let Some((terminal_psi::StructuralPathSegment::Referent, carrier)) =
        projection.path.split_last()
    else {
        return storage;
    };
    if projection.field.is_none()
        && arguments.iter().enumerate().any(|(index, argument)| {
            argument.place == projection.root
                && argument.path == projection.path
                && argument.access != StructuralAccess::Owned
                && checked_borrow(index)
        })
    {
        projection.path = carrier;
    }
    projection.into()
}

impl ScalarDemand<'_> {
    pub(super) fn storage_extent_demand(
        &self,
        module: &TerminalModule,
        layouts: &psi_target_layouts::AdmittedTargetLayouts,
    ) -> Result<Vec<ScalarApplicationId>, String> {
        let mut declarations = module
            .types
            .structural_types
            .iter()
            .map(|declaration| (declaration.id, declaration))
            .collect::<FlatIdMap<_, _>>();
        // Admitted target layouts carry concrete resolved record shapes that
        // supersede the module's abstract structural declarations.
        for resolved in layouts.resolved_records() {
            declarations.insert(resolved.id, resolved);
        }
        // Opaque borrows transport an address and direct slices transport a
        // descriptor. Neither requires inline storage for the formal.
        let parameter_storage = |formal: &terminal_psi::StructuralParameterDeclaration| {
            let fixed_transport = declarations.get(&formal.structural_type).is_some_and(|ty| {
                transports_borrow_without_inline_storage(&ty.shape, formal.access)
            });
            (!fixed_transport).then_some(formal.structural_type)
        };
        let package_sites = terminal_semantics::packages::check_package_sites(module)?;
        let mut roots = Vec::new();
        for machine in module
            .machines
            .iter()
            .filter(|machine| self.contains_machine(machine.id))
        {
            roots.extend(
                machine
                    .structural_parameters
                    .iter()
                    .chain(machine.block_structural_parameters())
                    .filter_map(&parameter_storage),
            );
            roots.extend(
                machine
                    .result
                    .structural()
                    .map(|result| result.structural_type),
            );
            for place in &machine.structural_places {
                roots.extend(place.kind.produced_structural_type());
            }
            let mut borrowed_slices = machine
                .structural_parameters
                .iter()
                .chain(machine.block_structural_parameters())
                .filter(|formal| {
                    declarations.get(&formal.structural_type).is_some_and(|ty| {
                        calling_conventions::terminal_layout::borrowed_slice_element(
                            &ty.shape,
                            formal.access,
                        )
                        .is_some()
                    })
                })
                .map(|formal| formal.place)
                .collect::<Vec<_>>();
            if borrowed_slices.len() > 1 {
                borrowed_slices.sort_unstable();
                borrowed_slices.dedup();
            }
            let include_root = |place| borrowed_slices.binary_search(&place).is_err();
            let needs_argument_storage = |argument: &terminal_psi::StructuralArgument| {
                argument.access == terminal_psi::StructuralAccess::Owned
                    || !argument.path.is_empty()
                    || machine
                        .structural_parameter(argument.place)
                        .is_none_or(|formal| parameter_storage(formal).is_some())
            };
            for block in &machine.blocks {
                for operation in &block.operations {
                    roots.extend(
                        operation
                            .result
                            .structural()
                            .map(|result| result.structural_type),
                    );
                    for (storage, _) in operation
                        .kind
                        .storage_uses_with_arguments(needs_argument_storage)
                    {
                        let storage = if let terminal_psi::OperationKind::CallMachine {
                            structural_arguments,
                            ..
                        } = &operation.kind
                        {
                            call_argument_storage(storage, structural_arguments, |index| {
                                package_sites
                                    .borrowed_argument(machine.id, operation.id, index)
                                    .is_some()
                            })
                        } else {
                            storage
                        };
                        terminal_semantics::storage_operand_dependencies(
                            machine,
                            &declarations,
                            storage,
                            &mut roots,
                            include_root,
                        )
                        .map_err(|reason| {
                            format!("native storage demand for {:?}: {reason}", operation.id)
                        })?;
                    }
                }
                for projection in block
                    .terminator
                    .storage_uses_with_arguments(needs_argument_storage)
                {
                    terminal_semantics::storage_operand_dependencies(
                        machine,
                        &declarations,
                        projection.into(),
                        &mut roots,
                        include_root,
                    )
                    .map_err(|reason| {
                        format!(
                            "native terminator storage demand for {:?}: {reason}",
                            machine.id
                        )
                    })?;
                }
            }
        }
        for boundary in module
            .interfaces
            .boundary_machines
            .iter()
            .filter(|boundary| self.contains_boundary(boundary.id))
        {
            roots.extend(
                boundary
                    .structural_parameters
                    .iter()
                    .filter_map(&parameter_storage),
            );
            if let terminal_psi::BoundaryMachineResult::Structural(result) = &boundary.result {
                roots.push(result.structural_type);
            }
        }
        if roots.len() > 1 {
            roots.sort_unstable();
            roots.dedup();
        }
        let witnesses = module.execution.packages.abstract_witnesses();
        calling_conventions::terminal_layout::StructuralLayouts::with_storage_inputs(
            declarations.into_iter().map(|(_, declaration)| declaration),
            calling_conventions::terminal_layout::StorageLayoutInputs {
                owned_sequences: self.owned_sequence_bounds,
                package_witnesses: &witnesses,
                execution_owners: self.execution_owners,
                ..Default::default()
            },
        )
        .map_err(|error| format!("native storage declarations: {error:?}"))?
        .required_scalar_extents(roots)
        .map(|applications| applications.into_iter().collect())
        .map_err(|error| {
            storage_extent_error(error, &module.identities, &module.types.structural_types)
        })
    }
}

// Type IDs are local to a publication. Recover the name from that same
// module only on failure, including when an inner field overflowed.
fn storage_extent_error(
    error: TerminalLayoutError,
    identities: &terminal_psi::TerminalIdentityTable,
    types: &[terminal_psi::StructuralTypeDeclaration],
) -> String {
    let message = format!("native storage extent demand: {error:?}");
    let TerminalLayoutError::StructuralTypeTooLarge(id) = error else {
        return message;
    };
    let Some(row) = types.iter().find(|row| row.id == id) else {
        return message;
    };
    for index in [row.declaration_identity, row.identity] {
        if let Some(name) = identities.text(index).filter(|name| !name.is_empty()) {
            return format!("{message} for {name:?}");
        }
    }
    message
}

#[cfg(test)]
mod tests;
