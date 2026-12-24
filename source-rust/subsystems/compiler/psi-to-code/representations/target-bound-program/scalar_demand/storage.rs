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
        demanded: &mut Vec<ScalarApplicationId>,
    ) -> Result<(), String> {
        let mut sorted_declarations = module
            .types
            .structural_types
            .iter()
            .map(|declaration| (declaration.id, declaration))
            .collect::<FlatIdMap<_, _>>();
        // Admitted target layouts carry concrete resolved record shapes that
        // supersede the module's abstract structural declarations.
        for resolved in layouts.resolved_records() {
            sorted_declarations.insert(resolved.id, resolved);
        }
        let max_dense_id = sorted_declarations
            .iter()
            .map(|(id, _)| id.get() as usize)
            .filter(|&raw| raw <= 65_536)
            .max()
            .unwrap_or(0);
        let mut dense_declarations = vec![None; max_dense_id + 1];
        for (&id, &declaration) in sorted_declarations.iter() {
            let raw = id.get() as usize;
            if raw < dense_declarations.len() {
                dense_declarations[raw] = Some(declaration);
            }
        }
        let lookup_declaration = |id: semantic_vocabulary::StructuralTypeId| {
            let raw = id.get() as usize;
            if raw < dense_declarations.len() {
                dense_declarations[raw]
            } else {
                sorted_declarations.get(&id).copied()
            }
        };
        // Opaque borrows transport an address and direct slices transport a
        // descriptor. Neither requires inline storage for the formal.
        let parameter_storage = |formal: &terminal_psi::StructuralParameterDeclaration| {
            let fixed_transport = lookup_declaration(formal.structural_type).is_some_and(|ty| {
                transports_borrow_without_inline_storage(&ty.shape, formal.access)
            });
            (!fixed_transport).then_some(formal.structural_type)
        };
        let package_sites = std::cell::OnceCell::new();
        let get_package_sites =
            || -> Result<&terminal_semantics::packages::CheckedPackageSites, String> {
                if let Some(sites) = package_sites.get() {
                    return Ok(sites);
                }
                let sites = terminal_semantics::packages::check_package_sites(module)?;
                Ok(package_sites.get_or_init(|| sites))
            };
        struct UniqueTypeCollector<'scratch, Out> {
            roots: &'scratch mut Out,
            seen: &'scratch mut [bool],
        }
        impl<Out: Extend<semantic_vocabulary::StructuralTypeId>> UniqueTypeCollector<'_, Out> {
            #[inline]
            fn push(&mut self, id: semantic_vocabulary::StructuralTypeId) {
                let raw = id.get() as usize;
                if raw < self.seen.len() {
                    if !self.seen[raw] {
                        self.seen[raw] = true;
                        self.roots.extend(std::iter::once(id));
                    }
                } else {
                    self.roots.extend(std::iter::once(id));
                }
            }
        }
        impl<Out: Extend<semantic_vocabulary::StructuralTypeId>>
            Extend<semantic_vocabulary::StructuralTypeId> for UniqueTypeCollector<'_, Out>
        {
            #[inline]
            fn extend<T: IntoIterator<Item = semantic_vocabulary::StructuralTypeId>>(
                &mut self,
                iter: T,
            ) {
                for id in iter {
                    self.push(id);
                }
            }
        }
        let max_type_id = dense_declarations.len().saturating_sub(1);
        let mut root_ids = Vec::new();
        let mut seen_types = vec![false; max_type_id + 1];
        let mut roots = UniqueTypeCollector {
            roots: &mut root_ids,
            seen: &mut seen_types,
        };
        let mut dense_place_types: Vec<Option<semantic_vocabulary::StructuralTypeId>> = Vec::new();
        let mut dense_param_fixed_transport: Vec<bool> = Vec::new();
        let mut borrowed_slices: Vec<semantic_vocabulary::PlaceId> = Vec::new();
        for machine in module
            .machines
            .iter()
            .filter(|machine| self.contains_machine(machine.id))
        {
            dense_place_types.clear();
            dense_param_fixed_transport.clear();
            borrowed_slices.clear();
            let mut max_place_id = 0usize;
            for place in &machine.structural_places {
                let raw = place.id.get() as usize;
                if raw <= 4096 && raw > max_place_id {
                    max_place_id = raw;
                }
            }
            for formal in machine
                .structural_parameters
                .iter()
                .chain(machine.block_structural_parameters())
            {
                let raw = formal.place.get() as usize;
                if raw <= 4096 && raw > max_place_id {
                    max_place_id = raw;
                }
            }
            if max_place_id > 0 {
                dense_place_types.resize(max_place_id + 1, None);
                dense_param_fixed_transport.resize(max_place_id + 1, false);
            }
            for place in &machine.structural_places {
                let ty = if matches!(place.kind, semantic_vocabulary::StructuralPlaceKind::Result) {
                    machine
                        .result
                        .structural()
                        .filter(|result| result.place == place.id)
                        .map(|result| result.structural_type)
                } else {
                    place.kind.produced_structural_type()
                };
                if let Some(ty) = ty {
                    let raw = place.id.get() as usize;
                    if raw < dense_place_types.len() {
                        dense_place_types[raw] = Some(ty);
                    }
                    if !matches!(place.kind, semantic_vocabulary::StructuralPlaceKind::Result) {
                        roots.push(ty);
                    }
                }
            }
            for formal in machine
                .structural_parameters
                .iter()
                .chain(machine.block_structural_parameters())
            {
                let needs_inline = parameter_storage(formal).is_some();
                if needs_inline {
                    roots.push(formal.structural_type);
                }
                let raw = formal.place.get() as usize;
                if raw < dense_place_types.len() {
                    dense_place_types[raw] = Some(formal.structural_type);
                    dense_param_fixed_transport[raw] = !needs_inline;
                }
                if lookup_declaration(formal.structural_type).is_some_and(|ty| {
                    calling_conventions::terminal_layout::borrowed_slice_element(
                        &ty.shape,
                        formal.access,
                    )
                    .is_some()
                }) {
                    borrowed_slices.push(formal.place);
                }
            }
            if let Some(result) = machine.result.structural() {
                roots.push(result.structural_type);
            }
            if borrowed_slices.len() > 1 {
                borrowed_slices.sort_unstable();
                borrowed_slices.dedup();
            }
            let include_root = |place| {
                borrowed_slices.is_empty() || borrowed_slices.binary_search(&place).is_err()
            };
            let place_type_fast = |place: semantic_vocabulary::PlaceId| {
                let raw = place.get() as usize;
                if raw < dense_place_types.len() {
                    dense_place_types[raw]
                } else {
                    machine.structural_place_type(place)
                }
            };
            let needs_argument_storage = |argument: &terminal_psi::StructuralArgument| {
                if argument.access == terminal_psi::StructuralAccess::Owned
                    || !argument.path.is_empty()
                {
                    return true;
                }
                let raw = argument.place.get() as usize;
                if raw < dense_param_fixed_transport.len() {
                    !dense_param_fixed_transport[raw]
                } else {
                    !machine
                        .structural_parameter(argument.place)
                        .is_some_and(|formal| parameter_storage(formal).is_none())
                }
            };
            for block in &machine.blocks {
                for operation in &block.operations {
                    if let terminal_psi::OperationKind::ReadScalarApplication { application } =
                        operation.kind
                    {
                        demanded.push(application);
                    }
                    if let Some(result) = operation.result.structural() {
                        roots.push(result.structural_type);
                    }
                    let mut op_error: Option<String> = None;
                    operation.kind.visit_storage_uses_with_arguments(
                        needs_argument_storage,
                        |storage, _| {
                            if op_error.is_some() {
                                return;
                            }
                            match storage {
                                terminal_psi::StructuralStorageUse::Place(place) => {
                                    let Some(root) = place_type_fast(place) else {
                                        op_error = Some(format!(
                                            "native storage demand for {:?}: storage operand {place:?} has no declared carrier",
                                            operation.id
                                        ));
                                        return;
                                    };
                                    if include_root(place) {
                                        roots.push(root);
                                    }
                                    return;
                                }
                                terminal_psi::StructuralStorageUse::Type(structural_type) => {
                                    roots.push(structural_type);
                                    return;
                                }
                                terminal_psi::StructuralStorageUse::Projection(projection)
                                    if projection.path.is_empty() =>
                                {
                                    let Some(root) = place_type_fast(projection.root) else {
                                        op_error = Some(format!(
                                            "native storage demand for {:?}: storage operand {:?} has no declared carrier",
                                            operation.id, projection.root
                                        ));
                                        return;
                                    };
                                    if include_root(projection.root) {
                                        roots.push(root);
                                    }
                                    return;
                                }
                                terminal_psi::StructuralStorageUse::Projection(_)
                                | terminal_psi::StructuralStorageUse::Canonical { .. }
                                | terminal_psi::StructuralStorageUse::ObservedField { .. }
                                | terminal_psi::StructuralStorageUse::Element { .. } => {}
                            }
                            let storage = if let terminal_psi::OperationKind::CallMachine {
                                structural_arguments,
                                ..
                            } = &operation.kind
                                && matches!(
                                    storage,
                                    terminal_psi::StructuralStorageUse::Projection(projection)
                                        if matches!(
                                            projection.path.last(),
                                            Some(terminal_psi::StructuralPathSegment::Referent)
                                        )
                                ) {
                                match get_package_sites() {
                                    Ok(sites) => {
                                        call_argument_storage(storage, structural_arguments, |index| {
                                            sites
                                                .borrowed_argument(machine.id, operation.id, index)
                                                .is_some()
                                        })
                                    }
                                    Err(err) => {
                                        op_error = Some(err);
                                        return;
                                    }
                                }
                            } else {
                                storage
                            };
                            if let Err(reason) = terminal_semantics::storage_operand_dependencies(
                                machine,
                                &sorted_declarations,
                                storage,
                                &mut roots,
                                include_root,
                            ) {
                                op_error = Some(format!(
                                    "native storage demand for {:?}: {reason}",
                                    operation.id
                                ));
                            }
                        },
                    );
                    if let Some(error) = op_error {
                        return Err(error);
                    }
                }
                for projection in block
                    .terminator
                    .storage_uses_with_arguments(needs_argument_storage)
                {
                    if projection.path.is_empty() {
                        let Some(root) = place_type_fast(projection.root) else {
                            return Err(format!(
                                "native terminator storage demand for {:?}: storage operand {:?} has no declared carrier",
                                machine.id, projection.root
                            ));
                        };
                        if include_root(projection.root) {
                            roots.push(root);
                        }
                        continue;
                    }
                    terminal_semantics::storage_operand_dependencies(
                        machine,
                        &sorted_declarations,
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
        if root_ids.len() > 1 {
            if !root_ids.is_sorted() {
                root_ids.sort_unstable();
            }
            root_ids.dedup();
        }
        let witnesses = module.execution.packages.abstract_witnesses();
        let required =
            calling_conventions::terminal_layout::StructuralLayouts::with_storage_inputs(
                sorted_declarations
                    .into_iter()
                    .map(|(_, declaration)| declaration),
                calling_conventions::terminal_layout::StorageLayoutInputs {
                    owned_sequences: self.owned_sequence_bounds,
                    package_witnesses: &witnesses,
                    execution_owners: self.execution_owners,
                    ..Default::default()
                },
            )
            .map_err(|error| format!("native storage declarations: {error:?}"))?
            .required_scalar_extents(root_ids)
            .map_err(|error| {
                storage_extent_error(error, &module.identities, &module.types.structural_types)
            })?;
        demanded.extend(required);
        Ok(())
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
