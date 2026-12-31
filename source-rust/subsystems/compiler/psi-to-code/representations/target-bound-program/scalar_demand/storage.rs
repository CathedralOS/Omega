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
        // Fast O(1) projection walker over `dense_declarations` for the common
        // `Field`/`FixedIndex`/`RuntimeIndex`/`Case`/`Referent` paths. Returns
        // `Some(tip)` on complete resolution (`Some(id)` for a declared tip,
        // `None` for a scalar/byte tip) and `None` to fall back to the general
        // `storage_operand_dependencies` checker without side effects.
        let walk_projection_fast =
            |root_id: semantic_vocabulary::StructuralTypeId,
             path: &[terminal_psi::StructuralPathSegment],
             include_root: bool,
             roots: &mut UniqueTypeCollector<'_, Vec<semantic_vocabulary::StructuralTypeId>>|
             -> Option<Option<semantic_vocabulary::StructuralTypeId>> {
                let path = match path.split_last() {
                    Some((terminal_psi::StructuralPathSegment::FixedRange { .. }, backing)) => {
                        backing
                    }
                    _ => path,
                };
                if path.len() >= 15 {
                    return None;
                }
                let mut pending = [root_id; 16];
                let mut pending_len = 0usize;
                let mut current = root_id;
                let mut payload_fields: Option<&[terminal_psi::StructuralFieldDeclaration]> = None;
                let mut at_leaf = false;
                for (ordinal, segment) in path.iter().enumerate() {
                    if at_leaf {
                        return None;
                    }
                    if include_root || ordinal > 0 {
                        pending[pending_len] = current;
                        pending_len += 1;
                    }
                    let declaration = lookup_declaration(current)?;
                    match segment {
                        terminal_psi::StructuralPathSegment::Case(case) => {
                            if payload_fields.is_some() {
                                return None;
                            }
                            let cases = declaration.shape.sum_cases()?;
                            let mut matched = None;
                            for candidate in cases {
                                if candidate.id == *case {
                                    if matched.is_some() {
                                        return None;
                                    }
                                    matched = Some(candidate);
                                }
                            }
                            payload_fields = Some(matched?.fields.as_slice());
                        }
                        terminal_psi::StructuralPathSegment::Referent => {
                            if payload_fields.is_some() {
                                return None;
                            }
                            let StructuralTypeShape::Reference { referent, .. } =
                                &declaration.shape
                            else {
                                return None;
                            };
                            current = *referent;
                        }
                        terminal_psi::StructuralPathSegment::Field(identity) => {
                            let fields = match payload_fields.take() {
                                Some(fields) => fields,
                                None => match &declaration.shape {
                                    terminal_psi::record_or_mixed_shape_pattern!(fields) => {
                                        fields.as_slice()
                                    }
                                    StructuralTypeShape::Opaque
                                    | StructuralTypeShape::BorrowingOpaque { .. }
                                    | StructuralTypeShape::PrimitiveScalar(_)
                                    | StructuralTypeShape::FixedArray { .. }
                                    | StructuralTypeShape::Sum { .. }
                                    | StructuralTypeShape::ByteSequence(_)
                                    | StructuralTypeShape::ElementView { .. }
                                    | StructuralTypeShape::Reference { .. }
                                    | StructuralTypeShape::AtomicCell(_)
                                    | StructuralTypeShape::TypeParameter => return None,
                                },
                            };
                            let field = terminal_psi::live_field(fields, *identity)?;
                            match &field.field_type {
                                terminal_psi::StructuralFieldType::Structural(child) => {
                                    current = *child;
                                }
                                terminal_psi::StructuralFieldType::Scalar(_)
                                | terminal_psi::StructuralFieldType::BoundedInteger(_)
                                | terminal_psi::StructuralFieldType::RefinedScalar(_)
                                | terminal_psi::StructuralFieldType::IeeeFloat(_) => {
                                    at_leaf = true;
                                }
                                terminal_psi::StructuralFieldType::ByteSequence(_)
                                | terminal_psi::StructuralFieldType::PredicateByteSequence {
                                    ..
                                }
                                | terminal_psi::StructuralFieldType::Atomic(_)
                                | terminal_psi::StructuralFieldType::AtomicBoundedInteger(_) => {
                                    let carrier_id = field.inline_carrier?;
                                    let carrier_decl = lookup_declaration(carrier_id)?;
                                    terminal_semantics::inline_carrier_declaration(
                                        std::iter::once(carrier_decl),
                                        field,
                                    )?;
                                    current = carrier_id;
                                }
                                terminal_psi::StructuralFieldType::Erased { .. } => return None,
                            }
                        }
                        terminal_psi::StructuralPathSegment::FixedIndex(index) => {
                            if payload_fields.is_some() {
                                return None;
                            }
                            match &declaration.shape {
                                StructuralTypeShape::FixedArray { element, length } => {
                                    if matches!(
                                        length,
                                        terminal_psi::ArrayExtent::Parameter { .. }
                                            | terminal_psi::ArrayExtent::Application(_)
                                    ) || length.literal().is_some_and(|len| !(*index < len))
                                    {
                                        return None;
                                    }
                                    current = *element;
                                }
                                StructuralTypeShape::ElementView { element, .. } => {
                                    current = *element;
                                }
                                StructuralTypeShape::ByteSequence(carrier) => {
                                    let capacity = match carrier {
                                        terminal_psi::ByteSequenceCarrier::BoundedOwned {
                                            capacity,
                                        }
                                        | terminal_psi::ByteSequenceCarrier::BoundedView {
                                            capacity,
                                            ..
                                        } => Some(*capacity),
                                        terminal_psi::ByteSequenceCarrier::BorrowedView {
                                            ..
                                        } => None,
                                    };
                                    if capacity.is_some_and(|cap| *index >= cap) {
                                        return None;
                                    }
                                    at_leaf = true;
                                }
                                StructuralTypeShape::Opaque
                                | StructuralTypeShape::BorrowingOpaque { .. }
                                | StructuralTypeShape::PrimitiveScalar(_)
                                | StructuralTypeShape::Record { .. }
                                | StructuralTypeShape::Sum { .. }
                                | StructuralTypeShape::Mixed { .. }
                                | StructuralTypeShape::TargetSum { .. }
                                | StructuralTypeShape::Reference { .. }
                                | StructuralTypeShape::AtomicCell(_)
                                | StructuralTypeShape::TypeParameter => return None,
                            }
                        }
                        terminal_psi::StructuralPathSegment::RuntimeIndex { .. } => {
                            if payload_fields.is_some() {
                                return None;
                            }
                            match &declaration.shape {
                                StructuralTypeShape::FixedArray { element, .. }
                                | StructuralTypeShape::ElementView { element, .. } => {
                                    current = *element;
                                }
                                StructuralTypeShape::ByteSequence(_) => {
                                    at_leaf = true;
                                }
                                StructuralTypeShape::Opaque
                                | StructuralTypeShape::BorrowingOpaque { .. }
                                | StructuralTypeShape::PrimitiveScalar(_)
                                | StructuralTypeShape::Record { .. }
                                | StructuralTypeShape::Sum { .. }
                                | StructuralTypeShape::Mixed { .. }
                                | StructuralTypeShape::TargetSum { .. }
                                | StructuralTypeShape::Reference { .. }
                                | StructuralTypeShape::AtomicCell(_)
                                | StructuralTypeShape::TypeParameter => return None,
                            }
                        }
                        terminal_psi::StructuralPathSegment::AllElements
                        | terminal_psi::StructuralPathSegment::FixedRange { .. }
                        | terminal_psi::StructuralPathSegment::RepresentationView { .. } => {
                            return None;
                        }
                    }
                }
                let tip = if at_leaf {
                    None
                } else {
                    lookup_declaration(current)?;
                    if include_root || !path.is_empty() {
                        pending[pending_len] = current;
                        pending_len += 1;
                    }
                    Some(current)
                };
                for &id in &pending[..pending_len] {
                    roots.push(id);
                }
                Some(tip)
            };
        let walk_canonical_fast =
            |root_id: semantic_vocabulary::StructuralTypeId,
             path: &[semantic_vocabulary::CanonicalStructuralPathSegment],
             include_root: bool,
             roots: &mut UniqueTypeCollector<'_, Vec<semantic_vocabulary::StructuralTypeId>>|
             -> bool {
                if path.len() >= 15 {
                    return false;
                }
                let mut pending = [root_id; 16];
                let mut pending_len = 0usize;
                let mut current = root_id;
                let mut payload_fields: Option<&[terminal_psi::StructuralFieldDeclaration]> = None;
                for (ordinal, segment) in path.iter().enumerate() {
                    if include_root || ordinal > 0 {
                        pending[pending_len] = current;
                        pending_len += 1;
                    }
                    let Some(declaration) = lookup_declaration(current) else {
                        return false;
                    };
                    match segment {
                        semantic_vocabulary::CanonicalStructuralPathSegment::Case(case) => {
                            if payload_fields.is_some() {
                                return false;
                            }
                            let Some(cases) = declaration.shape.sum_cases() else {
                                return false;
                            };
                            let mut matched = None;
                            for candidate in cases {
                                if candidate.id == *case {
                                    if matched.is_some() {
                                        return false;
                                    }
                                    matched = Some(candidate);
                                }
                            }
                            let Some(selected) = matched else {
                                return false;
                            };
                            payload_fields = Some(selected.fields.as_slice());
                        }
                        semantic_vocabulary::CanonicalStructuralPathSegment::Field(field_id) => {
                            let fields = match payload_fields.take() {
                                Some(fields) => fields,
                                None => match &declaration.shape {
                                    terminal_psi::record_or_mixed_shape_pattern!(fields) => {
                                        fields.as_slice()
                                    }
                                    StructuralTypeShape::Opaque
                                    | StructuralTypeShape::BorrowingOpaque { .. }
                                    | StructuralTypeShape::PrimitiveScalar(_)
                                    | StructuralTypeShape::FixedArray { .. }
                                    | StructuralTypeShape::Sum { .. }
                                    | StructuralTypeShape::ByteSequence(_)
                                    | StructuralTypeShape::ElementView { .. }
                                    | StructuralTypeShape::Reference { .. }
                                    | StructuralTypeShape::AtomicCell(_)
                                    | StructuralTypeShape::TypeParameter => return false,
                                },
                            };
                            let mut matched = None;
                            for candidate in fields {
                                if candidate.id == *field_id {
                                    if matched.is_some() {
                                        return false;
                                    }
                                    matched = Some(candidate);
                                }
                            }
                            let Some(field) = matched else {
                                return false;
                            };
                            if field.relevance.is_erased() {
                                return false;
                            }
                            match &field.field_type {
                                terminal_psi::StructuralFieldType::Structural(child) => {
                                    current = *child;
                                }
                                terminal_psi::StructuralFieldType::Scalar(_)
                                | terminal_psi::StructuralFieldType::BoundedInteger(_)
                                | terminal_psi::StructuralFieldType::RefinedScalar(_)
                                | terminal_psi::StructuralFieldType::IeeeFloat(_)
                                | terminal_psi::StructuralFieldType::ByteSequence(_)
                                | terminal_psi::StructuralFieldType::PredicateByteSequence {
                                    ..
                                }
                                | terminal_psi::StructuralFieldType::Atomic(_)
                                | terminal_psi::StructuralFieldType::AtomicBoundedInteger(_)
                                | terminal_psi::StructuralFieldType::Erased { .. } => return false,
                            }
                        }
                        semantic_vocabulary::CanonicalStructuralPathSegment::Referent => {
                            if payload_fields.is_some() {
                                return false;
                            }
                            let StructuralTypeShape::Reference { referent, .. } =
                                &declaration.shape
                            else {
                                return false;
                            };
                            current = *referent;
                        }
                        semantic_vocabulary::CanonicalStructuralPathSegment::FixedIndex(index) => {
                            if payload_fields.is_some() {
                                return false;
                            }
                            match &declaration.shape {
                                StructuralTypeShape::FixedArray { element, length } => {
                                    if !length.literal().is_some_and(|len| *index < len) {
                                        return false;
                                    }
                                    current = *element;
                                }
                                StructuralTypeShape::Opaque
                                | StructuralTypeShape::BorrowingOpaque { .. }
                                | StructuralTypeShape::PrimitiveScalar(_)
                                | StructuralTypeShape::Record { .. }
                                | StructuralTypeShape::Sum { .. }
                                | StructuralTypeShape::Mixed { .. }
                                | StructuralTypeShape::TargetSum { .. }
                                | StructuralTypeShape::ByteSequence(_)
                                | StructuralTypeShape::ElementView { .. }
                                | StructuralTypeShape::Reference { .. }
                                | StructuralTypeShape::AtomicCell(_)
                                | StructuralTypeShape::TypeParameter => return false,
                            }
                        }
                    }
                }
                if payload_fields.is_some() || lookup_declaration(current).is_none() {
                    return false;
                }
                if include_root || !path.is_empty() {
                    pending[pending_len] = current;
                    pending_len += 1;
                }
                for &id in &pending[..pending_len] {
                    roots.push(id);
                }
                true
            };
        // Opaque borrows transport an address and direct slices transport a
        // descriptor. Neither requires inline storage for the formal.
        let parameter_storage = |formal: &terminal_psi::StructuralParameterDeclaration| {
            let fixed_transport = lookup_declaration(formal.structural_type).is_some_and(|ty| {
                transports_borrow_without_inline_storage(&ty.shape, formal.access)
            });
            (!fixed_transport).then_some(formal.structural_type)
        };
        let package_sites: std::sync::OnceLock<
            Result<terminal_semantics::packages::CheckedPackageSites, String>,
        > = std::sync::OnceLock::new();
        let get_package_sites =
            || -> Result<&terminal_semantics::packages::CheckedPackageSites, String> {
                package_sites
                    .get_or_init(|| {
                        terminal_semantics::packages::check_package_sites(module)
                            .map_err(str::to_owned)
                    })
                    .as_ref()
                    .map_err(Clone::clone)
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
        let reached_machines: Vec<(usize, &terminal_psi::TerminalMachine)> = module
            .machines
            .iter()
            .enumerate()
            .filter(|(_, machine)| self.contains_machine(machine.id))
            .collect();
        let scan_chunk = |chunk: &[(usize, &terminal_psi::TerminalMachine)]| -> Result<
            (
                Vec<semantic_vocabulary::StructuralTypeId>,
                Vec<semantic_vocabulary::ScalarApplicationId>,
            ),
            String,
        > {
            let mut local_root_ids = Vec::new();
            let mut local_demanded = Vec::new();
            let mut local_seen_types = vec![false; max_type_id + 1];
            let mut roots = UniqueTypeCollector {
                roots: &mut local_root_ids,
                seen: &mut local_seen_types,
            };
            let mut dense_place_types: Vec<Option<semantic_vocabulary::StructuralTypeId>> =
                Vec::new();
            let mut dense_param_fixed_transport: Vec<bool> = Vec::new();
            let mut dense_place_dirty: Vec<usize> = Vec::new();
            let mut borrowed_slices: Vec<semantic_vocabulary::PlaceId> = Vec::new();
            for &(machine_slot, machine) in chunk {
                let slab_body = module.machine_body(machine_slot);
                let materialized_blocks =
                    slab_body.map(|(slab, span)| slab.materialize_blocks(span));
                let machine_blocks: &[terminal_psi::Block] =
                    materialized_blocks.as_deref().unwrap_or(&machine.blocks);
                for slot in dense_place_dirty.drain(..) {
                    dense_place_types[slot] = None;
                    dense_param_fixed_transport[slot] = false;
                }
                borrowed_slices.clear();
                let mut max_place_id = 0usize;
                for place in &machine.structural_places {
                    let raw = place.id.get() as usize;
                    if raw <= 65_536 && raw > max_place_id {
                        max_place_id = raw;
                    }
                }
                for formal in machine.structural_parameters.iter().chain(
                    machine_blocks
                        .iter()
                        .flat_map(|block| block.structural_parameters.iter()),
                ) {
                    let raw = formal.place.get() as usize;
                    if raw <= 65_536 && raw > max_place_id {
                        max_place_id = raw;
                    }
                }
                if max_place_id >= dense_place_types.len() {
                    dense_place_types.resize(max_place_id + 1, None);
                    dense_param_fixed_transport.resize(max_place_id + 1, false);
                }
                for place in &machine.structural_places {
                    let ty =
                        if matches!(place.kind, semantic_vocabulary::StructuralPlaceKind::Result) {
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
                            if dense_place_types[raw].is_none() {
                                dense_place_dirty.push(raw);
                            }
                            dense_place_types[raw] = Some(ty);
                        }
                        if !matches!(place.kind, semantic_vocabulary::StructuralPlaceKind::Result) {
                            roots.push(ty);
                        }
                    }
                }
                for formal in machine.structural_parameters.iter().chain(
                    machine_blocks
                        .iter()
                        .flat_map(|block| block.structural_parameters.iter()),
                ) {
                    let needs_inline = parameter_storage(formal).is_some();
                    if needs_inline {
                        roots.push(formal.structural_type);
                    }
                    let raw = formal.place.get() as usize;
                    if raw < dense_place_types.len() {
                        if dense_place_types[raw].is_none() {
                            dense_place_dirty.push(raw);
                        }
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
                        machine.structural_place_type(place).or_else(|| {
                            machine_blocks
                                .iter()
                                .flat_map(|block| block.structural_parameters.iter())
                                .find(|formal| formal.place == place)
                                .map(|formal| formal.structural_type)
                        })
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
                for block in machine_blocks {
                    for operation in &block.operations {
                        if let terminal_psi::OperationKind::ReadScalarApplication { application } =
                            operation.kind
                        {
                            local_demanded.push(application);
                        }
                        if let Some(result) = operation.result.structural() {
                            roots.push(result.structural_type);
                        }
                        if !operation_has_storage_uses(&operation.kind) {
                            continue;
                        }
                        let mut op_error: Option<String> = None;
                        operation.kind.visit_storage_uses_with_arguments(
                            needs_argument_storage,
                            |storage, _| {
                                if op_error.is_some() {
                                    return;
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
                                        Ok(sites) => call_argument_storage(
                                            storage,
                                            structural_arguments,
                                            |index| {
                                                sites
                                                    .borrowed_argument(
                                                        machine.id,
                                                        operation.id,
                                                        index,
                                                    )
                                                    .is_some()
                                            },
                                        ),
                                        Err(err) => {
                                            op_error = Some(err);
                                            return;
                                        }
                                    }
                                } else {
                                    storage
                                };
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
                                    terminal_psi::StructuralStorageUse::Projection(projection) => {
                                        if let Some(root) = place_type_fast(projection.root) {
                                            if projection.path.is_empty() {
                                                if include_root(projection.root) {
                                                    roots.push(root);
                                                }
                                                return;
                                            }
                                            if walk_projection_fast(
                                                root,
                                                projection.path,
                                                include_root(projection.root),
                                                &mut roots,
                                            )
                                            .is_some()
                                            {
                                                return;
                                            }
                                        }
                                    }
                                    terminal_psi::StructuralStorageUse::Element {
                                        descriptor,
                                        path,
                                    } => {
                                        if let Some(root) = place_type_fast(descriptor.root)
                                            && let Some(Some(descriptor_type)) =
                                                walk_projection_fast(
                                                    root,
                                                    descriptor.path,
                                                    include_root(descriptor.root),
                                                    &mut roots,
                                                )
                                            && let Some(StructuralTypeShape::ElementView {
                                                element,
                                                ..
                                            }) = lookup_declaration(descriptor_type)
                                                .map(|row| &row.shape)
                                            && walk_projection_fast(*element, path, true, &mut roots)
                                                .is_some()
                                        {
                                            return;
                                        }
                                    }
                                    terminal_psi::StructuralStorageUse::ObservedField {
                                        root,
                                        path,
                                        ..
                                    } => {
                                        if let Some(carrier) = place_type_fast(root) {
                                            let observed = match lookup_declaration(carrier)
                                                .map(|row| &row.shape)
                                            {
                                                Some(StructuralTypeShape::Reference {
                                                    referent,
                                                    ..
                                                }) => *referent,
                                                _ => carrier,
                                            };
                                            if walk_canonical_fast(
                                                observed,
                                                path,
                                                observed != carrier || include_root(root),
                                                &mut roots,
                                            ) {
                                                if include_root(root) {
                                                    roots.push(carrier);
                                                }
                                                return;
                                            }
                                        }
                                    }
                                    terminal_psi::StructuralStorageUse::Canonical { root, path } => {
                                        if let Some(root_ty) = place_type_fast(root)
                                            && walk_canonical_fast(
                                                root_ty,
                                                path,
                                                include_root(root),
                                                &mut roots,
                                            )
                                        {
                                            return;
                                        }
                                    }
                                }
                                if let Err(reason) =
                                    terminal_semantics::storage_operand_dependencies(
                                        machine,
                                        &sorted_declarations,
                                        storage,
                                        &mut roots,
                                        include_root,
                                    )
                                {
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
                        if let Some(root) = place_type_fast(projection.root) {
                            if projection.path.is_empty() {
                                if include_root(projection.root) {
                                    roots.push(root);
                                }
                                continue;
                            }
                            if walk_projection_fast(
                                root,
                                projection.path,
                                include_root(projection.root),
                                &mut roots,
                            )
                            .is_some()
                            {
                                continue;
                            }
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
            Ok((local_root_ids, local_demanded))
        };
        let workers = worker_budget::current_workers().max(1);
        let mut root_ids = Vec::new();
        let mut seen_types = vec![false; max_type_id + 1];
        let mut roots = UniqueTypeCollector {
            roots: &mut root_ids,
            seen: &mut seen_types,
        };
        if workers <= 1 || reached_machines.len() < 32 {
            let (chunk_roots, chunk_demanded) = scan_chunk(&reached_machines)?;
            roots.extend(chunk_roots);
            demanded.extend(chunk_demanded);
        } else {
            use worker_budget::prelude::*;
            let chunk_size = reached_machines.len().div_ceil(workers).max(1);
            let parts = reached_machines
                .par_chunks(chunk_size)
                .map(scan_chunk)
                .collect_vec();
            for part in parts {
                let (chunk_roots, chunk_demanded) = part?;
                roots.extend(chunk_roots);
                demanded.extend(chunk_demanded);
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

#[inline]
fn operation_has_storage_uses(kind: &terminal_psi::OperationKind) -> bool {
    use terminal_psi::OperationKind;
    match kind {
        OperationKind::CpuSupports { .. }
        | OperationKind::ReadTaskRegister { .. }
        | OperationKind::ReadSegmentSelector { .. }
        | OperationKind::ReadScalarApplication { .. }
        | OperationKind::EstablishNativeCodeLayout { .. }
        | OperationKind::MachineAddress { .. }
        | OperationKind::EstablishZeroedStructural { .. }
        | OperationKind::EstablishStructuralLocal { .. }
        | OperationKind::EstablishPrimitiveLocal { .. }
        | OperationKind::EstablishByteSequenceLiteral { .. }
        | OperationKind::EstablishTrivialAffineLocal { .. }
        | OperationKind::EstablishScalarCase { .. }
        | OperationKind::EstablishScalarArray { .. }
        | OperationKind::Call { .. }
        | OperationKind::PortWrite { .. }
        | OperationKind::RegisterAccess { .. }
        | OperationKind::IntegerConstant { .. }
        | OperationKind::BooleanConstant { .. }
        | OperationKind::IeeeFloatConstant { .. }
        | OperationKind::FloatResultPolicy { .. }
        | OperationKind::IeeeFloatCompare { .. }
        | OperationKind::ScalarRepresentationView { .. }
        | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
        | OperationKind::BooleanNot { .. }
        | OperationKind::BooleanEqual { .. }
        | OperationKind::IntegerEqual { .. }
        | OperationKind::IntegerLessThan { .. }
        | OperationKind::IntegerLessOrEqual { .. }
        | OperationKind::IntegerBitwiseNot { .. }
        | OperationKind::IntegerBitOp { .. }
        | OperationKind::IntegerWiden { .. }
        | OperationKind::IntegerExactCast { .. }
        | OperationKind::IntegerBitwiseAnd { .. }
        | OperationKind::IntegerBitwiseOr { .. }
        | OperationKind::IntegerBitwiseXor { .. }
        | OperationKind::ExactIntegerShiftLeft { .. }
        | OperationKind::ExactIntegerShiftRight { .. }
        | OperationKind::WrappingIntegerShiftLeft { .. }
        | OperationKind::WrappingIntegerShiftRight { .. }
        | OperationKind::ExactIntegerAdd { .. }
        | OperationKind::WrappingIntegerAdd { .. }
        | OperationKind::SaturatingIntegerAdd { .. }
        | OperationKind::ExactIntegerSubtract { .. }
        | OperationKind::WrappingIntegerSubtract { .. }
        | OperationKind::SaturatingIntegerSubtract { .. }
        | OperationKind::ExactIntegerMultiply { .. }
        | OperationKind::WrappingIntegerMultiply { .. }
        | OperationKind::SaturatingIntegerMultiply { .. }
        | OperationKind::ExactIntegerDivide { .. }
        | OperationKind::ExactIntegerRemainder { .. }
        | OperationKind::WrappingIntegerDivide { .. }
        | OperationKind::WrappingIntegerRemainder { .. }
        | OperationKind::SaturatingIntegerDivide { .. }
        | OperationKind::SaturatingIntegerRemainder { .. }
        | OperationKind::TrappingInteger { .. }
        | OperationKind::ScalarSelect { .. }
        | OperationKind::ScalarClassify { .. }
        | OperationKind::ScalarDeclassify { .. }
        | OperationKind::ReclassifyStorage { .. }
        | OperationKind::AtomicFence { .. } => false,
        OperationKind::ActivateTaskRegister { .. }
        | OperationKind::ReloadSegmentDescriptors { .. }
        | OperationKind::PackedIntegerUnary { .. }
        | OperationKind::PackedIntegerBinary { .. }
        | OperationKind::PackedIntegerTernary { .. }
        | OperationKind::PackedFloatUnary { .. }
        | OperationKind::PackedFloatBinary { .. }
        | OperationKind::PackedFloatTernary { .. }
        | OperationKind::EstablishActivationClaim { .. }
        | OperationKind::BorrowAt { .. }
        | OperationKind::UpgradeMutability { .. }
        | OperationKind::StorageAddress { .. }
        | OperationKind::StorageAlignment { .. }
        | OperationKind::FixedArrayLength { .. }
        | OperationKind::GlobalDescriptorTable { .. }
        | OperationKind::FxState { .. }
        | OperationKind::EstablishAccessReference { .. }
        | OperationKind::EstablishReference { .. }
        | OperationKind::ReleaseReference { .. }
        | OperationKind::ReleaseActivationClaim { .. }
        | OperationKind::SplitActivationClaim { .. }
        | OperationKind::MergeActivationClaim { .. }
        | OperationKind::EstablishStructuralArray { .. }
        | OperationKind::PrimitiveScalarRead { .. }
        | OperationKind::StructuralByteSequenceFieldLength { .. }
        | OperationKind::StructuralByteSequenceFieldByteStore { .. }
        | OperationKind::WriteOnlyPrimitiveStore { .. }
        | OperationKind::ByteSequenceStore { .. }
        | OperationKind::StructuralByteSequenceFieldStore { .. }
        | OperationKind::StructuralByteViewFieldStore { .. }
        | OperationKind::StructuralByteSequenceFieldRead { .. }
        | OperationKind::StructuralScalarFieldStore { .. }
        | OperationKind::MoveStructuralField { .. }
        | OperationKind::StoreStructuralField { .. }
        | OperationKind::EstablishStructuralCase { .. }
        | OperationKind::StructuralCaseMembership { .. }
        | OperationKind::MoveStructuralValue { .. }
        | OperationKind::DecomposeStructuralValue { .. }
        | OperationKind::TransformContent { .. }
        | OperationKind::StructuralLeafCopy { .. }
        | OperationKind::StructuralCaseLeafCopy { .. }
        | OperationKind::EstablishByteSequenceConcatenation { .. }
        | OperationKind::ByteSequenceLength { .. }
        | OperationKind::ByteSequenceRead { .. }
        | OperationKind::ByteSequenceWrite { .. }
        | OperationKind::ByteSequenceSubslice { .. }
        | OperationKind::ByteSequencePredicate { .. }
        | OperationKind::ByteSequenceEqual { .. }
        | OperationKind::EstablishElementView { .. }
        | OperationKind::EstablishMutableElementView { .. }
        | OperationKind::ElementViewLength { .. }
        | OperationKind::ElementViewRead { .. }
        | OperationKind::ElementViewSubslice { .. }
        | OperationKind::ElementViewFixedArray { .. }
        | OperationKind::ElementViewWrite { .. }
        | OperationKind::EstablishRecord { .. }
        | OperationKind::SelectMachine { .. }
        | OperationKind::CallMachine { .. }
        | OperationKind::CallUnit { .. }
        | OperationKind::CallStructuralScalar { .. }
        | OperationKind::CallStructural { .. }
        | OperationKind::CallStructuralWithScalarArguments { .. }
        | OperationKind::BoundaryCall { .. }
        | OperationKind::ScalarStructuralField { .. }
        | OperationKind::AtomicAccess { .. } => true,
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
