// Enforces nominal quotient opacity across every operation and terminator in a module.

use super::*;
use crate::descriptor_lifetimes::StructuralTypeIndex;
use arena::{IdSet, IdTable};
use semantic_vocabulary::OperationId;

enum MachineBindingTypes {
    Dense(IdTable<PlaceId, Option<StructuralTypeId>>), // Used when `PlaceId`s fit within `2 * len.max(16)`.
    Sparse(Vec<(PlaceId, StructuralTypeId)>), // Sorted fallback for gapped `PlaceId`s, queried by binary search.
}

impl MachineBindingTypes {
    /// Precomputes `quotient_place_type(machine, place)` once per machine in O(P + O)
    /// while preserving exact first-wins precedence: structural parameters (machine then
    /// block) take priority over operation-produced `structural_places`.
    fn new(machine: &TerminalMachine) -> Self {
        let mut op_ids = IdSet::<OperationId>::new();
        for operation in machine.operations() {
            op_ids.insert(operation.id);
        }
        let mut seen = IdSet::<PlaceId>::new();
        let mut entries = Vec::with_capacity(
            machine.structural_parameters.len() + machine.structural_places.len(),
        );
        for parameter in machine
            .structural_parameters
            .iter()
            .chain(machine.block_structural_parameters())
        {
            if seen.insert(parameter.place) {
                entries.push((parameter.place, parameter.structural_type));
            }
        }
        for place in &machine.structural_places {
            if let Some((producer, ty)) = place.kind.as_operation_result()
                && op_ids.contains(producer)
                && seen.insert(place.id)
            {
                entries.push((place.id, ty));
            }
        }
        let max_entries = entries.len().saturating_mul(2).max(16);
        if let Ok(table) = IdTable::from_rows_with_gaps(
            entries.iter().map(|&(place, ty)| (place, Some(ty))),
            max_entries,
        ) {
            return Self::Dense(table);
        }
        if entries.len() > 1 && !entries.is_sorted_by_key(|&(place, _)| place) {
            entries.sort_unstable_by_key(|&(place, _)| place);
        }
        Self::Sparse(entries)
    }

    fn get(&self, place: PlaceId) -> Option<StructuralTypeId> {
        match self {
            Self::Dense(table) => table.get(place).copied().flatten(),
            Self::Sparse(entries) => entries
                .binary_search_by_key(&place, |&(key, _)| key)
                .ok()
                .map(|entry_index| entries[entry_index].1),
        }
    }
}

fn quotient_path_tip(
    types: &StructuralTypeIndex<'_>,
    opaque_types: &IdSet<StructuralTypeId>,
    type_id: StructuralTypeId,
    path: &[terminal_psi::StructuralPathSegment],
) -> Result<Option<StructuralTypeId>, &'static str> {
    use terminal_psi::{StructuralPathSegment as P, StructuralTypeShape as S};
    let (path, window) = match path.split_last() {
        Some((P::FixedRange { .. }, prefix)) => (prefix, true),
        _ => (path, false),
    };
    let tip = crate::structural::primitive_place::projection_tip_with_policy(
        types,
        type_id,
        path,
        |source, segment| {
            !source.is_some_and(|id| opaque_types.contains(id))
                && match segment {
                    P::RepresentationView {
                        structural_type, ..
                    } => {
                        !source.is_some_and(|source| contains_quotient_storage(types, source))
                            && !contains_quotient_storage(types, *structural_type)
                    }
                    P::AllElements
                    | P::Case(_)
                    | P::Field(_)
                    | P::FixedIndex(_)
                    | P::FixedRange { .. }
                    | P::RuntimeIndex { .. }
                    | P::Referent => true,
                }
        },
    )
    .ok_or("structural projection is malformed or crosses an opaque quotient")?;
    if window {
        let selected = tip
            .and_then(|id| types.find(id))
            .ok_or("quotient window has no declared backing")?;
        if opaque_types.contains(selected.id) || !matches!(selected.shape, S::FixedArray { .. }) {
            return Err("quotient window does not select ordinary array backing");
        }
    }
    Ok(tip)
}

fn contains_quotient_storage(types: &StructuralTypeIndex<'_>, root: StructuralTypeId) -> bool {
    use terminal_psi::{StructuralFieldType as F, StructuralTypeShape as S};
    let push_children =
        |pending: &mut Vec<StructuralTypeId>,
         fields: &[terminal_psi::StructuralFieldDeclaration]| {
            for field in fields {
                if !field.relevance.is_erased()
                    && let F::Structural(child) = field.field_type
                {
                    pending.push(child);
                }
            }
        };
    let mut pending = vec![root];
    let mut seen = IdSet::<StructuralTypeId>::new();
    while let Some(id) = pending.pop() {
        if !seen.insert(id) {
            continue;
        }
        // Fail closed on missing declarations or unspecialized type parameters so a
        // representation view cannot bypass opacity on unknown storage.
        let Some(declaration) = types.find(id) else {
            return true;
        };
        if declaration.quotient_carrier.is_some() {
            return true;
        }
        match &declaration.shape {
            S::TypeParameter => return true,
            S::Record { fields, .. } => push_children(&mut pending, fields),
            S::Sum { cases } => {
                for case in cases {
                    push_children(&mut pending, &case.fields);
                }
            }
            S::Mixed { fields, cases } | S::TargetSum { fields, cases, .. } => {
                push_children(&mut pending, fields);
                for case in cases {
                    push_children(&mut pending, &case.fields);
                }
            }
            S::FixedArray { element, .. } => pending.push(*element),
            S::Reference { .. }
            | S::ElementView { .. }
            | S::ByteSequence(_)
            | S::PrimitiveScalar(_) => {}
            S::AtomicCell(_) | S::Opaque | S::BorrowingOpaque { .. } => {}
        }
    }
    false
}

pub(crate) fn validate_quotient_opacity(module: &TerminalModule) -> Result<(), &'static str> {
    if module.types.quotients.representations.is_empty() {
        return Ok(());
    }
    let types = StructuralTypeIndex::new(&module.types.structural_types);
    let mut opaque_types = IdSet::<StructuralTypeId>::new();
    for value_type in &module.types.structural_types {
        if value_type.quotient_carrier.is_some() {
            opaque_types.insert(value_type.id);
        }
    }
    let mut quotient_rep_ids = IdSet::<StructuralTypeId>::new();
    for row in &module.types.quotients.representations {
        quotient_rep_ids.insert(row.quotient);
    }
    for machine in &module.machines {
        let binding_types = MachineBindingTypes::new(machine);
        for operation in machine.operations() {
            if let Some(result) = operation.result.structural()
                && opaque_types.contains(result.structural_type)
            {
                let transport = matches!(
                    &operation.kind,
                    OperationKind::StructuralLeafCopy { .. }
                        | OperationKind::MoveStructuralValue { .. }
                        | OperationKind::StructuralCaseLeafCopy { .. }
                        | OperationKind::CallStructural { .. }
                        | OperationKind::CallStructuralWithScalarArguments { .. }
                );
                if !transport {
                    return Err("only licensed minting or whole transport can produce a quotient");
                }
            }
            if let OperationKind::StructuralLeafCopy { source, path } = &operation.kind {
                let root = binding_types
                    .get(*source)
                    .ok_or("quotient copy source is absent")?;
                let tip = quotient_path_tip(&types, &opaque_types, root, path)?;
                let result = operation
                    .result
                    .structural()
                    .ok_or("quotient copy result is absent")?;
                if tip != Some(result.structural_type)
                    && (tip.is_some_and(|id| opaque_types.contains(id))
                        || opaque_types.contains(result.structural_type))
                    && quotient_copy_adaptation(module, machine, operation).is_none()
                {
                    return Err("unlicensed nominal quotient copy");
                }
            }
            if let OperationKind::MoveStructuralValue { source } = &operation.kind {
                let root = binding_types
                    .get(source.place)
                    .ok_or("quotient move source is absent")?;
                let tip = quotient_path_tip(&types, &opaque_types, root, &source.path)?;
                if operation
                    .result
                    .structural()
                    .map(|result| result.structural_type)
                    != tip
                {
                    return Err("owned transfer cannot change nominal quotient identity");
                }
            }
            if let OperationKind::StructuralCaseLeafCopy { source, path } = &operation.kind {
                let root = binding_types
                    .get(*source)
                    .ok_or("quotient case-copy source is absent")?;
                let path = crate::canonical_structural_storage_path(&types, root, path)
                    .ok_or("quotient case-copy path is absent")?;
                quotient_path_tip(&types, &opaque_types, root, &path)?;
            }

            let projection_transport = matches!(
                &operation.kind,
                OperationKind::StructuralLeafCopy { .. }
                    | OperationKind::MoveStructuralValue { .. }
                    | OperationKind::EstablishRecord { .. }
                    | OperationKind::EstablishStructuralCase { .. }
                    | OperationKind::EstablishStructuralArray { .. }
                    | OperationKind::CallStructuralScalar { .. }
                    | OperationKind::CallStructural { .. }
                    | OperationKind::CallStructuralWithScalarArguments { .. }
                    | OperationKind::CallUnit { .. }
            );
            for projection in operation.kind.structural_projections() {
                let root = binding_types
                    .get(projection.root)
                    .ok_or("quotient projection has no declared source")?;
                let tip = quotient_path_tip(&types, &opaque_types, root, projection.path)?;
                if !projection_transport && tip.is_some_and(|id| quotient_rep_ids.contains(id)) {
                    return Err("operation observes an opaque quotient value");
                }
            }
        }
        let body =
            crate::module_analyses::body_cursor::MachineBodyRef::from_machine_in(module, machine);
        for block_slot in 0..body.len() {
            if let Some((_, term_row)) = body.slab_term_row(block_slot)
                && term_row.term_tag()
                    != Some(terminal_psi::machines::body_slab::TermTag::StructuralCase)
            {
                continue;
            }
            if let terminal_psi::Terminator::StructuralCase { source, path, .. } =
                &*body.terminator_at(block_slot)
            {
                let root = binding_types
                    .get(*source)
                    .ok_or("quotient case source is absent")?;
                let tip = quotient_path_tip(&types, &opaque_types, root, path)?;
                if tip.is_some_and(|id| opaque_types.contains(id)) {
                    return Err("case terminator observes an opaque quotient");
                }
            }
        }
    }
    Ok(())
}
