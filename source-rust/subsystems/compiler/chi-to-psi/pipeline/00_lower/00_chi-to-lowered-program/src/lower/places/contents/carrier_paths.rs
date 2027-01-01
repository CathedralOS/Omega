// Structural type-tree queries, carrier path projection, and alias edge collection.

use super::*;

pub(super) fn find_type(
    types: &[StructuralTypeDeclaration],
    id: StructuralTypeId,
) -> Option<&StructuralTypeDeclaration> {
    if let Some(index) = usize::try_from(id.get() - 1).ok()
        && let Some(ty) = types.get(index)
        && ty.id == id
    {
        return Some(ty);
    }
    types
        .binary_search_by_key(&id, |ty| ty.id)
        .ok()
        .map(|position| &types[position])
}

/// Precomputes once per module whether each structural type (indexed by
/// `id.get() - 1` when dense) or any transitively nested field/case/element
/// declaration carries a non-empty `requires` clause.
pub(crate) fn compute_type_tree_has_requires(types: &[StructuralTypeDeclaration]) -> Vec<bool> {
    let dense = types
        .iter()
        .enumerate()
        .all(|(index, declaration)| declaration.id.get() == index as u64 + 1);
    if !dense {
        return Vec::new();
    }
    let count = types.len();
    let mut visit_state = vec![0u8; count];
    let mut has_requires = vec![false; count];
    enum Step {
        Visit(usize),
        Finish(usize, usize, usize),
    }
    let mut children_pool: Vec<usize> = Vec::new();
    let mut pending: Vec<Step> = Vec::new();
    for root in 0..count {
        if visit_state[root] == 2 {
            continue;
        }
        pending.clear();
        children_pool.clear();
        pending.push(Step::Visit(root));
        while let Some(step) = pending.pop() {
            match step {
                Step::Visit(slot) => {
                    match visit_state[slot] {
                        2 => continue,
                        1 => {
                            has_requires[slot] = true;
                            visit_state[slot] = 2;
                            continue;
                        }
                        _ => {}
                    }
                    let declaration = &types[slot];
                    if !declaration.requires.is_empty() {
                        has_requires[slot] = true;
                        visit_state[slot] = 2;
                        continue;
                    }
                    let children_start = children_pool.len();
                    let mut out_of_bounds = false;
                    let mut push_child = |nested: semantic_vocabulary::StructuralTypeId| {
                        let child_slot = usize::try_from(nested.get() - 1).unwrap_or(usize::MAX);
                        if child_slot < count {
                            children_pool.push(child_slot);
                        } else {
                            out_of_bounds = true;
                        }
                    };
                    match &declaration.shape {
                        StructuralTypeShape::Record { fields, .. } => {
                            for field in fields {
                                if !field.relevance.is_erased()
                                    && let StructuralFieldType::Structural(nested) =
                                        field.field_type
                                {
                                    push_child(nested);
                                }
                            }
                        }
                        StructuralTypeShape::Sum { cases } => {
                            for case in cases {
                                for field in &case.fields {
                                    if !field.relevance.is_erased()
                                        && let StructuralFieldType::Structural(nested) =
                                            field.field_type
                                    {
                                        push_child(nested);
                                    }
                                }
                            }
                        }
                        StructuralTypeShape::Mixed { fields, cases }
                        | StructuralTypeShape::TargetSum { fields, cases, .. } => {
                            for field in fields {
                                if !field.relevance.is_erased()
                                    && let StructuralFieldType::Structural(nested) =
                                        field.field_type
                                {
                                    push_child(nested);
                                }
                            }
                            for case in cases {
                                for field in &case.fields {
                                    if !field.relevance.is_erased()
                                        && let StructuralFieldType::Structural(nested) =
                                            field.field_type
                                    {
                                        push_child(nested);
                                    }
                                }
                            }
                        }
                        StructuralTypeShape::FixedArray { element, .. }
                        | StructuralTypeShape::ElementView { element, .. } => {
                            push_child(*element);
                        }
                        StructuralTypeShape::Reference { referent, .. } => {
                            push_child(*referent);
                        }
                        StructuralTypeShape::Opaque
                        | StructuralTypeShape::BorrowingOpaque { .. }
                        | StructuralTypeShape::PrimitiveScalar(_)
                        | StructuralTypeShape::ByteSequence(_)
                        | StructuralTypeShape::AtomicCell(_)
                        | StructuralTypeShape::TypeParameter => {}
                    }
                    let children_end = children_pool.len();
                    if out_of_bounds {
                        children_pool.truncate(children_start);
                        has_requires[slot] = true;
                        visit_state[slot] = 2;
                    } else if children_start == children_end {
                        visit_state[slot] = 2;
                    } else {
                        visit_state[slot] = 1;
                        pending.push(Step::Finish(slot, children_start, children_end));
                        pending.extend(
                            children_pool[children_start..children_end]
                                .iter()
                                .rev()
                                .copied()
                                .map(Step::Visit),
                        );
                    }
                }
                Step::Finish(slot, children_start, children_end) => {
                    if visit_state[slot] != 2 {
                        has_requires[slot] = children_pool[children_start..children_end]
                            .iter()
                            .any(|&child| has_requires[child]);
                        visit_state[slot] = 2;
                    }
                    children_pool.truncate(children_start);
                }
            }
        }
    }
    has_requires
}

pub(super) fn collect_roots_with_possible_defaults(
    machine: &TerminalMachine,
    types: &[StructuralTypeDeclaration],
    type_tree_has_requires: &[bool],
) -> Vec<bool> {
    let place_count = machine
        .structural_places
        .iter()
        .map(|place| place.id.get() as usize)
        .max()
        .unwrap_or(0);
    if type_tree_has_requires.len() != types.len() {
        return vec![true; place_count];
    }
    let mut may_default = vec![false; place_count];
    let mut mark_place = |place: PlaceId, structural_type: StructuralTypeId, has_quals: bool| {
        let slot = (place.get() - 1) as usize;
        if slot >= may_default.len() {
            may_default.resize(slot + 1, false);
        }
        if has_quals {
            may_default[slot] = true;
            return;
        }
        let type_slot = (structural_type.get() - 1) as usize;
        if type_tree_has_requires.get(type_slot) != Some(&false) {
            may_default[slot] = true;
        }
    };
    for parameter in &machine.structural_parameters {
        mark_place(
            parameter.place,
            parameter.structural_type,
            !parameter.qualifications.is_empty() || !parameter.projected_qualifications.is_empty(),
        );
    }
    for block in &machine.blocks {
        for parameter in &block.structural_parameters {
            mark_place(
                parameter.place,
                parameter.structural_type,
                !parameter.qualifications.is_empty()
                    || !parameter.projected_qualifications.is_empty(),
            );
        }
        for operation in &block.operations {
            if let Some(result) = operation.result.structural() {
                mark_place(
                    result.place,
                    result.structural_type,
                    !result.qualifications.is_empty()
                        || !result.projected_qualifications.is_empty(),
                );
            }
        }
    }
    if let Some(result) = machine.result.structural() {
        mark_place(
            result.place,
            result.structural_type,
            !result.qualifications.is_empty() || !result.projected_qualifications.is_empty(),
        );
    }
    may_default
}

pub(in crate::lower) fn segment_path_to_structural_carrier_into(
    types: &[StructuralTypeDeclaration],
    root_type: StructuralTypeId,
    segments: &[Segment],
    path: &mut Vec<StructuralPathSegment>,
) -> Option<StructuralTypeId> {
    path.clear();
    let mut current = root_type;
    let mut case_fields: Option<&[terminal_psi::StructuralFieldDeclaration]> = None;
    for &segment in segments {
        match segment {
            Segment::Field(field_id) => {
                let fields = match case_fields.take() {
                    Some(fields) => fields,
                    None => match &find_type(types, current)?.shape {
                        StructuralTypeShape::Record { fields, .. } => fields.as_slice(),
                        _ => return None,
                    },
                };
                let field = fields.iter().find(|candidate| {
                    candidate.id == field_id && !candidate.relevance.is_erased()
                })?;
                path.push(StructuralPathSegment::Field(field.identity));
                match field.field_type {
                    StructuralFieldType::Structural(nested) => current = nested,
                    _ => return None,
                }
            }
            Segment::Case(case_id) => {
                if case_fields.is_some() {
                    return None;
                }
                let StructuralTypeShape::Sum { cases } = &find_type(types, current)?.shape else {
                    return None;
                };
                let case = cases.iter().find(|candidate| candidate.id == case_id)?;
                path.push(StructuralPathSegment::Case(case_id));
                case_fields = Some(&case.fields);
            }
            Segment::FixedIndex(index) => {
                if case_fields.is_some() {
                    return None;
                }
                let element = match find_type(types, current)?.shape {
                    StructuralTypeShape::FixedArray { element, .. }
                    | StructuralTypeShape::ElementView { element, .. } => element,
                    _ => return None,
                };
                path.push(StructuralPathSegment::FixedIndex(index));
                current = element;
            }
            Segment::RuntimeIndex { .. } | Segment::AnyElement => {
                if case_fields.is_some() {
                    return None;
                }
                let element = match find_type(types, current)?.shape {
                    StructuralTypeShape::FixedArray { element, .. }
                    | StructuralTypeShape::ElementView { element, .. } => element,
                    _ => return None,
                };
                path.push(StructuralPathSegment::AllElements);
                current = element;
            }
            Segment::Referent
            | Segment::Extent
            | Segment::RepresentationView { .. }
            | Segment::FixedRange { .. }
            | Segment::UnknownContents => return None,
        }
    }
    if case_fields.is_some() {
        return None;
    }
    Some(current)
}

pub(super) fn segment_path_to_structural_carrier(
    types: &[StructuralTypeDeclaration],
    root_type: StructuralTypeId,
    segments: &[Segment],
) -> Option<(Vec<StructuralPathSegment>, StructuralTypeId)> {
    let mut path = Vec::with_capacity(segments.len());
    let mut current = root_type;
    let mut case_fields: Option<&[terminal_psi::StructuralFieldDeclaration]> = None;
    for &segment in segments {
        match segment {
            Segment::Field(field_id) => {
                let fields = match case_fields.take() {
                    Some(fields) => fields,
                    None => match &find_type(types, current)?.shape {
                        StructuralTypeShape::Record { fields, .. } => fields.as_slice(),
                        _ => return None,
                    },
                };
                let field = fields.iter().find(|candidate| {
                    candidate.id == field_id && !candidate.relevance.is_erased()
                })?;
                path.push(StructuralPathSegment::Field(field.identity));
                match field.field_type {
                    StructuralFieldType::Structural(nested) => current = nested,
                    _ => return None,
                }
            }
            Segment::Case(case_id) => {
                if case_fields.is_some() {
                    return None;
                }
                let StructuralTypeShape::Sum { cases } = &find_type(types, current)?.shape else {
                    return None;
                };
                let case = cases.iter().find(|candidate| candidate.id == case_id)?;
                path.push(StructuralPathSegment::Case(case_id));
                case_fields = Some(&case.fields);
            }
            Segment::FixedIndex(index) => {
                if case_fields.is_some() {
                    return None;
                }
                let element = match find_type(types, current)?.shape {
                    StructuralTypeShape::FixedArray { element, .. }
                    | StructuralTypeShape::ElementView { element, .. } => element,
                    _ => return None,
                };
                path.push(StructuralPathSegment::FixedIndex(index));
                current = element;
            }
            Segment::RuntimeIndex { .. } | Segment::AnyElement => {
                if case_fields.is_some() {
                    return None;
                }
                let element = match find_type(types, current)?.shape {
                    StructuralTypeShape::FixedArray { element, .. }
                    | StructuralTypeShape::ElementView { element, .. } => element,
                    _ => return None,
                };
                path.push(StructuralPathSegment::AllElements);
                current = element;
            }
            Segment::Referent
            | Segment::Extent
            | Segment::RepresentationView { .. }
            | Segment::FixedRange { .. }
            | Segment::UnknownContents => return None,
        }
    }
    if case_fields.is_some() {
        return None;
    }
    Some((path, current))
}

pub(crate) fn structural_path_to_segments(
    types: &[StructuralTypeDeclaration],
    root_type: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Option<Vec<Segment>> {
    let mut segments = Vec::with_capacity(path.len());
    let mut current = Some(root_type);
    let mut case_fields: Option<&[terminal_psi::StructuralFieldDeclaration]> = None;
    for step in path {
        match step {
            StructuralPathSegment::Field(identity) => {
                let fields = match case_fields.take() {
                    Some(fields) => fields,
                    None => match &find_type(types, current?)?.shape {
                        StructuralTypeShape::Record { fields, .. } => fields.as_slice(),
                        _ => return None,
                    },
                };
                let field = fields.iter().find(|candidate| {
                    candidate.identity == *identity && !candidate.relevance.is_erased()
                })?;
                segments.push(Segment::Field(field.id));
                current = match field.field_type {
                    StructuralFieldType::Structural(nested) => Some(nested),
                    _ => None,
                };
            }
            StructuralPathSegment::Case(case_id) => {
                if case_fields.is_some() {
                    return None;
                }
                let StructuralTypeShape::Sum { cases } = &find_type(types, current?)?.shape else {
                    return None;
                };
                let case = cases.iter().find(|candidate| candidate.id == *case_id)?;
                segments.push(Segment::Case(*case_id));
                case_fields = Some(&case.fields);
            }
            StructuralPathSegment::FixedIndex(index) => {
                if case_fields.is_some() {
                    return None;
                }
                let element = match find_type(types, current?)?.shape {
                    StructuralTypeShape::FixedArray { element, .. }
                    | StructuralTypeShape::ElementView { element, .. } => element,
                    _ => return None,
                };
                segments.push(Segment::FixedIndex(*index));
                current = Some(element);
            }
            StructuralPathSegment::RuntimeIndex { index, .. } => {
                if case_fields.is_some() {
                    return None;
                }
                let element = match find_type(types, current?)?.shape {
                    StructuralTypeShape::FixedArray { element, .. }
                    | StructuralTypeShape::ElementView { element, .. } => element,
                    _ => return None,
                };
                segments.push(Segment::RuntimeIndex { selector: *index });
                current = Some(element);
            }
            StructuralPathSegment::Referent => {
                if case_fields.is_some() {
                    return None;
                }
                let StructuralTypeShape::Reference { referent, .. } =
                    find_type(types, current?)?.shape
                else {
                    return None;
                };
                segments.push(Segment::Referent);
                current = Some(referent);
            }
            StructuralPathSegment::AllElements
            | StructuralPathSegment::FixedRange { .. }
            | StructuralPathSegment::RepresentationView { .. } => return None,
        }
    }
    Some(segments)
}

fn resolve_segment_path_type(
    types: &[StructuralTypeDeclaration],
    root_type: StructuralTypeId,
    segments: &[Segment],
) -> Option<StructuralTypeId> {
    let mut current = root_type;
    let mut case_fields: Option<&[terminal_psi::StructuralFieldDeclaration]> = None;
    for &segment in segments {
        match segment {
            Segment::Field(field_id) => {
                let fields = match case_fields.take() {
                    Some(fields) => fields,
                    None => find_type(types, current)?.shape.direct_fields()?,
                };
                let field = fields.iter().find(|candidate| candidate.id == field_id)?;
                match field.field_type {
                    StructuralFieldType::Structural(nested) => current = nested,
                    StructuralFieldType::Scalar(_)
                    | StructuralFieldType::BoundedInteger(_)
                    | StructuralFieldType::RefinedScalar(_)
                    | StructuralFieldType::IeeeFloat(_)
                    | StructuralFieldType::Atomic(_)
                    | StructuralFieldType::AtomicBoundedInteger(_)
                    | StructuralFieldType::ByteSequence(_)
                    | StructuralFieldType::PredicateByteSequence { .. }
                    | StructuralFieldType::Erased { .. } => return None,
                }
            }
            Segment::Case(case_id) => {
                if case_fields.is_some() {
                    return None;
                }
                let cases = find_type(types, current)?.shape.sum_cases()?;
                let case = cases.iter().find(|candidate| candidate.id == case_id)?;
                case_fields = Some(&case.fields);
            }
            Segment::FixedIndex(_) | Segment::RuntimeIndex { .. } | Segment::AnyElement => {
                if case_fields.is_some() {
                    return None;
                }
                current = match find_type(types, current)?.shape {
                    StructuralTypeShape::FixedArray { element, .. }
                    | StructuralTypeShape::ElementView { element, .. } => element,
                    StructuralTypeShape::Opaque
                    | StructuralTypeShape::BorrowingOpaque { .. }
                    | StructuralTypeShape::Reference { .. }
                    | StructuralTypeShape::PrimitiveScalar(_)
                    | StructuralTypeShape::ByteSequence(_)
                    | StructuralTypeShape::Record { .. }
                    | StructuralTypeShape::Sum { .. }
                    | StructuralTypeShape::Mixed { .. }
                    | StructuralTypeShape::TargetSum { .. }
                    | StructuralTypeShape::AtomicCell(_)
                    | StructuralTypeShape::TypeParameter => return None,
                };
            }
            Segment::Referent => {
                if case_fields.is_some() {
                    return None;
                }
                current = match find_type(types, current)?.shape {
                    StructuralTypeShape::Reference { referent, .. } => referent,
                    StructuralTypeShape::Opaque
                    | StructuralTypeShape::BorrowingOpaque { .. }
                    | StructuralTypeShape::PrimitiveScalar(_)
                    | StructuralTypeShape::ByteSequence(_)
                    | StructuralTypeShape::ElementView { .. }
                    | StructuralTypeShape::Record { .. }
                    | StructuralTypeShape::FixedArray { .. }
                    | StructuralTypeShape::Sum { .. }
                    | StructuralTypeShape::Mixed { .. }
                    | StructuralTypeShape::TargetSum { .. }
                    | StructuralTypeShape::AtomicCell(_)
                    | StructuralTypeShape::TypeParameter => return None,
                };
            }
            Segment::Extent
            | Segment::RepresentationView { .. }
            | Segment::FixedRange { .. }
            | Segment::UnknownContents => return None,
        }
    }
    if case_fields.is_some() {
        return None;
    }
    Some(current)
}

/// Translates a demanded path `tail` rooted at `source_type` into the matching
/// path rooted at `target_type` when an alias crosses distinct nominal
/// instantiations (for example, existential package construction or opening
/// where the same declared fields carry distinct `StructuralFieldId`s).
/// Fails closed (`false`) if any segment cannot be mapped soundly.
pub(super) fn translate_alias_tail(
    types: &[StructuralTypeDeclaration],
    source_type: StructuralTypeId,
    target_type: StructuralTypeId,
    tail: &[Segment],
    translated_tail: &mut Vec<Segment>,
) -> bool {
    translated_tail.clear();
    let mut current_source = Some(source_type);
    let mut current_target = Some(target_type);
    let mut case_fields: Option<(
        &[terminal_psi::StructuralFieldDeclaration],
        &[terminal_psi::StructuralFieldDeclaration],
    )> = None;
    for (segment_index, &segment) in tail.iter().enumerate() {
        if current_source.is_some() && current_source == current_target && case_fields.is_none() {
            translated_tail.extend_from_slice(&tail[segment_index..]);
            return true;
        }
        match segment {
            Segment::Field(source_field_id) => {
                let Some((source_fields, target_fields)) = (match case_fields.take() {
                    Some(fields_pair) => Some(fields_pair),
                    None => {
                        let Some(source_id) = current_source else {
                            return false;
                        };
                        let Some(target_id) = current_target else {
                            return false;
                        };
                        let Some(source_decl) = find_type(types, source_id) else {
                            return false;
                        };
                        let Some(target_decl) = find_type(types, target_id) else {
                            return false;
                        };
                        source_decl
                            .shape
                            .direct_fields()
                            .zip(target_decl.shape.direct_fields())
                    }
                }) else {
                    return false;
                };
                let Some(source_field) = source_fields
                    .iter()
                    .find(|candidate| candidate.id == source_field_id)
                else {
                    return false;
                };
                let Some(target_field) = target_fields.iter().find(|candidate| {
                    candidate.identity == source_field.identity
                        && candidate.relevance == source_field.relevance
                        && (source_field.declaration_identity.is_absent()
                            || candidate.declaration_identity == source_field.declaration_identity)
                }) else {
                    return false;
                };
                translated_tail.push(Segment::Field(target_field.id));
                match (&source_field.field_type, &target_field.field_type) {
                    (
                        StructuralFieldType::Structural(next_source),
                        StructuralFieldType::Structural(next_target),
                    ) => {
                        current_source = Some(*next_source);
                        current_target = Some(*next_target);
                    }
                    (
                        StructuralFieldType::Structural(_),
                        StructuralFieldType::Scalar(_)
                        | StructuralFieldType::BoundedInteger(_)
                        | StructuralFieldType::RefinedScalar(_)
                        | StructuralFieldType::IeeeFloat(_)
                        | StructuralFieldType::Atomic(_)
                        | StructuralFieldType::AtomicBoundedInteger(_)
                        | StructuralFieldType::ByteSequence(_)
                        | StructuralFieldType::PredicateByteSequence { .. }
                        | StructuralFieldType::Erased { .. },
                    )
                    | (
                        StructuralFieldType::Scalar(_)
                        | StructuralFieldType::BoundedInteger(_)
                        | StructuralFieldType::RefinedScalar(_)
                        | StructuralFieldType::IeeeFloat(_)
                        | StructuralFieldType::Atomic(_)
                        | StructuralFieldType::AtomicBoundedInteger(_)
                        | StructuralFieldType::ByteSequence(_)
                        | StructuralFieldType::PredicateByteSequence { .. }
                        | StructuralFieldType::Erased { .. },
                        StructuralFieldType::Structural(_),
                    ) => return false,
                    (
                        StructuralFieldType::Scalar(_)
                        | StructuralFieldType::BoundedInteger(_)
                        | StructuralFieldType::RefinedScalar(_)
                        | StructuralFieldType::IeeeFloat(_)
                        | StructuralFieldType::Atomic(_)
                        | StructuralFieldType::AtomicBoundedInteger(_)
                        | StructuralFieldType::ByteSequence(_)
                        | StructuralFieldType::PredicateByteSequence { .. }
                        | StructuralFieldType::Erased { .. },
                        StructuralFieldType::Scalar(_)
                        | StructuralFieldType::BoundedInteger(_)
                        | StructuralFieldType::RefinedScalar(_)
                        | StructuralFieldType::IeeeFloat(_)
                        | StructuralFieldType::Atomic(_)
                        | StructuralFieldType::AtomicBoundedInteger(_)
                        | StructuralFieldType::ByteSequence(_)
                        | StructuralFieldType::PredicateByteSequence { .. }
                        | StructuralFieldType::Erased { .. },
                    ) => {
                        current_source = None;
                        current_target = None;
                    }
                }
            }
            Segment::Case(source_case_id) => {
                if case_fields.is_some() {
                    return false;
                }
                let (Some(source_id), Some(target_id)) = (current_source, current_target) else {
                    return false;
                };
                let (Some(source_decl), Some(target_decl)) =
                    (find_type(types, source_id), find_type(types, target_id))
                else {
                    return false;
                };
                let (Some(source_cases), Some(target_cases)) =
                    (source_decl.shape.sum_cases(), target_decl.shape.sum_cases())
                else {
                    return false;
                };
                let Some(source_case) = source_cases
                    .iter()
                    .find(|candidate| candidate.id == source_case_id)
                else {
                    return false;
                };
                let Some(target_case) = target_cases.iter().find(|candidate| {
                    candidate.identity == source_case.identity
                        && (source_case.declaration_identity.is_absent()
                            || candidate.declaration_identity == source_case.declaration_identity)
                }) else {
                    return false;
                };
                translated_tail.push(Segment::Case(target_case.id));
                case_fields = Some((&source_case.fields, &target_case.fields));
            }
            Segment::FixedIndex(_) | Segment::RuntimeIndex { .. } | Segment::AnyElement => {
                if case_fields.is_some() {
                    return false;
                }
                let (Some(source_id), Some(target_id)) = (current_source, current_target) else {
                    return false;
                };
                let (Some(source_decl), Some(target_decl)) =
                    (find_type(types, source_id), find_type(types, target_id))
                else {
                    return false;
                };
                let indexed_element = |shape: &StructuralTypeShape| match shape {
                    StructuralTypeShape::FixedArray { element, .. }
                    | StructuralTypeShape::ElementView { element, .. } => Some(Some(*element)),
                    StructuralTypeShape::ByteSequence(_) => Some(None),
                    StructuralTypeShape::Opaque
                    | StructuralTypeShape::BorrowingOpaque { .. }
                    | StructuralTypeShape::Reference { .. }
                    | StructuralTypeShape::PrimitiveScalar(_)
                    | StructuralTypeShape::Record { .. }
                    | StructuralTypeShape::Sum { .. }
                    | StructuralTypeShape::Mixed { .. }
                    | StructuralTypeShape::TargetSum { .. }
                    | StructuralTypeShape::AtomicCell(_)
                    | StructuralTypeShape::TypeParameter => None,
                };
                match (
                    indexed_element(&source_decl.shape),
                    indexed_element(&target_decl.shape),
                ) {
                    (Some(Some(next_source)), Some(Some(next_target))) => {
                        translated_tail.push(segment);
                        current_source = Some(next_source);
                        current_target = Some(next_target);
                    }
                    (Some(None), Some(None)) => {
                        translated_tail.push(segment);
                        current_source = None;
                        current_target = None;
                    }
                    (Some(Some(_)), Some(None))
                    | (Some(None), Some(Some(_)))
                    | (None, _)
                    | (_, None) => return false,
                }
            }
            Segment::Referent => {
                if case_fields.is_some() {
                    return false;
                }
                let (Some(source_id), Some(target_id)) = (current_source, current_target) else {
                    return false;
                };
                let (Some(source_decl), Some(target_decl)) =
                    (find_type(types, source_id), find_type(types, target_id))
                else {
                    return false;
                };
                let (
                    StructuralTypeShape::Reference {
                        referent: next_source,
                        ..
                    },
                    StructuralTypeShape::Reference {
                        referent: next_target,
                        ..
                    },
                ) = (&source_decl.shape, &target_decl.shape)
                else {
                    return false;
                };
                translated_tail.push(Segment::Referent);
                current_source = Some(*next_source);
                current_target = Some(*next_target);
            }
            Segment::Extent => {
                if case_fields.is_some() {
                    return false;
                }
                let (Some(source_id), Some(target_id)) = (current_source, current_target) else {
                    return false;
                };
                let (Some(source_decl), Some(target_decl)) =
                    (find_type(types, source_id), find_type(types, target_id))
                else {
                    return false;
                };
                let has_extent = |shape: &StructuralTypeShape| {
                    shape.is_borrowed_byte_view()
                        || matches!(
                            shape,
                            StructuralTypeShape::ElementView { .. }
                                | StructuralTypeShape::FixedArray { .. }
                        )
                };
                if !has_extent(&source_decl.shape) || !has_extent(&target_decl.shape) {
                    return false;
                }
                translated_tail.push(Segment::Extent);
                current_source = None;
                current_target = None;
            }
            Segment::RepresentationView { .. }
            | Segment::FixedRange { .. }
            | Segment::UnknownContents => return false,
        }
    }
    true
}

pub(super) fn collect_alias_edges(
    machine: &TerminalMachine,
    types: &[StructuralTypeDeclaration],
    root_type_of: impl Fn(PlaceId) -> Option<StructuralTypeId>,
) -> AliasEdgeTable {
    let mut raw_edges: Vec<(usize, AliasEdge)> = Vec::new();
    let mut max_slot = 0usize;
    let mut push_edge = |place: PlaceId,
                         source_prefix: Vec<Segment>,
                         target_root: PlaceId,
                         target_prefix: Vec<Segment>| {
        if place == target_root && source_prefix == target_prefix {
            return;
        }
        let source_type = root_type_of(place)
            .and_then(|root_type| resolve_segment_path_type(types, root_type, &source_prefix));
        let target_type = root_type_of(target_root)
            .and_then(|root_type| resolve_segment_path_type(types, root_type, &target_prefix));
        let slot = (place.get() - 1) as usize;
        if slot > max_slot {
            max_slot = slot;
        }
        raw_edges.push((
            slot,
            AliasEdge {
                source_prefix,
                source_type,
                target_root,
                target_prefix,
                target_type,
            },
        ));
    };
    let resolve_path = |root: PlaceId, path: &[StructuralPathSegment]| -> Option<Vec<Segment>> {
        let root_ty = root_type_of(root)?;
        structural_path_to_segments(types, root_ty, path)
    };
    let resolve_canonical_path = |path: &[CanonicalStructuralPathSegment]| -> Vec<Segment> {
        path.iter()
            .map(|segment| match *segment {
                CanonicalStructuralPathSegment::Field(field) => Segment::Field(field),
                CanonicalStructuralPathSegment::Case(case) => Segment::Case(case),
                CanonicalStructuralPathSegment::FixedIndex(index) => Segment::FixedIndex(index),
                CanonicalStructuralPathSegment::Referent => Segment::Referent,
            })
            .collect()
    };
    for operation in machine.operations() {
        match &operation.kind {
            OperationKind::EstablishReference {
                source,
                storage: None,
            }
            | OperationKind::EstablishAccessReference { source, .. } => {
                if let Some(result) = operation.result.structural()
                    && let Some(target_prefix) = resolve_path(source.place, &source.path)
                {
                    push_edge(
                        result.place,
                        vec![Segment::Referent],
                        source.place,
                        target_prefix,
                    );
                }
            }
            OperationKind::UpgradeMutability { source }
            | OperationKind::ReclassifyStorage { source }
            | OperationKind::MoveStructuralValue { source } => {
                if let Some(result) = operation.result.structural()
                    && let Some(target_prefix) = resolve_path(source.place, &source.path)
                {
                    push_edge(
                        source.place,
                        target_prefix.clone(),
                        result.place,
                        Vec::new(),
                    );
                    push_edge(result.place, Vec::new(), source.place, target_prefix);
                }
            }
            OperationKind::MoveStructuralField {
                source,
                path,
                field,
            } => {
                if let Some(result) = operation.result.structural()
                    && let Some(mut target_prefix) = resolve_path(*source, path)
                {
                    if let Some(field) = *field {
                        target_prefix.push(Segment::Field(field));
                    }
                    push_edge(result.place, Vec::new(), *source, target_prefix);
                }
            }
            OperationKind::StructuralLeafCopy { source, path } => {
                if let Some(result) = operation.result.structural()
                    && let Some(target_prefix) = resolve_path(*source, path)
                {
                    push_edge(result.place, Vec::new(), *source, target_prefix);
                }
            }
            OperationKind::StructuralCaseLeafCopy { source, path } => {
                if let Some(result) = operation.result.structural() {
                    let target_prefix = resolve_canonical_path(path);
                    push_edge(result.place, Vec::new(), *source, target_prefix);
                }
            }
            OperationKind::StoreStructuralField {
                destination,
                path,
                field,
                value,
                ..
            } => {
                if let Some(mut source_prefix) = resolve_path(*destination, path)
                    && let Some(target_prefix) = resolve_path(value.place, &value.path)
                {
                    if let Some(field) = *field {
                        source_prefix.push(Segment::Field(field));
                    }
                    push_edge(*destination, source_prefix, value.place, target_prefix);
                }
            }
            OperationKind::EstablishRecord { fields } => {
                if let Some(result) = operation.result.structural() {
                    for initializer in fields {
                        if let terminal_psi::RecordFieldValue::Structural(argument) =
                            &initializer.value
                            && let Some(target_prefix) =
                                resolve_path(argument.place, &argument.path)
                        {
                            push_edge(
                                result.place,
                                vec![Segment::Field(initializer.field)],
                                argument.place,
                                target_prefix,
                            );
                        }
                    }
                }
            }
            OperationKind::EstablishStructuralArray { elements } => {
                if let Some(result) = operation.result.structural() {
                    for (index, element) in elements.iter().enumerate() {
                        if let Some(target_prefix) = resolve_path(element.place, &element.path) {
                            push_edge(
                                result.place,
                                vec![Segment::FixedIndex(index as u64)],
                                element.place,
                                target_prefix,
                            );
                        }
                    }
                }
            }
            OperationKind::EstablishStructuralCase {
                result_case,
                fields,
            } => {
                if let Some(result) = operation.result.structural() {
                    for initializer in fields {
                        if let terminal_psi::RecordFieldValue::Structural(argument) =
                            &initializer.value
                            && let Some(target_prefix) =
                                resolve_path(argument.place, &argument.path)
                        {
                            push_edge(
                                result.place,
                                vec![
                                    Segment::Case(*result_case),
                                    Segment::Field(initializer.field),
                                ],
                                argument.place,
                                target_prefix,
                            );
                        }
                    }
                }
            }
            OperationKind::CpuSupports { .. }
            | OperationKind::ActivateTaskRegister { .. }
            | OperationKind::PackedIntegerUnary { .. }
            | OperationKind::PackedIntegerBinary { .. }
            | OperationKind::PackedIntegerTernary { .. }
            | OperationKind::PackedFloatUnary { .. }
            | OperationKind::PackedFloatBinary { .. }
            | OperationKind::PackedFloatTernary { .. }
            | OperationKind::ReadTaskRegister { .. }
            | OperationKind::ReloadSegmentDescriptors { .. }
            | OperationKind::ReadSegmentSelector { .. }
            | OperationKind::ReadScalarApplication { .. }
            | OperationKind::EstablishNativeCodeLayout { .. }
            | OperationKind::MachineAddress { .. }
            | OperationKind::BorrowAt { .. }
            | OperationKind::StorageAddress { .. }
            | OperationKind::StorageAlignment { .. }
            | OperationKind::FixedArrayLength { .. }
            | OperationKind::GlobalDescriptorTable { .. }
            | OperationKind::FxState { .. }
            | OperationKind::EstablishReference { .. }
            | OperationKind::ReleaseReference { .. }
            | OperationKind::EstablishScalarArray { .. }
            | OperationKind::EstablishActivationClaim { .. }
            | OperationKind::ReleaseActivationClaim { .. }
            | OperationKind::SplitActivationClaim { .. }
            | OperationKind::MergeActivationClaim { .. }
            | OperationKind::EstablishZeroedStructural { .. }
            | OperationKind::EstablishStructuralLocal { .. }
            | OperationKind::EstablishPrimitiveLocal { .. }
            | OperationKind::PrimitiveScalarRead { .. }
            | OperationKind::StructuralByteSequenceFieldLength { .. }
            | OperationKind::StructuralByteSequenceFieldByteStore { .. }
            | OperationKind::WriteOnlyPrimitiveStore { .. }
            | OperationKind::ByteSequenceStore { .. }
            | OperationKind::StructuralByteSequenceFieldStore { .. }
            | OperationKind::StructuralByteViewFieldStore { .. }
            | OperationKind::StructuralByteSequenceFieldRead { .. }
            | OperationKind::StructuralScalarFieldStore { .. }
            | OperationKind::EstablishScalarCase { .. }
            | OperationKind::StructuralCaseMembership { .. }
            | OperationKind::DecomposeStructuralValue { .. }
            | OperationKind::TransformContent { .. }
            | OperationKind::EstablishByteSequenceConcatenation { .. }
            | OperationKind::EstablishByteSequenceLiteral { .. }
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
            | OperationKind::EstablishTrivialAffineLocal { .. }
            | OperationKind::SelectMachine { .. }
            | OperationKind::CallMachine { .. }
            | OperationKind::Call { .. }
            | OperationKind::CallUnit { .. }
            | OperationKind::CallStructuralScalar { .. }
            | OperationKind::CallStructural { .. }
            | OperationKind::CallStructuralWithScalarArguments { .. }
            | OperationKind::BoundaryCall { .. }
            | OperationKind::PortWrite { .. }
            | OperationKind::RegisterAccess { .. }
            | OperationKind::IntegerConstant { .. }
            | OperationKind::BooleanConstant { .. }
            | OperationKind::IeeeFloatConstant { .. }
            | OperationKind::FloatResultPolicy { .. }
            | OperationKind::IeeeFloatCompare { .. }
            | OperationKind::ScalarRepresentationView { .. }
            | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
            | OperationKind::ScalarStructuralField { .. }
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
            | OperationKind::WrappingIntegerShiftLeft { .. }
            | OperationKind::WrappingIntegerShiftRight { .. }
            | OperationKind::ExactIntegerShiftLeft { .. }
            | OperationKind::ExactIntegerShiftRight { .. }
            | OperationKind::ExactIntegerAdd { .. }
            | OperationKind::ExactIntegerSubtract { .. }
            | OperationKind::ExactIntegerMultiply { .. }
            | OperationKind::ExactIntegerDivide { .. }
            | OperationKind::ExactIntegerRemainder { .. }
            | OperationKind::WrappingIntegerDivide { .. }
            | OperationKind::WrappingIntegerRemainder { .. }
            | OperationKind::SaturatingIntegerDivide { .. }
            | OperationKind::SaturatingIntegerRemainder { .. }
            | OperationKind::WrappingIntegerAdd { .. }
            | OperationKind::SaturatingIntegerAdd { .. }
            | OperationKind::WrappingIntegerSubtract { .. }
            | OperationKind::SaturatingIntegerSubtract { .. }
            | OperationKind::WrappingIntegerMultiply { .. }
            | OperationKind::SaturatingIntegerMultiply { .. }
            | OperationKind::TrappingInteger { .. }
            | OperationKind::AtomicAccess { .. }
            | OperationKind::AtomicFence { .. }
            | OperationKind::ScalarSelect { .. }
            | OperationKind::ScalarClassify { .. }
            | OperationKind::ScalarDeclassify { .. } => {}
        }
    }
    let result_place = machine.result.structural().map(|result| result.place);
    for block in &machine.blocks {
        if let terminal_psi::Terminator::ReturnStructural { source, .. } = &block.terminator
            && let Some(result_root) = result_place
        {
            push_edge(result_root, Vec::new(), *source, Vec::new());
        }
        for (_, destination, arguments) in block.terminator.successor_edge_transfers() {
            let Some(target) = machine
                .blocks
                .get((destination.get() - 1) as usize)
                .filter(|candidate| candidate.id == destination)
            else {
                continue;
            };
            for (argument, formal) in arguments.iter().zip(&target.structural_parameters) {
                let Some(target_prefix) = resolve_path(argument.place, &argument.path) else {
                    continue;
                };
                push_edge(
                    argument.place,
                    target_prefix.clone(),
                    formal.place,
                    Vec::new(),
                );
                push_edge(formal.place, Vec::new(), argument.place, target_prefix);
            }
        }
    }
    if raw_edges.is_empty() {
        return AliasEdgeTable::default();
    }
    if raw_edges.len() > 1 && !raw_edges.is_sorted_by_key(|(slot, _)| *slot) {
        raw_edges.sort_by_key(|(slot, _)| *slot);
    }
    let slot_count = max_slot + 1;
    let mut edge_offsets = vec![0usize; slot_count + 1];
    for &(slot, _) in &raw_edges {
        edge_offsets[slot + 1] += 1;
    }
    let mut running_total = 0usize;
    for offset in edge_offsets.iter_mut().skip(1) {
        running_total += *offset;
        *offset = running_total;
    }
    let edges = raw_edges.into_iter().map(|(_, edge)| edge).collect();
    AliasEdgeTable {
        edge_offsets,
        edges,
    }
}
