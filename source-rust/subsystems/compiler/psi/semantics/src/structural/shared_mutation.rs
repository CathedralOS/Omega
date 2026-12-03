use semantic_vocabulary::{CanonicalStructuralPathSegment, StructuralTypeId};
use terminal_psi::{
    ByteSequenceCarrier, StructuralAccess, StructuralFieldType, StructuralTypeDeclaration,
    StructuralTypeShape,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum SharedMutation {
    None,
    Inline,
    Unbounded,
}

pub fn shared_mutation<'types>(
    declarations: impl Iterator<Item = &'types StructuralTypeDeclaration> + Clone,
    root: StructuralTypeId,
    path: &[CanonicalStructuralPathSegment],
) -> SharedMutation {
    if let Some((CanonicalStructuralPathSegment::Field(field), prefix)) = path.split_last() {
        return crate::observed_field_declaration(declarations.clone(), root, prefix, *field)
            .map(|field| field_mutation(declarations, &field.field_type, &mut Vec::new()))
            .unwrap_or(SharedMutation::Unbounded);
    }
    let Some(selected) = crate::canonical_structural_path_tip(declarations.clone(), root, path)
    else {
        return SharedMutation::Unbounded;
    };
    type_mutation(declarations, selected.id, &mut Vec::new())
}

/// Indexed, per-type cached version of [`shared_mutation`] using [`StructuralTypeIndex`].
/// Preserves exact cycle semantics: only caches results independent of any outer
/// active recursion stack (either no cycle was hit inside the subtree, or the
/// call is at top level where all encountered cycles are internal to `identity`).
pub fn shared_mutation_indexed(
    types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    root: StructuralTypeId,
    path: &[CanonicalStructuralPathSegment],
) -> SharedMutation {
    if path.is_empty() {
        return type_mutation_indexed_root(types, root);
    }
    if let Some((CanonicalStructuralPathSegment::Field(field), prefix)) = path.split_last() {
        return crate::observed_field_declaration(types.types().iter(), root, prefix, *field)
            .map(|field| {
                let mut cycle_hit = false;
                field_mutation_indexed(types, &field.field_type, &mut Vec::new(), &mut cycle_hit)
            })
            .unwrap_or(SharedMutation::Unbounded);
    }
    let Some(selected) = crate::canonical_structural_path_tip(types.types().iter(), root, path)
    else {
        return SharedMutation::Unbounded;
    };
    type_mutation_indexed_root(types, selected.id)
}

fn type_mutation_indexed_root(
    types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    identity: StructuralTypeId,
) -> SharedMutation {
    let Some(position) = types.unique_position(identity) else {
        return SharedMutation::Unbounded;
    };
    if let Some(&cached) = types.shared_mutation_cell(position).get() {
        return cached;
    }
    let mut active = Vec::new();
    let mut cycle_hit = false;
    let result = type_mutation_indexed(types, identity, &mut active, &mut cycle_hit);
    if !cycle_hit {
        let _ = types.shared_mutation_cell(position).set(result);
    }
    result
}

fn type_mutation_indexed(
    types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    identity: StructuralTypeId,
    active: &mut Vec<StructuralTypeId>,
    cycle_hit: &mut bool,
) -> SharedMutation {
    if active.contains(&identity) {
        *cycle_hit = true;
        return SharedMutation::None;
    }
    let Some(position) = types.unique_position(identity) else {
        return SharedMutation::Unbounded;
    };
    if let Some(&cached) = types.shared_mutation_cell(position).get() {
        return cached;
    }
    let declaration = types.get(position);
    active.push(identity);
    let mut local_cycle = false;
    let result = match &declaration.shape {
        StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::TypeParameter => SharedMutation::Unbounded,
        StructuralTypeShape::PrimitiveScalar(_) => SharedMutation::None,
        StructuralTypeShape::AtomicCell(_) => SharedMutation::Inline,
        StructuralTypeShape::ByteSequence(carrier) => byte_mutation(*carrier),
        StructuralTypeShape::Reference { referent, access } => {
            if *access != StructuralAccess::SharedBorrow
                || type_mutation_indexed(types, *referent, active, &mut local_cycle)
                    != SharedMutation::None
            {
                SharedMutation::Unbounded
            } else {
                SharedMutation::None
            }
        }
        StructuralTypeShape::ElementView { element, .. } => {
            if type_mutation_indexed(types, *element, active, &mut local_cycle)
                == SharedMutation::None
            {
                SharedMutation::None
            } else {
                SharedMutation::Unbounded
            }
        }
        StructuralTypeShape::FixedArray { element, length } => {
            if length.literal() == Some(0) {
                SharedMutation::None
            } else {
                type_mutation_indexed(types, *element, active, &mut local_cycle)
            }
        }
        StructuralTypeShape::Record { fields, .. } => {
            fields_mutation_indexed(types, fields.iter(), active, &mut local_cycle)
        }
        StructuralTypeShape::Sum { cases } => fields_mutation_indexed(
            types,
            cases.iter().flat_map(|case| &case.fields),
            active,
            &mut local_cycle,
        ),
        StructuralTypeShape::Mixed { fields, cases }
        | StructuralTypeShape::TargetSum { fields, cases, .. } => fields_mutation_indexed(
            types,
            fields
                .iter()
                .chain(cases.iter().flat_map(|case| &case.fields)),
            active,
            &mut local_cycle,
        ),
    };
    active.pop();
    if local_cycle {
        *cycle_hit = true;
    } else {
        let _ = types.shared_mutation_cell(position).set(result);
    }
    result
}

fn fields_mutation_indexed<'fields>(
    types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    fields: impl Iterator<Item = &'fields terminal_psi::StructuralFieldDeclaration>,
    active: &mut Vec<StructuralTypeId>,
    cycle_hit: &mut bool,
) -> SharedMutation {
    let mut best = SharedMutation::None;
    for field in fields.filter(|field| !field.relevance.is_erased()) {
        let next = field_mutation_indexed(types, &field.field_type, active, cycle_hit);
        if next > best {
            best = next;
            if best == SharedMutation::Unbounded {
                break;
            }
        }
    }
    best
}

fn field_mutation_indexed(
    types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    field: &StructuralFieldType,
    active: &mut Vec<StructuralTypeId>,
    cycle_hit: &mut bool,
) -> SharedMutation {
    match field {
        StructuralFieldType::Atomic(_) | StructuralFieldType::AtomicBoundedInteger(_) => {
            SharedMutation::Inline
        }
        StructuralFieldType::Structural(identity) => {
            type_mutation_indexed(types, *identity, active, cycle_hit)
        }
        StructuralFieldType::ByteSequence(carrier)
        | StructuralFieldType::PredicateByteSequence { carrier, .. } => byte_mutation(*carrier),
        StructuralFieldType::Scalar(_)
        | StructuralFieldType::BoundedInteger(_)
        | StructuralFieldType::RefinedScalar(_)
        | StructuralFieldType::IeeeFloat(_)
        | StructuralFieldType::Erased { .. } => SharedMutation::None,
    }
}

fn type_mutation<'types>(
    declarations: impl Iterator<Item = &'types StructuralTypeDeclaration> + Clone,
    identity: StructuralTypeId,
    active: &mut Vec<StructuralTypeId>,
) -> SharedMutation {
    if active.contains(&identity) {
        return SharedMutation::None;
    }
    let mut matching = declarations
        .clone()
        .filter(|candidate| candidate.id == identity);
    let Some(declaration) = matching.next() else {
        return SharedMutation::Unbounded;
    };
    if matching.next().is_some() {
        return SharedMutation::Unbounded;
    }
    active.push(identity);
    let result = match &declaration.shape {
        // Hidden fields cannot prove absence of shared interior mutation.
        StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::TypeParameter => SharedMutation::Unbounded,
        StructuralTypeShape::PrimitiveScalar(_) => SharedMutation::None,
        StructuralTypeShape::AtomicCell(_) => SharedMutation::Inline,
        StructuralTypeShape::ByteSequence(carrier) => byte_mutation(*carrier),
        StructuralTypeShape::Reference { referent, access } => {
            if *access != StructuralAccess::SharedBorrow
                || type_mutation(declarations.clone(), *referent, active) != SharedMutation::None
            {
                SharedMutation::Unbounded
            } else {
                SharedMutation::None
            }
        }
        StructuralTypeShape::ElementView { element, .. } => {
            if type_mutation(declarations.clone(), *element, active) == SharedMutation::None {
                SharedMutation::None
            } else {
                SharedMutation::Unbounded
            }
        }
        StructuralTypeShape::FixedArray { element, length } => {
            if length.literal() == Some(0) {
                SharedMutation::None
            } else {
                type_mutation(declarations.clone(), *element, active)
            }
        }
        StructuralTypeShape::Record { fields, .. } => {
            fields_mutation(declarations.clone(), fields.iter(), active)
        }
        StructuralTypeShape::Sum { cases } => fields_mutation(
            declarations.clone(),
            cases.iter().flat_map(|case| &case.fields),
            active,
        ),
        StructuralTypeShape::Mixed { fields, cases }
        | StructuralTypeShape::TargetSum { fields, cases, .. } => fields_mutation(
            declarations.clone(),
            fields
                .iter()
                .chain(cases.iter().flat_map(|case| &case.fields)),
            active,
        ),
    };
    active.pop();
    result
}

fn fields_mutation<'types, 'fields>(
    declarations: impl Iterator<Item = &'types StructuralTypeDeclaration> + Clone,
    fields: impl Iterator<Item = &'fields terminal_psi::StructuralFieldDeclaration>,
    active: &mut Vec<StructuralTypeId>,
) -> SharedMutation {
    fields
        .filter(|field| !field.relevance.is_erased())
        .map(|field| field_mutation(declarations.clone(), &field.field_type, active))
        .max()
        .unwrap_or(SharedMutation::None)
}

fn field_mutation<'types>(
    declarations: impl Iterator<Item = &'types StructuralTypeDeclaration> + Clone,
    field: &StructuralFieldType,
    active: &mut Vec<StructuralTypeId>,
) -> SharedMutation {
    match field {
        StructuralFieldType::Atomic(_) | StructuralFieldType::AtomicBoundedInteger(_) => {
            SharedMutation::Inline
        }
        StructuralFieldType::Structural(identity) => type_mutation(declarations, *identity, active),
        StructuralFieldType::ByteSequence(carrier)
        | StructuralFieldType::PredicateByteSequence { carrier, .. } => byte_mutation(*carrier),
        StructuralFieldType::Scalar(_)
        | StructuralFieldType::BoundedInteger(_)
        | StructuralFieldType::RefinedScalar(_)
        | StructuralFieldType::IeeeFloat(_)
        | StructuralFieldType::Erased { .. } => SharedMutation::None,
    }
}

fn byte_mutation(carrier: ByteSequenceCarrier) -> SharedMutation {
    match carrier {
        ByteSequenceCarrier::BorrowedView {
            access: Some(access),
        }
        | ByteSequenceCarrier::BoundedView {
            access: Some(access),
            ..
        } if access != StructuralAccess::SharedBorrow => SharedMutation::Unbounded,
        _ => SharedMutation::None,
    }
}
