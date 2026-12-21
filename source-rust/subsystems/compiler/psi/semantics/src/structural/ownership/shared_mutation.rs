// Support module for `structural`: classifies whether a structural type or
// field permits interior mutation through a shared borrow (`None`, `Inline`,
// or `Unbounded`), with cycle-safe per-type caching on `StructuralTypeIndex`.

use semantic_vocabulary::{CanonicalStructuralPathSegment, StructuralTypeId};
use terminal_psi::{
    ByteSequenceCarrier, StructuralAccess, StructuralFieldType, StructuralTypeShape,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum SharedMutation {
    None,      // No interior mutation reachable through a shared borrow.
    Inline,    // Mutation is confined to inline atomic cells within the value's own storage.
    Unbounded, // Mutation may escape through mutable references, opaque types, or mutable views.
}

pub fn shared_mutation<'types>(
    declarations: impl crate::StructuralDeclarations<'types>,
    root: StructuralTypeId,
    path: &[CanonicalStructuralPathSegment],
) -> SharedMutation {
    if let Some((CanonicalStructuralPathSegment::Field(field), prefix)) = path.split_last() {
        return crate::observed_field_declaration(declarations.clone(), root, prefix, *field)
            .map(|field| field_mutation_root(declarations, &field.field_type))
            .unwrap_or(SharedMutation::Unbounded);
    }
    let Some(selected) = crate::canonical_structural_path_tip(declarations.clone(), root, path)
    else {
        return SharedMutation::Unbounded;
    };
    type_mutation_root(declarations, selected.id)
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
        return crate::observed_field_declaration(types, root, prefix, *field)
            .map(|field| field_mutation_indexed_root(types, &field.field_type))
            .unwrap_or(SharedMutation::Unbounded);
    }
    let Some(selected) = crate::canonical_structural_path_tip(types, root, path) else {
        return SharedMutation::Unbounded;
    };
    type_mutation_indexed_root(types, selected.id)
}

fn leaf_type_mutation(shape: &StructuralTypeShape) -> Option<SharedMutation> {
    match shape {
        // Hidden fields cannot prove absence of shared interior mutation.
        StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::TypeParameter => Some(SharedMutation::Unbounded),
        StructuralTypeShape::PrimitiveScalar(_) => Some(SharedMutation::None),
        StructuralTypeShape::AtomicCell(_) => Some(SharedMutation::Inline),
        StructuralTypeShape::ByteSequence(carrier) => Some(byte_mutation(*carrier)),
        StructuralTypeShape::Reference { access, .. }
            if *access != StructuralAccess::SharedBorrow =>
        {
            Some(SharedMutation::Unbounded)
        }
        StructuralTypeShape::ElementView {
            access: Some(access),
            ..
        } if *access != StructuralAccess::SharedBorrow => Some(SharedMutation::Unbounded),
        StructuralTypeShape::FixedArray { length, .. } if length.literal() == Some(0) => {
            Some(SharedMutation::None)
        }
        _ => None,
    }
}

fn field_mutation_indexed_root(
    types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    field: &StructuralFieldType,
) -> SharedMutation {
    match field {
        StructuralFieldType::Atomic(_) | StructuralFieldType::AtomicBoundedInteger(_) => {
            SharedMutation::Inline
        }
        StructuralFieldType::Structural(identity) => type_mutation_indexed_root(types, *identity),
        StructuralFieldType::ByteSequence(carrier)
        | StructuralFieldType::PredicateByteSequence { carrier, .. } => byte_mutation(*carrier),
        StructuralFieldType::Scalar(_)
        | StructuralFieldType::BoundedInteger(_)
        | StructuralFieldType::RefinedScalar(_)
        | StructuralFieldType::IeeeFloat(_)
        | StructuralFieldType::Erased { .. } => SharedMutation::None,
    }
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
    if let Some(leaf) = leaf_type_mutation(&types.get(position).shape) {
        let _ = types.shared_mutation_cell(position).set(leaf);
        return leaf;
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
        StructuralTypeShape::ElementView { element, access } => {
            if access.is_some_and(|access| access != StructuralAccess::SharedBorrow)
                || type_mutation_indexed(types, *element, active, &mut local_cycle)
                    != SharedMutation::None
            {
                SharedMutation::Unbounded
            } else {
                SharedMutation::None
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

fn field_mutation_root<'types>(
    declarations: impl crate::StructuralDeclarations<'types>,
    field: &StructuralFieldType,
) -> SharedMutation {
    match field {
        StructuralFieldType::Atomic(_) | StructuralFieldType::AtomicBoundedInteger(_) => {
            SharedMutation::Inline
        }
        StructuralFieldType::Structural(identity) => type_mutation_root(declarations, *identity),
        StructuralFieldType::ByteSequence(carrier)
        | StructuralFieldType::PredicateByteSequence { carrier, .. } => byte_mutation(*carrier),
        StructuralFieldType::Scalar(_)
        | StructuralFieldType::BoundedInteger(_)
        | StructuralFieldType::RefinedScalar(_)
        | StructuralFieldType::IeeeFloat(_)
        | StructuralFieldType::Erased { .. } => SharedMutation::None,
    }
}

fn type_mutation_root<'types>(
    declarations: impl crate::StructuralDeclarations<'types>,
    identity: StructuralTypeId,
) -> SharedMutation {
    let Some(declaration) = crate::structural_declaration(declarations.clone(), identity) else {
        return SharedMutation::Unbounded;
    };
    if let Some(leaf) = leaf_type_mutation(&declaration.shape) {
        return leaf;
    }
    let mut active = Vec::new();
    type_mutation_declaration(declarations, identity, declaration, &mut active)
}

fn type_mutation<'types>(
    declarations: impl crate::StructuralDeclarations<'types>,
    identity: StructuralTypeId,
    active: &mut Vec<StructuralTypeId>,
) -> SharedMutation {
    if active.contains(&identity) {
        return SharedMutation::None;
    }
    let Some(declaration) = crate::structural_declaration(declarations.clone(), identity) else {
        return SharedMutation::Unbounded;
    };
    if let Some(leaf) = leaf_type_mutation(&declaration.shape) {
        return leaf;
    }
    type_mutation_declaration(declarations, identity, declaration, active)
}

fn type_mutation_declaration<'types>(
    declarations: impl crate::StructuralDeclarations<'types>,
    identity: StructuralTypeId,
    declaration: &'types terminal_psi::StructuralTypeDeclaration,
    active: &mut Vec<StructuralTypeId>,
) -> SharedMutation {
    active.push(identity);
    let result = match &declaration.shape {
        StructuralTypeShape::Reference { referent, .. } => {
            if type_mutation(declarations.clone(), *referent, active) != SharedMutation::None {
                SharedMutation::Unbounded
            } else {
                SharedMutation::None
            }
        }
        StructuralTypeShape::ElementView { element, access } => {
            if access.is_some_and(|access| access != StructuralAccess::SharedBorrow)
                || type_mutation(declarations.clone(), *element, active) != SharedMutation::None
            {
                SharedMutation::Unbounded
            } else {
                SharedMutation::None
            }
        }
        StructuralTypeShape::FixedArray { element, .. } => {
            type_mutation(declarations.clone(), *element, active)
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
        _ => unreachable!("leaf shapes handled before type_mutation_declaration"),
    };
    active.pop();
    result
}

fn fields_mutation<'types, 'fields>(
    declarations: impl crate::StructuralDeclarations<'types>,
    fields: impl Iterator<Item = &'fields terminal_psi::StructuralFieldDeclaration>,
    active: &mut Vec<StructuralTypeId>,
) -> SharedMutation {
    let mut best = SharedMutation::None;
    for field in fields.filter(|field| !field.relevance.is_erased()) {
        let next = field_mutation(declarations.clone(), &field.field_type, active);
        if next > best {
            best = next;
            if best == SharedMutation::Unbounded {
                break;
            }
        }
    }
    best
}

fn field_mutation<'types>(
    declarations: impl crate::StructuralDeclarations<'types>,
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

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{
        AtomicCellType, IntegerSign, IntegerType, ScalarType, StructuralFieldId,
    };
    use terminal_psi::{
        BindingRelevance, StructuralFieldDeclaration, StructuralMultiplicity,
        StructuralRecordStorage, StructuralTypeDeclaration, TerminalIdentityIndex,
    };

    fn ty(raw: u64) -> StructuralTypeId {
        StructuralTypeId::new(raw).unwrap()
    }

    fn decl(raw: u64, shape: StructuralTypeShape) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            id: ty(raw),
            identity: TerminalIdentityIndex(raw as u32),
            quotient_carrier: None,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape,
            scalar_restriction: None,
            requires: Vec::new(),
        }
    }

    #[test]
    fn element_views_with_writable_access_are_unbounded_shared_mutation() {
        let u32_type = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
        let u32_scalar = ScalarType::Integer(u32_type);
        let types = [
            decl(1, StructuralTypeShape::PrimitiveScalar(u32_scalar)),
            decl(
                2,
                StructuralTypeShape::AtomicCell(AtomicCellType::Integer(u32_type)),
            ),
            decl(
                3,
                StructuralTypeShape::ElementView {
                    element: ty(1),
                    access: None,
                },
            ),
            decl(
                4,
                StructuralTypeShape::ElementView {
                    element: ty(1),
                    access: Some(StructuralAccess::SharedBorrow),
                },
            ),
            decl(
                5,
                StructuralTypeShape::ElementView {
                    element: ty(1),
                    access: Some(StructuralAccess::MutableBorrow),
                },
            ),
            decl(
                6,
                StructuralTypeShape::ElementView {
                    element: ty(1),
                    access: Some(StructuralAccess::WriteOnlyBorrow),
                },
            ),
            decl(
                7,
                StructuralTypeShape::ElementView {
                    element: ty(2),
                    access: Some(StructuralAccess::SharedBorrow),
                },
            ),
            decl(
                8,
                StructuralTypeShape::Record {
                    fields: vec![StructuralFieldDeclaration {
                        declaration_identity: Default::default(),
                        id: StructuralFieldId::new(1).unwrap(),
                        identity: TerminalIdentityIndex(10),
                        field_type: StructuralFieldType::Structural(ty(5)),
                        storage: None,
                        inline_carrier: None,
                        relevance: BindingRelevance::Relevant,
                    }],
                    storage: StructuralRecordStorage::Packed,
                },
            ),
        ];
        let index = crate::descriptors::descriptor_lifetimes::StructuralTypeIndex::new(&types);
        let expected = [
            (3, SharedMutation::None),
            (4, SharedMutation::None),
            (5, SharedMutation::Unbounded),
            (6, SharedMutation::Unbounded),
            (7, SharedMutation::Unbounded),
            (8, SharedMutation::Unbounded),
        ];
        for (raw, want) in expected {
            assert_eq!(shared_mutation(types.iter(), ty(raw), &[]), want);
            assert_eq!(shared_mutation_indexed(&index, ty(raw), &[]), want);
        }
    }
}
