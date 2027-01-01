// Support for descriptor_results: classifies structural types by whether their storage is plain owned, carries only shared byte views, or restricts mutable referents to plain owned shapes.

use arena::IdSet;
use semantic_vocabulary::StructuralTypeId;
use terminal_psi::ByteSequenceCarrier;
use terminal_psi::{StructuralFieldType, StructuralTypeShape};

pub(super) fn immutable_shared_owner(
    module: &terminal_psi::TerminalModule,
    types: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    owner: StructuralTypeId,
) -> bool {
    let Some(nominal) = types.unique(owner) else {
        return false;
    };
    // Received programs hide the physical fields of opaque values. The
    // validated representation still determines whether a shared loan
    // can mutate storage. Never use it for projection or to change the
    // nominal identity, multiplicity or domain of the owner.
    let observed = if matches!(nominal.shape, StructuralTypeShape::Opaque) {
        let mut matching = module
            .types
            .opaque_representations
            .iter()
            .filter(|row| row.opaque == owner);
        let Some(row) = matching.next() else {
            return false;
        };
        if matching.next().is_some()
            || row.opaque_storage_identity != nominal.identity
            || !types
                .unique(row.carrier)
                .is_some_and(|ty| ty.identity == row.carrier_storage_identity)
            || !plain_owned_shape_indexed(types, row.carrier)
        {
            return false;
        }
        row.carrier
    } else {
        owner
    };
    crate::shared_mutation_indexed(types, observed, &[]) == crate::SharedMutation::None
}

pub(crate) fn plain_owned_shape<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    root: StructuralTypeId,
) -> bool {
    owned_shape(types, root, false)
}

/// Indexed, per-type cached version of [`plain_owned_shape`] using [`StructuralTypeIndex`].
pub(crate) fn plain_owned_shape_indexed(
    types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    root: StructuralTypeId,
) -> bool {
    fn visit(
        types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
        root: StructuralTypeId,
        active: &mut Vec<StructuralTypeId>,
        cycle_hit: &mut bool,
    ) -> bool {
        if active.contains(&root) {
            *cycle_hit = true;
            return false;
        }
        let Some(position) = types.unique_position(root) else {
            return false;
        };
        if let Some(&cached) = types.plain_owned_shape_cell(position).get() {
            return cached;
        }
        let declaration = types.get(position);
        if declaration.has_erased_lifetimes {
            let _ = types.plain_owned_shape_cell(position).set(false);
            return false;
        }
        active.push(root);
        let mut local_cycle = false;
        let mut field_is_owned = |field: &terminal_psi::StructuralFieldDeclaration| {
            if field.relevance.is_erased() {
                return matches!(field.field_type, StructuralFieldType::Erased { .. });
            }
            match &field.field_type {
                StructuralFieldType::Scalar(_)
                | StructuralFieldType::Atomic(_)
                | StructuralFieldType::AtomicBoundedInteger(_)
                | StructuralFieldType::BoundedInteger(_)
                | StructuralFieldType::RefinedScalar(_)
                | StructuralFieldType::IeeeFloat(_) => true,
                StructuralFieldType::Structural(child) => {
                    visit(types, *child, active, &mut local_cycle)
                }
                StructuralFieldType::ByteSequence(ByteSequenceCarrier::BoundedOwned { .. })
                | StructuralFieldType::PredicateByteSequence {
                    carrier: ByteSequenceCarrier::BoundedOwned { .. },
                    ..
                } => true,
                StructuralFieldType::ByteSequence(_)
                | StructuralFieldType::PredicateByteSequence { .. }
                | StructuralFieldType::Erased { .. } => false,
            }
        };
        let supported = match &declaration.shape {
            StructuralTypeShape::TypeParameter => false,
            StructuralTypeShape::Opaque => true,
            StructuralTypeShape::BorrowingOpaque { .. } => false,
            StructuralTypeShape::PrimitiveScalar(_) => true,
            StructuralTypeShape::AtomicCell(_) => true,
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedOwned { .. }) => true,
            StructuralTypeShape::ByteSequence(_) => false,
            StructuralTypeShape::ElementView { .. } => false,
            StructuralTypeShape::Reference { .. } => false,
            StructuralTypeShape::Record { fields, .. } => fields.iter().all(&mut field_is_owned),
            StructuralTypeShape::Sum { cases } => cases
                .iter()
                .flat_map(|case| &case.fields)
                .all(&mut field_is_owned),
            StructuralTypeShape::Mixed { fields, cases }
            | StructuralTypeShape::TargetSum { fields, cases, .. } => fields
                .iter()
                .chain(cases.iter().flat_map(|case| &case.fields))
                .all(&mut field_is_owned),
            StructuralTypeShape::FixedArray { element, .. } => {
                visit(types, *element, active, &mut local_cycle)
            }
        };
        active.pop();
        // Only memoize when no cycle was hit during this traversal: a cycle
        // returns `false` conservatively depending on entry order and must not
        // poison the shared cache for another entry point.
        if local_cycle {
            *cycle_hit = true;
        } else {
            let _ = types.plain_owned_shape_cell(position).set(supported);
        }
        supported
    }
    let Some(position) = types.unique_position(root) else {
        return false;
    };
    if let Some(&cached) = types.plain_owned_shape_cell(position).get() {
        return cached;
    }
    let mut active = Vec::new();
    let mut cycle_hit = false;
    let supported = visit(types, root, &mut active, &mut cycle_hit);
    if !cycle_hit {
        let _ = types.plain_owned_shape_cell(position).set(supported);
    }
    supported
}

/// Returns `true` when moving an owned value of `root` into a typed-memory
/// callee without native-write reach cannot grant write access to any
/// caller-visible storage.
///
/// Inline fields (including owned scalars, inline atomics, bounded owned byte
/// sequences, and non-borrowing opaques) belong exclusively to the moved value.
/// Any borrowed byte view, element view, or reference carried inside the value
/// must be a shared borrow whose target permits no shared interior mutation.
pub(crate) fn owned_without_write_access_indexed(
    types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    root: StructuralTypeId,
) -> bool {
    if plain_owned_shape_indexed(types, root) {
        return true;
    }
    fn visit(
        types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
        type_id: StructuralTypeId,
        active_types: &mut Vec<StructuralTypeId>,
        verified_types: &mut IdSet<StructuralTypeId>,
    ) -> bool {
        if verified_types.contains(type_id) || plain_owned_shape_indexed(types, type_id) {
            return true;
        }
        if active_types.contains(&type_id) {
            return false;
        }
        let Some(declaration) = types.find(type_id) else {
            return false;
        };
        active_types.push(type_id);
        let mut field_is_read_only = |field: &terminal_psi::StructuralFieldDeclaration| {
            if field.relevance.is_erased() {
                return matches!(field.field_type, StructuralFieldType::Erased { .. });
            }
            match &field.field_type {
                StructuralFieldType::Scalar(_)
                | StructuralFieldType::Atomic(_)
                | StructuralFieldType::AtomicBoundedInteger(_)
                | StructuralFieldType::BoundedInteger(_)
                | StructuralFieldType::RefinedScalar(_)
                | StructuralFieldType::IeeeFloat(_) => true,
                StructuralFieldType::Structural(child) => {
                    visit(types, *child, active_types, verified_types)
                }
                StructuralFieldType::ByteSequence(carrier)
                | StructuralFieldType::PredicateByteSequence { carrier, .. } => matches!(
                    carrier,
                    ByteSequenceCarrier::BoundedOwned { .. }
                        | ByteSequenceCarrier::BorrowedView {
                            access: Some(terminal_psi::StructuralAccess::SharedBorrow),
                        }
                        | ByteSequenceCarrier::BoundedView {
                            access: Some(terminal_psi::StructuralAccess::SharedBorrow),
                            ..
                        }
                ),
                StructuralFieldType::Erased { .. } => false,
            }
        };
        let supported = match &declaration.shape {
            StructuralTypeShape::TypeParameter | StructuralTypeShape::BorrowingOpaque { .. } => {
                false
            }
            StructuralTypeShape::Opaque => !declaration.has_erased_lifetimes,
            StructuralTypeShape::PrimitiveScalar(_) | StructuralTypeShape::AtomicCell(_) => true,
            StructuralTypeShape::ByteSequence(carrier) => matches!(
                carrier,
                ByteSequenceCarrier::BoundedOwned { .. }
                    | ByteSequenceCarrier::BorrowedView {
                        access: Some(terminal_psi::StructuralAccess::SharedBorrow),
                    }
                    | ByteSequenceCarrier::BoundedView {
                        access: Some(terminal_psi::StructuralAccess::SharedBorrow),
                        ..
                    }
            ),
            StructuralTypeShape::ElementView { element, access } => {
                *access == Some(terminal_psi::StructuralAccess::SharedBorrow)
                    && crate::shared_mutation_indexed(types, *element, &[])
                        == crate::SharedMutation::None
            }
            StructuralTypeShape::Reference { referent, access } => {
                *access == terminal_psi::StructuralAccess::SharedBorrow
                    && crate::shared_mutation_indexed(types, *referent, &[])
                        == crate::SharedMutation::None
            }
            StructuralTypeShape::Record { fields, .. } => {
                fields.iter().all(&mut field_is_read_only)
            }
            StructuralTypeShape::Sum { cases } => cases
                .iter()
                .flat_map(|case| &case.fields)
                .all(&mut field_is_read_only),
            StructuralTypeShape::Mixed { fields, cases }
            | StructuralTypeShape::TargetSum { fields, cases, .. } => fields
                .iter()
                .chain(cases.iter().flat_map(|case| &case.fields))
                .all(&mut field_is_read_only),
            StructuralTypeShape::FixedArray { element, .. } => {
                visit(types, *element, active_types, verified_types)
            }
        };
        active_types.pop();
        if supported {
            verified_types.insert(type_id);
        }
        supported
    }
    visit(types, root, &mut Vec::new(), &mut IdSet::new())
}

pub(crate) fn owned_shared_byte_descriptor_shape<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    root: StructuralTypeId,
) -> bool {
    owned_shape(types, root, true)
}

/// Owned aggregate whose carried borrows cannot write descriptors into
/// caller-visible storage: every mutable/write referent is `plain_owned_shape`,
/// shared borrows cannot mutate, and byte views hold only bytes.
pub(crate) fn owned_plain_referent_shape<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    root: StructuralTypeId,
) -> bool {
    fn visit<'a>(
        types: impl crate::StructuralDeclarations<'a>,
        root: StructuralTypeId,
        active: &mut Vec<StructuralTypeId>,
        complete: &mut IdSet<StructuralTypeId>,
        plain_active: &mut Vec<StructuralTypeId>,
        plain_complete: &mut IdSet<StructuralTypeId>,
    ) -> bool {
        if complete.contains(root) {
            return true;
        }
        if active.contains(&root) {
            return false;
        }
        let Some(declaration) = types.unique(root) else {
            return false;
        };
        active.push(root);
        let mut field_ok = |field: &terminal_psi::StructuralFieldDeclaration| {
            if field.relevance.is_erased() {
                return matches!(field.field_type, StructuralFieldType::Erased { .. });
            }
            match &field.field_type {
                StructuralFieldType::Scalar(_)
                | StructuralFieldType::Atomic(_)
                | StructuralFieldType::AtomicBoundedInteger(_)
                | StructuralFieldType::BoundedInteger(_)
                | StructuralFieldType::RefinedScalar(_)
                | StructuralFieldType::IeeeFloat(_) => true,
                StructuralFieldType::Structural(child) => visit(
                    types.clone(),
                    *child,
                    active,
                    complete,
                    plain_active,
                    plain_complete,
                ),
                StructuralFieldType::ByteSequence(carrier)
                | StructuralFieldType::PredicateByteSequence { carrier, .. } => {
                    matches!(carrier, ByteSequenceCarrier::BoundedOwned { .. })
                        || carrier.is_borrowed()
                }
                StructuralFieldType::Erased { .. } => false,
            }
        };
        let supported = match &declaration.shape {
            StructuralTypeShape::TypeParameter | StructuralTypeShape::BorrowingOpaque { .. } => {
                false
            }
            StructuralTypeShape::Opaque => !declaration.has_erased_lifetimes,
            StructuralTypeShape::PrimitiveScalar(_) | StructuralTypeShape::AtomicCell(_) => true,
            StructuralTypeShape::ByteSequence(carrier) => {
                matches!(carrier, ByteSequenceCarrier::BoundedOwned { .. }) || carrier.is_borrowed()
            }
            StructuralTypeShape::Reference { referent, access } => match access {
                terminal_psi::StructuralAccess::SharedBorrow => visit(
                    types.clone(),
                    *referent,
                    active,
                    complete,
                    plain_active,
                    plain_complete,
                ),
                terminal_psi::StructuralAccess::MutableBorrow
                | terminal_psi::StructuralAccess::WriteOnlyBorrow => {
                    plain_active.clear();
                    owned_shape_visit(
                        types.clone(),
                        *referent,
                        plain_active,
                        plain_complete,
                        false,
                    )
                }
                terminal_psi::StructuralAccess::Owned => false,
            },
            StructuralTypeShape::ElementView { element, access } => match access {
                Some(terminal_psi::StructuralAccess::SharedBorrow) => visit(
                    types.clone(),
                    *element,
                    active,
                    complete,
                    plain_active,
                    plain_complete,
                ),
                Some(
                    terminal_psi::StructuralAccess::MutableBorrow
                    | terminal_psi::StructuralAccess::WriteOnlyBorrow,
                ) => {
                    plain_active.clear();
                    owned_shape_visit(types.clone(), *element, plain_active, plain_complete, false)
                }
                Some(terminal_psi::StructuralAccess::Owned) | None => false,
            },
            StructuralTypeShape::Record { fields, .. } => fields.iter().all(&mut field_ok),
            StructuralTypeShape::Sum { cases } => cases
                .iter()
                .flat_map(|case| &case.fields)
                .all(&mut field_ok),
            StructuralTypeShape::Mixed { fields, cases }
            | StructuralTypeShape::TargetSum { fields, cases, .. } => fields
                .iter()
                .chain(cases.iter().flat_map(|case| &case.fields))
                .all(&mut field_ok),
            StructuralTypeShape::FixedArray { element, .. } => visit(
                types.clone(),
                *element,
                active,
                complete,
                plain_active,
                plain_complete,
            ),
        };
        active.pop();
        if supported {
            complete.insert(root);
        }
        supported
    }
    visit(
        types,
        root,
        &mut Vec::new(),
        &mut IdSet::new(),
        &mut Vec::new(),
        &mut IdSet::new(),
    )
}

fn owned_shape_visit<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    root: StructuralTypeId,
    active: &mut Vec<StructuralTypeId>,
    complete: &mut IdSet<StructuralTypeId>,
    shared_byte_slots: bool,
) -> bool {
    if complete.contains(root) {
        return true;
    }
    if active.contains(&root) {
        return false;
    }
    let Some(declaration) = types.unique(root) else {
        return false;
    };
    if declaration.has_erased_lifetimes && !shared_byte_slots {
        return false;
    }
    active.push(root);
    let mut field_is_owned = |field: &terminal_psi::StructuralFieldDeclaration| {
        if field.relevance.is_erased() {
            return matches!(field.field_type, StructuralFieldType::Erased { .. });
        }
        match &field.field_type {
            StructuralFieldType::Scalar(_)
            | StructuralFieldType::Atomic(_)
            | StructuralFieldType::AtomicBoundedInteger(_)
            | StructuralFieldType::BoundedInteger(_)
            | StructuralFieldType::RefinedScalar(_)
            | StructuralFieldType::IeeeFloat(_) => true,
            StructuralFieldType::Structural(child) => {
                owned_shape_visit(types.clone(), *child, active, complete, shared_byte_slots)
            }
            StructuralFieldType::ByteSequence(ByteSequenceCarrier::BoundedOwned { .. })
            | StructuralFieldType::PredicateByteSequence {
                carrier: ByteSequenceCarrier::BoundedOwned { .. },
                ..
            } => true,
            StructuralFieldType::ByteSequence(ByteSequenceCarrier::BorrowedView {
                access: Some(terminal_psi::StructuralAccess::SharedBorrow),
            })
            | StructuralFieldType::PredicateByteSequence {
                carrier:
                    ByteSequenceCarrier::BorrowedView {
                        access: Some(terminal_psi::StructuralAccess::SharedBorrow),
                    },
                ..
            } => shared_byte_slots,
            StructuralFieldType::ByteSequence(_)
            | StructuralFieldType::PredicateByteSequence { .. }
            | StructuralFieldType::Erased { .. } => false,
        }
    };
    let supported = match &declaration.shape {
        StructuralTypeShape::TypeParameter => false,
        // Moving opaque contents exposes no nested references.
        // Their claim and boundary contracts remain separate.
        StructuralTypeShape::Opaque => true,
        StructuralTypeShape::BorrowingOpaque { .. } => false,
        StructuralTypeShape::PrimitiveScalar(_) => true,
        StructuralTypeShape::AtomicCell(_) => true,
        StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedOwned { .. }) => true,
        StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
            access: Some(terminal_psi::StructuralAccess::SharedBorrow),
        }) => shared_byte_slots,
        StructuralTypeShape::ByteSequence(_) => false,
        StructuralTypeShape::ElementView { .. } => false,
        StructuralTypeShape::Reference { .. } => false,
        StructuralTypeShape::Record { fields, .. } => fields.iter().all(&mut field_is_owned),
        StructuralTypeShape::Sum { cases } => cases
            .iter()
            .flat_map(|case| &case.fields)
            .all(&mut field_is_owned),
        StructuralTypeShape::Mixed { fields, cases }
        | StructuralTypeShape::TargetSum { fields, cases, .. } => fields
            .iter()
            .chain(cases.iter().flat_map(|case| &case.fields))
            .all(&mut field_is_owned),
        StructuralTypeShape::FixedArray { element, .. } => {
            owned_shape_visit(types.clone(), *element, active, complete, shared_byte_slots)
        }
    };
    active.pop();
    if supported {
        complete.insert(root);
    }
    supported
}

fn owned_shape<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    root: StructuralTypeId,
    shared_byte_slots: bool,
) -> bool {
    owned_shape_visit(
        types,
        root,
        &mut Vec::new(),
        &mut IdSet::new(),
        shared_byte_slots,
    )
}

#[cfg(test)]
mod tests {
    use super::owned_plain_referent_shape;
    use semantic_vocabulary::{ScalarType, StructuralFieldId, StructuralTypeId};
    use terminal_psi::{
        BindingRelevance, StructuralAccess, StructuralFieldDeclaration, StructuralFieldType,
        StructuralMultiplicity, StructuralRecordStorage, StructuralTypeDeclaration,
        StructuralTypeShape, TerminalIdentityIndex,
    };

    fn id(number: u64) -> StructuralTypeId {
        StructuralTypeId::new(number).unwrap()
    }

    fn decl(number: u64, shape: StructuralTypeShape) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            requires: Vec::new(),
            quotient_carrier: None,
            id: id(number),
            identity: TerminalIdentityIndex(number as u32),
            owns_linear_claim: false,
            no_code_affine_cleanup: true,
            multiplicity: StructuralMultiplicity::Unrestricted,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
            shape,
        }
    }

    #[test]
    fn hidden_owner_needs_one_exact_immutable_carrier() {
        use application_identity::opaque_representations::*;
        let mut module = terminal_psi::TerminalModule::declarations();
        let mut owner = decl(3, StructuralTypeShape::Opaque);
        owner.multiplicity = StructuralMultiplicity::Linear;
        module.types.structural_types = vec![
            decl(
                2,
                StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                )),
            ),
            owner,
        ];
        let immutable = |module: &terminal_psi::TerminalModule| {
            super::immutable_shared_owner(
                module,
                &crate::descriptor_lifetimes::StructuralTypeIndex::new(
                    &module.types.structural_types,
                ),
                id(3),
            )
        };
        assert!(!immutable(&module));
        let encoding = b"checked shared loan".to_vec();
        let (report, conformance) =
            application_identity::conformance_identity::source_identity_commitments(&encoding);
        let lifecycle = OpaqueRepresentationLifecycleDisposition::Inert;
        let copy = OpaqueRepresentationCopyDisposition::PlacementOnly;
        let origin = OpaqueRepresentationApplicationOrigin::NamedConformance;
        module
            .types
            .opaque_representations
            .push(terminal_psi::TerminalOpaqueRepresentation {
                opaque: id(3),
                carrier: id(2),
                opaque_storage_identity: TerminalIdentityIndex(3),
                carrier_storage_identity: TerminalIdentityIndex(2),
                application: SelectedOpaqueApplication {
                    opaque_identity: "Opaque".into(),
                    carrier_identity: "Plain".into(),
                    conformance_identity: "Selected".into(),
                    application_report_fingerprint: report,
                    conformance_application_commitment: conformance,
                    identity_encoding: encoding,
                    schema_version: OPAQUE_REPRESENTATION_APPLICATION_SCHEMA_VERSION,
                    origin,
                    lifecycle,
                    copy_disposition: copy,
                    selected_application_commitment: selected_application_commitment(
                        conformance,
                        lifecycle,
                        copy,
                        origin,
                    ),
                },
            });
        assert!(immutable(&module));
        module
            .types
            .opaque_representations
            .push(module.types.opaque_representations[0].clone());
        assert!(!immutable(&module));
        module.types.opaque_representations.pop();
        module.types.opaque_representations[0].carrier_storage_identity = TerminalIdentityIndex(4);
        assert!(!immutable(&module));
        module.types.opaque_representations[0].carrier_storage_identity = TerminalIdentityIndex(2);
        module.types.structural_types[0].shape =
            StructuralTypeShape::AtomicCell(semantic_vocabulary::AtomicCellType::Boolean);
        assert!(!immutable(&module));
    }

    fn structural_field(number: u32, member: u64) -> StructuralFieldDeclaration {
        StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            inline_carrier: None,
            id: StructuralFieldId::new(u64::from(number)).unwrap(),
            identity: TerminalIdentityIndex(number),
            relevance: BindingRelevance::Relevant,
            field_type: StructuralFieldType::Structural(id(member)),
            storage: None,
        }
    }

    #[test]
    fn mutable_borrow_of_plain_record_is_accepted_while_mutable_borrow_of_descriptor_holder_is_refused()
     {
        let counter = decl(
            1,
            StructuralTypeShape::Record {
                fields: vec![StructuralFieldDeclaration {
                    declaration_identity: Default::default(),
                    inline_carrier: None,
                    id: StructuralFieldId::new(1).unwrap(),
                    identity: TerminalIdentityIndex(1),
                    relevance: BindingRelevance::Relevant,
                    field_type: StructuralFieldType::Scalar(ScalarType::BooleanBits(
                        semantic_vocabulary::BooleanWidth::BYTE,
                    )),
                    storage: None,
                }],
                storage: StructuralRecordStorage::Packed,
            },
        );
        let mut_counter = decl(
            2,
            StructuralTypeShape::Reference {
                referent: id(1),
                access: StructuralAccess::MutableBorrow,
            },
        );
        let shared_counter = decl(
            3,
            StructuralTypeShape::Reference {
                referent: id(1),
                access: StructuralAccess::SharedBorrow,
            },
        );
        let mut keeper = decl(
            4,
            StructuralTypeShape::Record {
                fields: vec![structural_field(2, 2)],
                storage: StructuralRecordStorage::Packed,
            },
        );
        keeper.has_erased_lifetimes = true;

        // Holder contains a borrowed reference; a mutable borrow of Holder
        // could overwrite that descriptor, so owned_plain_referent_shape must refuse it.
        let mut holder = decl(
            5,
            StructuralTypeShape::Record {
                fields: vec![structural_field(3, 3)],
                storage: StructuralRecordStorage::Packed,
            },
        );
        holder.has_erased_lifetimes = true;
        let mut_holder = decl(
            6,
            StructuralTypeShape::Reference {
                referent: id(5),
                access: StructuralAccess::MutableBorrow,
            },
        );
        let mut escaping_keeper = decl(
            7,
            StructuralTypeShape::Record {
                fields: vec![structural_field(4, 6)],
                storage: StructuralRecordStorage::Packed,
            },
        );
        escaping_keeper.has_erased_lifetimes = true;

        let mut opaque_borrowing = decl(8, StructuralTypeShape::Opaque);
        opaque_borrowing.has_erased_lifetimes = true;

        let types = [
            counter,
            mut_counter,
            shared_counter,
            keeper,
            holder,
            mut_holder,
            escaping_keeper,
            opaque_borrowing,
        ];

        assert!(owned_plain_referent_shape(types.iter(), id(4)));
        assert!(!owned_plain_referent_shape(types.iter(), id(7)));
        assert!(!owned_plain_referent_shape(types.iter(), id(8)));
    }

    #[test]
    fn owned_without_write_access_accepts_shared_views_and_rejects_writable_or_atomic_borrows() {
        use super::owned_without_write_access_indexed;
        use terminal_psi::ByteSequenceCarrier;

        let shared_bytes = decl(
            1,
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                access: Some(StructuralAccess::SharedBorrow),
            }),
        );
        let mutable_bytes = decl(
            2,
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                access: Some(StructuralAccess::MutableBorrow),
            }),
        );
        let owned_opaque = decl(3, StructuralTypeShape::Opaque);
        let mut borrowing_opaque = decl(4, StructuralTypeShape::Opaque);
        borrowing_opaque.has_erased_lifetimes = true;

        let mut check_entry = decl(
            5,
            StructuralTypeShape::Record {
                fields: vec![structural_field(1, 1), structural_field(2, 3)],
                storage: StructuralRecordStorage::Packed,
            },
        );
        check_entry.has_erased_lifetimes = true;

        let mut mutable_entry = decl(
            6,
            StructuralTypeShape::Record {
                fields: vec![structural_field(3, 2), structural_field(4, 3)],
                storage: StructuralRecordStorage::Packed,
            },
        );
        mutable_entry.has_erased_lifetimes = true;

        let atomic_cell = decl(
            7,
            StructuralTypeShape::AtomicCell(semantic_vocabulary::AtomicCellType::Boolean),
        );
        let shared_atomic_ref = decl(
            8,
            StructuralTypeShape::Reference {
                referent: id(7),
                access: StructuralAccess::SharedBorrow,
            },
        );
        let mut shared_atomic_holder = decl(
            9,
            StructuralTypeShape::Record {
                fields: vec![structural_field(5, 8)],
                storage: StructuralRecordStorage::Packed,
            },
        );
        shared_atomic_holder.has_erased_lifetimes = true;

        let mut opaque_borrowing_holder = decl(
            10,
            StructuralTypeShape::Record {
                fields: vec![structural_field(6, 4)],
                storage: StructuralRecordStorage::Packed,
            },
        );
        opaque_borrowing_holder.has_erased_lifetimes = true;

        let scalar = decl(
            11,
            StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            )),
        );
        let shared_scalar_ref = decl(
            12,
            StructuralTypeShape::Reference {
                referent: id(11),
                access: StructuralAccess::SharedBorrow,
            },
        );
        let mut shared_scalar_holder = decl(
            13,
            StructuralTypeShape::Record {
                fields: vec![structural_field(7, 12), structural_field(8, 7)],
                storage: StructuralRecordStorage::Packed,
            },
        );
        shared_scalar_holder.has_erased_lifetimes = true;

        let types = [
            shared_bytes,
            mutable_bytes,
            owned_opaque,
            borrowing_opaque,
            check_entry,
            mutable_entry,
            atomic_cell,
            shared_atomic_ref,
            shared_atomic_holder,
            opaque_borrowing_holder,
            scalar,
            shared_scalar_ref,
            shared_scalar_holder,
        ];
        let type_index = crate::descriptors::descriptor_lifetimes::StructuralTypeIndex::new(&types);

        assert!(owned_without_write_access_indexed(&type_index, id(5)));
        assert!(owned_without_write_access_indexed(&type_index, id(13)));
        assert!(!owned_without_write_access_indexed(&type_index, id(6)));
        assert!(!owned_without_write_access_indexed(&type_index, id(9)));
        assert!(!owned_without_write_access_indexed(&type_index, id(10)));
    }
}
