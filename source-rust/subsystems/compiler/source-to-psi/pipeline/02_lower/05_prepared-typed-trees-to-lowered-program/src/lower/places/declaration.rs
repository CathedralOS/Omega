use super::*;

/// Record types and interned field identities needed during lowering.
pub(crate) struct Records<'a> {
    pub(crate) field_openings: crate::read::field_openings::FieldOpenings,
    pub(super) types: &'a IdTable<StructuralTypeId, RecordType>,
    pub(super) zero_eligibility: IdTable<StructuralTypeId, Result<(), ZeroEligibilityError>>,
    pub(crate) inhabitation: terminal_semantics::inhabitation::Inhabitation,
    /// Scalar storage types keep their exact type identity and qualification;
    /// array elements of the same width may have different storage types.
    pub(super) primitives: Vec<(ValueType, String, StructuralTypeId)>,
    /// Primitive storage type for each borrowed or control-flow-assigned scalar
    /// slot, in body slot order.
    pub(super) slot_homes: IdTable<MachineId, Vec<Option<StructuralTypeId>>>,
    /// `field_identities[record][position]`: interned field ID written into
    /// `StructuralLeafCopy` paths.
    pub(in crate::lower) field_identities: IdTable<StructuralTypeId, Vec<TerminalIdentityIndex>>,
    /// `payload_identities[sum][case][position]`: interned payload field IDs.
    pub(super) payload_identities: IdTable<StructuralTypeId, Vec<Vec<TerminalIdentityIndex>>>,
}

#[derive(Clone, Copy)]
pub(super) enum ZeroEligibilityError {
    Invalid(&'static str),
    Callable,
}

/// Refusal for a broken producer handoff or malformed internal table in place
/// lowering. Kept distinct from `RefusalReason::Unsupported` so internal
/// producer defects do not look like unimplemented language features.
pub(super) fn foreign_identity(machine: MachineId, detail: impl Into<String>) -> Refusal {
    Refusal {
        reason: RefusalReason::ForeignIdentity,
        site: terminal_check_tables::RefusalSite::Machine(machine, Construct::Machine),
        source_span: None,
        detail: detail.into(),
        obligation: None,
    }
}

/// Computes whether each declared type allows zero initialization. Records
/// unsupported types lazily so only actual zero operations fail.
pub(super) fn zero_eligibility(
    types: &IdTable<StructuralTypeId, RecordType>,
) -> IdTable<StructuralTypeId, Result<(), ZeroEligibilityError>> {
    use ZeroEligibilityError::{Callable, Invalid};
    pub(super) fn dependencies(
        types: &IdTable<StructuralTypeId, RecordType>,
        id: StructuralTypeId,
    ) -> Result<Vec<StructuralTypeId>, ZeroEligibilityError> {
        let data = types
            .get(id)
            .ok_or(Invalid("zero carrier has no declaration"))?;
        match data.shape {
            StorageShape::TypeParameter(_) => {
                return Err(Invalid(
                    "zero initialization requires a specialized storage type",
                ));
            }
            StorageShape::Opaque | StorageShape::BorrowingOpaque { .. } => {
                return Err(Invalid(
                    "opaque initialization requires boundary-supplied contents",
                ));
            }
            StorageShape::AtomicCell(..) => return Ok(Vec::new()),
            StorageShape::PrimitiveScalar {
                scalar_type: ScalarType::Callable(_),
                ..
            } => return Err(Callable),
            StorageShape::PrimitiveScalar { .. } => return Ok(Vec::new()),
            StorageShape::FixedArray {
                element,
                length: terminal_psi::ArrayExtent::Literal(length),
                ..
            } => {
                return Ok(if length == 0 {
                    Vec::new()
                } else {
                    vec![element]
                });
            }
            StorageShape::FixedArray {
                element,
                length:
                    terminal_psi::ArrayExtent::Parameter { .. }
                    | terminal_psi::ArrayExtent::Application(_),
                qualification: Qualification::NONE,
            } => {
                let element = types
                    .get(element)
                    .ok_or(Invalid("zero carrier has no declaration"))?;
                return if element.requires.is_empty()
                    && matches!(
                        element.shape,
                        StorageShape::PrimitiveScalar {
                            qualification: Qualification::NONE,
                            ..
                        }
                    ) {
                    Ok(Vec::new())
                } else {
                    Err(Invalid(
                        "symbolic array zero requires an ungated scalar element",
                    ))
                };
            }
            StorageShape::FixedArray { .. } => {
                return Err(Invalid("zero array without a closed extent"));
            }
            StorageShape::ByteSequence(_) => {
                return Err(Invalid(
                    "byte view initialization requires actual readable backing",
                ));
            }
            StorageShape::ElementView {
                access: None | Some(StructuralAccess::SharedBorrow),
                ..
            } => return Ok(Vec::new()),
            StorageShape::ElementView { .. } => {
                return Err(Invalid("zero mutable sequence requires actual backing"));
            }
            StorageShape::Reference { .. } => {
                return Err(Invalid("a reference requires an established backing loan"));
            }
            StorageShape::Record(_) | StorageShape::Sum(_) => {}
        }
        let fields = data
            .cases()
            .first()
            .map_or_else(|| data.fields(), |case| case.fields.as_slice());
        let mut children = Vec::new();
        for field in fields {
            if !field.byte_predicates.holds_for(&[]) {
                return Err(Invalid(
                    "byte view initialization requires actual readable backing",
                ));
            }
            match field.value_type {
                ValueType::Rigid(_) => return Err(Invalid("a field of a rigid type")),
                ValueType::Scalar(ScalarType::Callable(_), _) => return Err(Callable),
                ValueType::Scalar(..) => {}
                ValueType::Record(nested, _, _) => {
                    let child = types
                        .get(nested)
                        .ok_or(Invalid("zero carrier has no declaration"))?;
                    if !matches!(child.shape, StorageShape::ByteSequence(carrier) if is_stored_view(carrier))
                    {
                        children.push(nested);
                    }
                }
            }
        }
        Ok(children)
    }
    enum Step {
        Visit(StructuralTypeId),
        Finish(StructuralTypeId, Vec<StructuralTypeId>),
    }
    let mut state = types.map(|_, _| 0u8);
    let mut results = types.map(|_, _| None);
    for root in types.keys() {
        let mut pending = vec![Step::Visit(root)];
        while let Some(step) = pending.pop() {
            match step {
                Step::Visit(id) => {
                    match state.get(id).copied() {
                        Some(2) => continue,
                        Some(1) => {
                            *results.get_mut(id).expect("active declaration exists") =
                                Some(Err(Invalid("zero construction has a recursive carrier")));
                            *state.get_mut(id).expect("active declaration exists") = 2;
                            continue;
                        }
                        Some(_) => {}
                        None => continue,
                    }
                    match dependencies(types, id) {
                        Err(error) => {
                            *results.get_mut(id).unwrap() = Some(Err(error));
                            *state.get_mut(id).unwrap() = 2;
                        }
                        Ok(children) => {
                            *state.get_mut(id).unwrap() = 1;
                            pending.push(Step::Finish(id, children.clone()));
                            pending.extend(children.into_iter().rev().map(Step::Visit));
                        }
                    }
                }
                Step::Finish(id, children) => {
                    if state.get(id) == Some(&2) {
                        continue;
                    }
                    let result = children.into_iter().try_for_each(|child| {
                        results
                            .get(child)
                            .copied()
                            .flatten()
                            .unwrap_or(Err(Invalid("zero carrier has no declaration")))
                    });
                    *results.get_mut(id).unwrap() = Some(result);
                    *state.get_mut(id).unwrap() = 2;
                }
            }
        }
    }
    results.map(|_, result| result.expect("every declared carrier was visited"))
}

/// Module-level structural type table, interned identities, structural domains,
/// and native layout catalog (required by the decoder for every record).
pub(crate) struct Declared<'a> {
    pub records: Records<'a>,
    pub identities: TerminalIdentityTable,
    pub structural_types: Vec<StructuralTypeDeclaration>,
    pub structural_domains: crate::qualifications::StructuralDomains,
    pub native_layouts: NativeLayoutCatalog,
}

/// Every record, including those introduced by an entry contract, has
/// one native layout in declaration order. Nominal identities and
/// realizations are filled in only for authored layouts.
pub(crate) fn natural_record(
    native_layouts: &mut NativeLayoutCatalog,
    id: StructuralTypeId,
    fields: Vec<StructuralFieldDeclaration>,
) -> StructuralTypeShape {
    native_layouts.insert(
        id,
        TerminalIdentityIndex::ABSENT,
        TerminalIdentityIndex::ABSENT,
        TerminalIdentityIndex::ABSENT,
        fields.iter().map(|field| NativeLayoutFieldIdentity {
            field: field.id,
            declaration_identity: TerminalIdentityIndex::ABSENT,
        }),
        [],
    );
    StructuralTypeShape::Record {
        fields,
        storage: StructuralRecordStorage::Packed,
    }
}

/// Builds Terminal Psi declarations for all record types in ID order.
///
/// Copy permission follows the declaration; affine data is never promoted to
/// copyable just because its fields are scalars. `no_code_affine_cleanup` and
/// `descriptor_cleanup` follow `wiki/spec/terminal-psi/structural_access.md`.
///
/// Scalar locals without initializers use primitive structural storage types,
/// declared after the records as copyable with no cleanup or linear claim.
pub(crate) fn declare<'a, 'b>(
    entry: MachineId,
    types: &'a IdTable<StructuralTypeId, RecordType>,
    bodies: &'b IdTable<MachineId, Body>,
    signatures: impl Iterator<Item = &'b Signature>,
    byte_domains: &[crate::body::SourceByteDomain],
    typed_source: Option<&crate::source_state::TypedTrees>,
    mut identities: TerminalIdentityTableBuilder,
) -> Checked<Declared<'a>> {
    let mut field_identities = IdTable::default();
    let mut structural_types: Vec<StructuralTypeDeclaration> = Vec::with_capacity(types.len());
    // Tracks transitive linear claims across children; the published flag only
    // marks an intrinsic root claim.
    let mut potential_claims: Vec<bool> = Vec::with_capacity(types.len());
    let mut native_layouts = NativeLayoutCatalog::default();
    let mut payload_identities = IdTable::default();
    for (id, record) in types.iter() {
        let mut declare_fields = |declared: &[RecordField], case: Option<usize>| {
            let mut indexes = Vec::with_capacity(declared.len());
            let mut fields = Vec::with_capacity(declared.len());
            for field in declared {
                let identity = identities.intern(&field.identity);
                indexes.push(identity);
                let mut inline_carrier = None;
                let field_type = match field.value_type {
                    // The reader rejects data types with rigid fields.
                    ValueType::Rigid(_) => {
                        return Err(foreign_identity(
                            entry,
                            "rigid field reached structural type declaration",
                        ));
                    }
                    ValueType::Scalar(scalar_type, _) => StructuralFieldType::Scalar(scalar_type),
                    ValueType::Record(nested, _, _) => {
                        // Data types may only reference earlier types (acyclic dependency order).
                        if nested.get() >= id.get() {
                            return Err(foreign_identity(
                                entry,
                                "record field of a later record type",
                            ));
                        }
                        // Shared byte views use inline byte fields; mutable views
                        // use structural descriptors to preserve affine ownership.
                        match types.get(nested).map(|row| &row.shape) {
                            Some(crate::StorageShape::AtomicCell(cell, _)) => {
                                inline_carrier = Some(nested);
                                StructuralFieldType::from(*cell)
                            }
                            Some(crate::StorageShape::ByteSequence(carrier))
                                if is_stored_view(*carrier) =>
                            {
                                // Keep the view type so copies retain its valid region.
                                inline_carrier = Some(nested);
                                // Keep domain predicates on the field type to check stores.
                                if field.byte_predicates.is_empty() {
                                    StructuralFieldType::ByteSequence(*carrier)
                                } else {
                                    StructuralFieldType::PredicateByteSequence {
                                        carrier: *carrier,
                                        predicates: field.byte_predicates,
                                    }
                                }
                            }
                            Some(crate::StorageShape::ByteSequence(
                                terminal_psi::ByteSequenceCarrier::BorrowedView {
                                    access: Some(StructuralAccess::MutableBorrow),
                                },
                            )) if field.byte_predicates.is_empty()
                                && field.value_type.qualification() == Qualification::NONE =>
                            {
                                StructuralFieldType::Structural(nested)
                            }
                            Some(crate::StorageShape::ByteSequence(_)) => {
                                return Err(refuse(
                                    entry,
                                    Construct::Machine,
                                    Unserved::Type("stored view that is not a shared byte view"),
                                ));
                            }
                            _ => StructuralFieldType::Structural(nested),
                        }
                    }
                };
                fields.push(StructuralFieldDeclaration {
                    declaration_identity: Default::default(),
                    inline_carrier,
                    id: field.id,
                    identity,
                    relevance: language_core::BindingRelevance::Relevant,
                    field_type,
                    storage: None,
                });
            }
            // Keep erased fields in source order with their normalized type ID
            // (contracts.md). They have no storage and are omitted from `indexes`.
            for erased in record.erased.iter().filter(|erased| erased.case == case) {
                let row = StructuralFieldDeclaration {
                    declaration_identity: Default::default(),
                    inline_carrier: None,
                    id: erased.id,
                    identity: identities.intern(&erased.identity),
                    relevance: language_core::BindingRelevance::Erased,
                    field_type: StructuralFieldType::Erased {
                        type_identity: identities.intern(&erased.type_identity),
                        scalar: (!erased.evidence)
                            .then(|| erased.value_type.scalar())
                            .flatten(),
                    },
                    storage: None,
                };
                fields.insert(erased.position.min(fields.len()), row);
            }
            Ok((indexes, fields))
        };
        let (indexes, fields) = declare_fields(record.fields(), None)?;
        let mut case_indexes = Vec::with_capacity(record.cases().len());
        let mut cases = Vec::with_capacity(record.cases().len());
        for (position, case) in record.cases().iter().enumerate() {
            let (indexes, fields) = declare_fields(&case.fields, Some(position))?;
            case_indexes.push(indexes);
            cases.push((case, fields));
        }
        field_identities.push(indexes);
        payload_identities.push(case_indexes);
        let shape = match &record.shape {
            crate::StorageShape::AtomicCell(cell, _) => StructuralTypeShape::AtomicCell(*cell),
            crate::StorageShape::Opaque => StructuralTypeShape::Opaque,
            crate::StorageShape::BorrowingOpaque { lifetime_count } => {
                StructuralTypeShape::BorrowingOpaque {
                    lifetime_count: *lifetime_count,
                }
            }
            crate::StorageShape::TypeParameter(_) => StructuralTypeShape::TypeParameter,
            crate::StorageShape::Record(_) => natural_record(&mut native_layouts, id, fields),
            crate::StorageShape::Sum(_) => StructuralTypeShape::Sum {
                cases: cases
                    .into_iter()
                    .map(|(case, fields)| StructuralCaseDeclaration {
                        declaration_identity: Default::default(),
                        id: case.id,
                        identity: identities.intern(&case.identity),
                        fields,
                    })
                    .collect(),
            },
            crate::StorageShape::FixedArray {
                element, length, ..
            } => {
                if element.get() >= id.get() {
                    return Err(foreign_identity(
                        entry,
                        "array element has no earlier storage type",
                    ));
                }
                StructuralTypeShape::FixedArray {
                    element: *element,
                    length: *length,
                }
            }
            crate::StorageShape::PrimitiveScalar { scalar_type, .. } => {
                StructuralTypeShape::PrimitiveScalar(*scalar_type)
            }
            crate::StorageShape::ByteSequence(carrier) => {
                StructuralTypeShape::ByteSequence(*carrier)
            }
            crate::StorageShape::Reference { referent, access } => {
                if types.get(*referent).is_none() {
                    return Err(foreign_identity(
                        entry,
                        "reference without its exact referent declaration",
                    ));
                }
                StructuralTypeShape::Reference {
                    referent: *referent,
                    access: *access,
                }
            }
            crate::StorageShape::ElementView {
                element, access, ..
            } => {
                if element.get() >= id.get() {
                    return Err(foreign_identity(
                        entry,
                        "sequence with an unresolved element",
                    ));
                }
                StructuralTypeShape::ElementView {
                    element: *element,
                    access: *access,
                }
            }
        };
        let mut children = shape
            .direct_fields()
            .unwrap_or(&[])
            .iter()
            .chain(
                shape
                    .sum_cases()
                    .unwrap_or(&[])
                    .iter()
                    .flat_map(|case| &case.fields),
            )
            .filter_map(|field| match field.field_type {
                StructuralFieldType::Structural(child) => Some(child),
                _ => None,
            })
            .collect::<Vec<_>>();
        if let StructuralTypeShape::FixedArray { element, length } = &shape
            && length.literal() != Some(0)
        {
            children.push(*element);
        }
        // A type parameter bound limits uses but does not guarantee its
        // unknown contents lack linear claims or executable cleanup.
        let parameter = matches!(shape, StructuralTypeShape::TypeParameter);
        let mut contains_claim = parameter && !record.is_copyable();
        let mut no_code = !parameter
            && record.multiplicity != StructuralMultiplicity::Linear
            && record.cleanup.is_none();
        let mut descriptor_cleanup = no_code;
        for child in children {
            let raw = usize::try_from(child.get() - 1)
                .map_err(|_| foreign_identity(entry, "cleanup child identity"))?;
            let child = structural_types.get(raw).ok_or_else(|| {
                foreign_identity(entry, "cleanup child declaration is not established")
            })?;
            contains_claim |= potential_claims[raw];
            no_code &= child.no_code_affine_cleanup;
            descriptor_cleanup &= child.descriptor_cleanup;
        }
        // Bounded owned bytes are only ever an activation claim's backing,
        // which the claim alone releases: no descriptor cleanup retires it
        // (resources/activation_storage.md, "Custody").
        if matches!(
            shape,
            StructuralTypeShape::ByteSequence(
                terminal_psi::ByteSequenceCarrier::BoundedOwned { .. }
            )
        ) {
            descriptor_cleanup = false;
        }
        // Keep member claims for composites; only declared linear leaves create
        // new intrinsic claims (never generated arrays or borrowed descriptors).
        let owns_linear_claim = terminal_semantics::owned_structure::intrinsic_claim_required(
            record.multiplicity,
            &shape,
            contains_claim,
        );
        potential_claims.push(owns_linear_claim || contains_claim);
        let nominal_cleanup =
            record
                .cleanup
                .as_ref()
                .map(|cleanup| terminal_psi::NominalCleanupSelection {
                    declaration: terminal_psi::NominalDeclarationIdentity::new(
                        identities.intern(&cleanup.declaration_identity),
                    ),
                    cleanup_machine: cleanup.machine,
                });
        structural_types.push(StructuralTypeDeclaration {
            declaration_identity: if parameter {
                identities.intern(&record.identity)
            } else {
                Default::default()
            },
            requires: record.requires.clone(),
            quotient_carrier: None,
            id,
            identity: identities.intern(&record.identity),
            owns_linear_claim,
            multiplicity: record.multiplicity,
            no_code_affine_cleanup: no_code,
            descriptor_cleanup,
            has_erased_lifetimes: record.has_erased_lifetimes,
            nominal_cleanup,
            shape,
            scalar_restriction: None,
        });
    }
    // Declare each scalar storage type once. Locals need storage for zero
    // initialization, borrows, or control-flow assignments; borrowed parameters
    // refer to caller storage.
    let mut homes: Vec<ScalarHomeDemand<'_>> = Vec::new();
    for signature in signatures {
        for borrowed in &signature.borrowed {
            if !signature.is_erased(borrowed.position)
                && let Some(value_type @ ValueType::Scalar(..)) =
                    signature.parameters.get(borrowed.position).copied()
            {
                homes.push(ScalarHomeDemand {
                    value_type,
                    identity: borrowed.home.as_ref(),
                    slot: None,
                });
            }
        }
    }
    for (machine, body) in bodies.iter() {
        for statement in &body.statements {
            statement_homes(statement, &body.slots, &mut |value_type, identity, slot| {
                homes.push(ScalarHomeDemand {
                    value_type,
                    identity,
                    slot: slot.map(|slot| (machine, slot)),
                });
            });
        }
    }
    let mut primitives: Vec<(ValueType, String, StructuralTypeId)> = types
        .iter()
        .filter_map(|(id, row)| match row.shape {
            crate::StorageShape::PrimitiveScalar {
                scalar_type,
                qualification,
            } => Some((
                ValueType::Scalar(scalar_type, qualification),
                row.identity.clone(),
                id,
            )),
            _ => None,
        })
        .collect();
    let mut slot_homes = bodies.map(|_, _| Vec::new());
    for ScalarHomeDemand {
        value_type,
        identity,
        slot,
    } in homes
    {
        let Some(home) = identity else {
            return Err(foreign_identity(
                entry,
                "scalar home without a type identity",
            ));
        };
        let scalar_type = value_type
            .scalar()
            .ok_or_else(|| foreign_identity(entry, "a primitive home without a scalar type"))?;
        let has_qualified_record = types.iter().any(|(_, row)| {
            row.identity == *home
                && matches!(
                    row.shape,
                    crate::StorageShape::PrimitiveScalar {
                        scalar_type: row_scalar,
                        qualification,
                    } if row_scalar == scalar_type && !qualification.is_none()
                )
        });
        let home_value_type = if !has_qualified_record
            && (types.iter().any(|(_, row)| {
                row.identity == *home
                    && matches!(
                        row.shape,
                        crate::StorageShape::PrimitiveScalar {
                            scalar_type: row_scalar,
                            qualification: crate::body::Qualification::NONE,
                        } if row_scalar == scalar_type
                    )
            }) || primitives.iter().all(|(_, identity, _)| identity != home))
        {
            ValueType::plain(scalar_type)
        } else {
            value_type
        };
        let mut matching = primitives
            .iter()
            .filter(|(_, identity, _)| identity == home);
        let home_type = if let Some((known, _, declared)) = matching.next() {
            if matching.next().is_some()
                || (*known != home_value_type
                    && !(home_value_type.scalar() == Some(scalar_type)
                        && !has_qualified_record
                        && *known == ValueType::plain(scalar_type)))
            {
                return Err(foreign_identity(
                    entry,
                    "a scalar home identity has conflicting declarations",
                ));
            }
            *declared
        } else {
            let declared =
                declare_scalar_type(&mut structural_types, identities.intern(home), scalar_type)
                    .map_err(|reason| foreign_identity(entry, reason))?;
            primitives.push((home_value_type, home.clone(), declared));
            declared
        };
        if let Some((machine, slot)) = slot {
            let body = terminal_check_tables::row(bodies, machine, entry, Construct::Machine)?;
            let invalid = || foreign_identity(machine, "a scalar slot has conflicting home types");
            if body.slots.get(slot) != Some(&value_type) {
                return Err(invalid());
            }
            let slots = slot_homes.get_mut(machine).ok_or_else(invalid)?;
            if slots.len() <= slot {
                slots.resize(slot + 1, None);
            }
            if slots[slot]
                .replace(home_type)
                .is_some_and(|earlier| earlier != home_type)
            {
                return Err(invalid());
            }
        }
    }
    let mut structural_domains = Vec::<StructuralDomainDeclaration>::new();
    let mut domain_bindings = Vec::new();
    let mut semantic_domains = Vec::<(TerminalIdentityIndex, DomainSemanticId)>::new();
    for source in byte_domains {
        let unavailable = |reason| foreign_identity(entry, reason);
        let typed =
            typed_source.ok_or_else(|| unavailable("byte domain has no retained source owner"))?;
        let definition = typed
            .domain_definition_for_instance(source.source.declaration, source.source.identity)
            .ok_or_else(|| unavailable("byte domain lost its exact theory"))?;
        if crate::source_state::byte_predicates::byte_slice_domain_predicate(typed, definition)
            .map(|(_, predicate)| predicate)
            != Some(source.predicate)
            || !terminal_semantics::byte_predicate_carrier(structural_types.iter(), source.carrier)
        {
            return Err(unavailable(
                "byte domain does not match its source predicate and carrier",
            ));
        }
        if domain_bindings
            .iter()
            .any(|(owner, carrier, _)| *owner == source.source && *carrier == source.carrier)
        {
            return Err(unavailable(
                "byte domain repeats its source and carrier declaration",
            ));
        }
        let sources = typed
            .symbols
            .toolchain_source_identities()
            .or_else(|error| {
                if identities.is_invocation_scoped() {
                    Ok(&[][..])
                } else {
                    Err(error)
                }
            })
            .map_err(|detail| {
                foreign_identity(entry, format!("byte domain source identity: {detail}"))
            })?;
        let declaration =
            crate::qualifications::domain_identity(typed, sources, source.source, &mut identities)
                .map_err(unavailable)?;
        let semantic_domain = match semantic_domains
            .iter()
            .find(|(known, _)| *known == declaration)
        {
            Some((_, id)) => *id,
            None => {
                let id = u64::try_from(semantic_domains.len())
                    .ok()
                    .and_then(|count| count.checked_add(1))
                    .and_then(DomainSemanticId::new)
                    .ok_or_else(|| unavailable("semantic byte domain identity overflow"))?;
                semantic_domains.push((declaration, id));
                id
            }
        };
        let carrier = structural_types
            .iter()
            .find(|row| row.id == source.carrier)
            .ok_or_else(|| unavailable("byte domain lost its carrier declaration"))?;
        let identity = byte_domain_identity(&mut identities, declaration, carrier.identity)
            .map_err(unavailable)?;
        if structural_domains
            .iter()
            .any(|row| row.identity == identity)
        {
            return Err(unavailable(
                "byte domains have competing qualified identities",
            ));
        }
        let id = u64::try_from(structural_domains.len())
            .ok()
            .and_then(|count| count.checked_add(1))
            .and_then(StructuralDomainId::new)
            .ok_or_else(|| unavailable("structural byte domain identity overflow"))?;
        let subject = PlaceId::new(1).expect("1 is nonzero");
        let subject_owner = typed
            .closed_data_definition(definition.target_type)
            .map_or(definition.symbol, |subject| subject.symbol);
        let subject_identity = crate::source_state::reflection::construction::schema_type_identity(
            typed,
            definition.target_type,
            subject_owner,
        )
        .map_err(|_| unavailable("byte domain lost its exact selected subject application"))?;
        structural_domains.push(StructuralDomainDeclaration {
            subject_identity: identities.intern(&subject_identity),
            // The access-plan publisher binds saved rules after callable declarations exist.
            access_policy: None,
            required_memberships: Some(Vec::new()),
            complete_predicate_theory: true,
            predicate: Some(StructuralDomainPredicate {
                subject,
                proposition: semantic_vocabulary::Proposition::Equal(
                    semantic_vocabulary::ScalarTerm::ByteSequencePredicate {
                        predicate: source.predicate,
                        root: subject,
                        path: Vec::new(),
                    },
                    semantic_vocabulary::ScalarTerm::Boolean(true),
                ),
            }),
            id,
            semantic_domain,
            identity,
            carrier: source.carrier,
            content_projection: None,
            byte_predicate: Some(source.predicate),
            establishment_routes: None,
        });
        domain_bindings.push((source.source, source.carrier, id));
    }
    // Pick one canonical plain primitive type per scalar so references to
    // scalar fields capture existing field storage instead of creating new types.
    let mut primitive_carriers = PrimitiveCarrierMap::default();
    for declaration in &structural_types {
        if let StructuralTypeShape::PrimitiveScalar(scalar) = declaration.shape
            && declaration.scalar_restriction.is_none()
            && declaration.requires.is_empty()
            && declaration.is_copyable()
            && !declaration.owns_linear_claim
            && declaration.no_code_affine_cleanup
            && declaration.descriptor_cleanup
        {
            primitive_carriers.record_min(scalar, declaration.id);
        }
    }
    if !primitive_carriers.is_empty() {
        for declaration in &mut structural_types {
            let (fields, cases): (
                &mut [StructuralFieldDeclaration],
                &mut [StructuralCaseDeclaration],
            ) = match &mut declaration.shape {
                StructuralTypeShape::Record { fields, .. } => (fields, &mut []),
                StructuralTypeShape::Sum { cases } => (&mut [], cases),
                StructuralTypeShape::Mixed { fields, cases, .. } => (fields, cases),
                _ => continue,
            };
            for field in fields
                .iter_mut()
                .chain(cases.iter_mut().flat_map(|case| &mut case.fields))
            {
                if field.inline_carrier.is_none()
                    && let StructuralFieldType::Scalar(scalar) = field.field_type
                {
                    field.inline_carrier = primitive_carriers.get(scalar);
                }
            }
        }
    }
    Ok(Declared {
        records: Records {
            field_openings: Default::default(),
            types,
            zero_eligibility: zero_eligibility(types),
            inhabitation: terminal_semantics::inhabitation::Inhabitation::prepare(
                &crate::body::inhabitation::SourceContracts(types),
            )
            .map_err(|_| {
                foreign_identity(entry, "incomplete declared type contracts for emptiness")
            })?,
            primitives,
            slot_homes,
            field_identities,
            payload_identities,
        },
        identities: identities.build(),
        structural_types,
        structural_domains: crate::qualifications::StructuralDomains {
            declarations: structural_domains,
            source_bindings: domain_bindings,
        },
        native_layouts,
    })
}

pub(crate) fn byte_domain_identity(
    identities: &mut TerminalIdentityTableBuilder,
    declaration: TerminalIdentityIndex,
    carrier: TerminalIdentityIndex,
) -> Result<TerminalIdentityIndex, &'static str> {
    let family = identities
        .text(declaration)
        .filter(|text| !text.is_empty())
        .ok_or("byte domain has no declaration identity")?;
    let carrier_text = identities
        .text(carrier)
        .filter(|text| !text.is_empty())
        .ok_or("byte domain has no carrier identity")?;
    // Length prefixes keep separators in source or region names unambiguous.
    let text = StructuralDomainDeclaration::carrier_qualified_identity(
        &format!("{}:{family}", family.len()),
        &format!("{}:{carrier_text}", carrier_text.len()),
    );
    if identities.as_table().is_invocation_local(declaration)
        || identities.as_table().is_invocation_local(carrier)
    {
        identities.intern_invocation_local(&text)
    } else {
        Ok(identities.intern(&text))
    }
}

/// Returns true for shared borrowed byte views stored inline as fields.
pub(super) fn is_stored_view(carrier: terminal_psi::ByteSequenceCarrier) -> bool {
    carrier
        == terminal_psi::ByteSequenceCarrier::BorrowedView {
            access: Some(StructuralAccess::SharedBorrow),
        }
}

// Publishes a primitive scalar storage type once. Rejects any existing type
// with the same identity but a different shape.
pub(crate) fn declare_scalar_type(
    types: &mut Vec<StructuralTypeDeclaration>,
    identity: TerminalIdentityIndex,
    scalar_type: ScalarType,
) -> Result<StructuralTypeId, &'static str> {
    if identity.is_absent() {
        return Err("primitive structural type has no exact identity");
    }
    let mut matching = types
        .iter()
        .filter(|declared| declared.identity == identity);
    if let Some(declared) = matching.next() {
        if matching.next().is_some()
            || declared.shape != StructuralTypeShape::PrimitiveScalar(scalar_type)
        {
            return Err("primitive structural type has ambiguous or different storage");
        }
        return Ok(declared.id);
    }
    append_scalar_type(types, identity, scalar_type)
}

fn append_scalar_type(
    types: &mut Vec<StructuralTypeDeclaration>,
    identity: TerminalIdentityIndex,
    scalar_type: ScalarType,
) -> Result<StructuralTypeId, &'static str> {
    let ordinal = u64::try_from(types.len())
        .ok()
        .and_then(|length| length.checked_add(1))
        .ok_or("structural type identity overflow")?;
    let id = StructuralTypeId::new(ordinal).ok_or("structural type identity overflow")?;
    types.push(StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        requires: Vec::new(),
        quotient_carrier: None,
        id,
        identity,
        owns_linear_claim: false,
        multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
        no_code_affine_cleanup: true,
        descriptor_cleanup: true,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape: StructuralTypeShape::PrimitiveScalar(scalar_type),
        scalar_restriction: None,
    });
    Ok(id)
}

struct ScalarHomeDemand<'b> {
    value_type: ValueType,
    identity: Option<&'b String>,
    slot: Option<(MachineId, usize)>,
}

/// Collect the scalar places a statement needs and the bindings that own them.
fn statement_homes<'b>(
    statement: &'b Statement,
    slots: &[ValueType],
    homes: &mut impl FnMut(ValueType, Option<&'b String>, Option<usize>),
) {
    match statement {
        Statement::Observe { value, home, .. } => {
            if let (Some(home), Some(value_type @ ValueType::Scalar(..))) = (home, value.result) {
                let slot = match value.kind {
                    ExpressionKind::Slot(slot) => Some(slot),
                    _ => None,
                };
                homes(value_type, Some(home), slot);
            }
            expression_homes(value, slots, homes);
        }
        Statement::Bind { value, .. }
        | Statement::Decompose { subject: value }
        | Statement::ProveCase { subject: value, .. }
        | Statement::Evaluate {
            expression: value, ..
        } => expression_homes(value, slots, homes),
        Statement::Store {
            slot_home,
            destination,
            value,
            ..
        } => {
            if let (Some(home), ExpressionKind::Slot(slot), Some(value_type)) =
                (slot_home, &destination.kind, destination.result)
            {
                homes(value_type, Some(home), Some(*slot));
            }
            expression_homes(destination, slots, homes);
            expression_homes(value, slots, homes);
        }
        Statement::RegisterAccess { inputs, .. } => {
            for input in inputs {
                expression_homes(input, slots, homes);
            }
        }
        Statement::GlobalDescriptorTable { operand, .. } | Statement::FxState { operand, .. } => {
            expression_homes(operand, slots, homes);
        }
        Statement::PrivilegeExit {
            operands,
            frame,
            restored_registers,
            ..
        } => {
            for operand in operands {
                expression_homes(operand, slots, homes);
            }
            if let Some((frame_expr, _)) = frame {
                expression_homes(frame_expr, slots, homes);
            }
            if let Some((regs_expr, _)) = restored_registers {
                expression_homes(regs_expr, slots, homes);
            }
        }
        // An uninitialized scalar local allocates its own storage.
        Statement::AssemblyAdjacent { .. } | Statement::AssemblyRegister { .. } => {}
        Statement::AssemblyGraph { blocks, .. } => {
            for block in blocks {
                for statement in &block.statements {
                    statement_homes(statement, slots, homes);
                }
            }
        }
        Statement::Declare { slot, home, .. } => {
            if let Some(value_type @ ValueType::Scalar(..)) = slots.get(*slot).copied() {
                homes(value_type, home.as_ref(), None);
            }
        }
        Statement::Witness { .. } | Statement::CaptureReference { .. } => {}
        Statement::Dispatch {
            subject,
            arms,
            default,
            ..
        } => {
            expression_homes(subject, slots, homes);
            for (selector, arm, _) in arms {
                if let Some(condition) = selector.condition.as_deref() {
                    expression_homes(condition, slots, homes);
                }
                target_homes(arm, slots, homes);
            }
            if let Some((arm, _)) = default {
                target_homes(arm, slots, homes);
            }
        }
        Statement::Arm { guard, target, .. } => {
            if let Some(guard) = guard.condition() {
                expression_homes(guard, slots, homes);
            }
            target_homes(target, slots, homes);
        }
    }
}

fn target_homes<'b>(
    target: &'b Target,
    slots: &[ValueType],
    homes: &mut impl FnMut(ValueType, Option<&'b String>, Option<usize>),
) {
    if let Target::Value(value) | Target::AssemblyReturn(_, value) = target {
        expression_homes(value, slots, homes);
    }
}

fn expression_homes<'b>(
    expression: &'b Expression,
    slots: &[ValueType],
    homes: &mut impl FnMut(ValueType, Option<&'b String>, Option<usize>),
) {
    match &expression.kind {
        ExpressionKind::TheoremApplication { .. } | ExpressionKind::Applied { .. } => {}
        ExpressionKind::Atomic(operation) => {
            for operand in operation.inputs() {
                expression_homes(operand, slots, homes);
            }
        }
        ExpressionKind::RegisterAccess { inputs, .. } => {
            for input in inputs {
                expression_homes(input, slots, homes);
            }
        }
        ExpressionKind::DescriptorControl(operation) => {
            for (input, _) in operation.inputs() {
                expression_homes(input, slots, homes);
            }
        }
        ExpressionKind::SavedSubject(_)
        | ExpressionKind::Integer(_)
        | ExpressionKind::WideInteger(_)
        | ExpressionKind::Float(_)
        | ExpressionKind::ErasedApplication(_)
        | ExpressionKind::ScalarApplication { .. }
        | ExpressionKind::ByteLiteral(_)
        | ExpressionKind::MachineValue { .. }
        | ExpressionKind::NativeCodeLayout { .. }
        | ExpressionKind::MachineAddress { .. }
        | ExpressionKind::Zero
        | ExpressionKind::Boolean(_)
        | ExpressionKind::CpuSupports(_)
        | ExpressionKind::Slot(_) => {}
        ExpressionKind::Borrow { place, home, .. }
        | ExpressionKind::StorageLocation { place, home, .. } => {
            if let (Some(home), Some(value_type @ ValueType::Scalar(..))) = (home, place.result) {
                let slot = match place.kind {
                    ExpressionKind::Slot(slot) => Some(slot),
                    _ => None,
                };
                homes(value_type, Some(home), slot);
            }
            expression_homes(place, slots, homes);
        }
        ExpressionKind::NativeBorrow {
            operand,
            element_count,
            ..
        } => {
            expression_homes(operand, slots, homes);
            if let Some(count) = element_count {
                expression_homes(count, slots, homes);
            }
        }
        ExpressionKind::OwnedTemporary { value: operand, .. }
        | ExpressionKind::Not(operand)
        | ExpressionKind::BitwiseNot(operand)
        | ExpressionKind::IntegerBitOp { operand, .. }
        | ExpressionKind::Cast(operand)
        | ExpressionKind::Requalify(operand)
        | ExpressionKind::Establish { operand, .. }
        | ExpressionKind::RequireValueIndices { operand, .. }
        | ExpressionKind::EstablishActivationClaim {
            committed: operand, ..
        }
        | ExpressionKind::ReleaseActivationClaim { claim: operand }
        | ExpressionKind::EstablishAccessReference { place: operand, .. }
        | ExpressionKind::Referent(operand)
        | ExpressionKind::Field { base: operand, .. }
        | ExpressionKind::CollectionView { base: operand, .. }
        | ExpressionKind::CollectionFixedArray { base: operand, .. }
        | ExpressionKind::CollectionMeasure { base: operand, .. }
        | ExpressionKind::ByteSequencePredicate { base: operand, .. }
        | ExpressionKind::Payload { base: operand, .. }
        | ExpressionKind::IsCase {
            subject: operand, ..
        } => expression_homes(operand, slots, homes),
        ExpressionKind::CpuHint {
            operands: elements, ..
        }
        | ExpressionKind::PackedInteger {
            operands: elements, ..
        }
        | ExpressionKind::Array { elements } => {
            for element in elements {
                expression_homes(element, slots, homes);
            }
        }
        ExpressionKind::CollectionSubslice {
            base, start, end, ..
        } => {
            for operand in std::iter::once(base.as_ref())
                .chain(start.as_deref())
                .chain(end.as_deref())
            {
                expression_homes(operand, slots, homes);
            }
        }
        ExpressionKind::Index { base, index, .. }
        | ExpressionKind::ByteElement { base, index, .. }
        | ExpressionKind::ByteWordLoad { base, index, .. } => {
            expression_homes(base, slots, homes);
            expression_homes(index, slots, homes);
        }
        ExpressionKind::ByteWordStore {
            base, index, value, ..
        } => {
            expression_homes(base, slots, homes);
            expression_homes(index, slots, homes);
            expression_homes(value, slots, homes);
        }
        ExpressionKind::Record { fields, .. } | ExpressionKind::Case { fields, .. } => {
            for (_, operand) in fields {
                expression_homes(operand, slots, homes);
            }
        }
        ExpressionKind::Block {
            statements, value, ..
        } => {
            for statement in statements {
                statement_homes(statement, slots, homes);
            }
            if let Some(value) = value {
                expression_homes(value, slots, homes);
            }
        }
        ExpressionKind::Match {
            subjects,
            arms,
            default,
            ..
        } => {
            for subject in subjects {
                expression_homes(&subject.value, slots, homes);
            }
            for (selector, arm) in arms {
                if let Some(condition) = selector.test() {
                    expression_homes(condition, slots, homes);
                }
                expression_homes(arm, slots, homes);
            }
            if let Some(arm) = default {
                expression_homes(arm, slots, homes);
            }
        }
        ExpressionKind::TestMembership {
            subject: left,
            predicate: right,
            ..
        }
        | ExpressionKind::Strict { left, right, .. }
        | ExpressionKind::ShortCircuit { left, right, .. } => {
            expression_homes(left, slots, homes);
            expression_homes(right, slots, homes);
        }
        ExpressionKind::Call {
            callee, arguments, ..
        } => {
            if let crate::body::CallTarget::Selected { callable, .. } = callee {
                expression_homes(callable, slots, homes);
            }
            for argument in arguments {
                expression_homes(argument, slots, homes);
            }
        }
    }
}

/// Maps source borrow access to structural access on the borrowed place.
pub(crate) fn borrowed_access(access: language_core::ReferenceAccess) -> StructuralAccess {
    match access {
        language_core::ReferenceAccess::Shared => StructuralAccess::SharedBorrow,
        language_core::ReferenceAccess::Mutable => StructuralAccess::MutableBorrow,
        language_core::ReferenceAccess::WriteOnly => StructuralAccess::WriteOnlyBorrow,
    }
}

impl Records<'_> {
    /// Collects all domain memberships carried by `record` and its fields.
    /// Per `wiki/spec/language/dependent_values.md` ("A data declaration's field
    /// qualifications and `requires` clauses define its default domain"), field
    /// domains attach to every place of the owning record.
    pub(super) fn value_memberships(
        &self,
        record: StructuralTypeId,
        qualification: Qualification,
        qualifications: &crate::qualifications::Qualifications,
        machine: MachineId,
    ) -> Checked<Memberships> {
        let mut memberships = Memberships::default();
        self.collect_memberships(
            record,
            qualification,
            &mut Vec::new(),
            qualifications,
            machine,
            &mut memberships,
        )?;
        if memberships.1.len() > 1 {
            if !memberships.1.is_sorted() {
                memberships.1.sort_unstable();
            }
            memberships.1.dedup();
        }
        Ok(memberships)
    }

    pub(super) fn collect_memberships(
        &self,
        record: StructuralTypeId,
        qualification: Qualification,
        prefix: &mut Vec<StructuralPathSegment>,
        qualifications: &crate::qualifications::Qualifications,
        machine: MachineId,
        memberships: &mut Memberships,
    ) -> Checked<()> {
        // Guard against malformed cyclic type tables.
        if prefix.len() > 2 * self.types.len() + 2 {
            return Err(foreign_identity(
                machine,
                "data type contains itself by value",
            ));
        }
        // Primitive scalar storage types live in `self.primitives` and have no fields.
        if self.types.get(record).is_none() && self.is_primitive_home(record) {
            let domains = qualifications.structural(machine, record, qualification)?;
            if prefix.is_empty() {
                memberships.0.extend(domains);
            } else {
                memberships.1.extend(domains.into_iter().map(|domain| {
                    terminal_psi::StructuralPathQualification {
                        path: prefix.clone(),
                        domain,
                    }
                }));
            }
            return Ok(());
        }
        let declaration =
            terminal_check_tables::row(self.types, record, machine, Construct::Machine)?;
        // Reference qualifications apply to the referent path (along with any
        // field qualifications on the referent). Byte descriptors keep their
        // domain memberships here while byte predicates are checked separately.
        if let StorageShape::Reference { referent, .. } = declaration.shape {
            if let Some((value_type, _)) = self.primitive_types().find(|(_, id)| *id == referent)
                && !value_type.qualification().is_none()
            {
                // Qualified primitive storage must match the reference qualification.
                if value_type.qualification() != qualification {
                    return Err(foreign_identity(
                        machine,
                        "scalar reference differs from its qualified referent storage",
                    ));
                }
                return Ok(());
            }
            prefix.push(StructuralPathSegment::Referent);
            self.collect_memberships(
                referent,
                qualification,
                prefix,
                qualifications,
                machine,
                memberships,
            )?;
            prefix.pop();
            return Ok(());
        }
        let mut domains = qualifications.structural(machine, record, qualification)?;
        if let StorageShape::PrimitiveScalar {
            scalar_type,
            qualification: elem_qual,
        } = declaration.shape
            && let Some(policy) = elem_qual.policy
            && let Some(policy_domain) =
                qualifications.policy_structural_domain(record, scalar_type, policy)
            && !domains.contains(&policy_domain)
        {
            domains.push(policy_domain);
            domains.sort_unstable();
        }
        if prefix.is_empty() {
            memberships.0.extend(domains);
        } else {
            memberships.1.extend(domains.into_iter().map(|domain| {
                terminal_psi::StructuralPathQualification {
                    path: prefix.clone(),
                    domain,
                }
            }));
        }
        if let StorageShape::FixedArray {
            element,
            qualification,
            ..
        }
        | StorageShape::ElementView {
            element,
            qualification,
            ..
        } = declaration.shape
        {
            prefix.push(StructuralPathSegment::AllElements);
            self.collect_memberships(
                element,
                qualification,
                prefix,
                qualifications,
                machine,
                memberships,
            )?;
            prefix.pop();
        }
        let mut members: Vec<(
            Option<StructuralCaseId>,
            &RecordField,
            TerminalIdentityIndex,
        )> = Vec::new();
        let missing = || foreign_identity(machine, "a field has no declared identity");
        for (position, field) in declaration.fields().iter().enumerate() {
            let identity = terminal_check_tables::row(
                &self.field_identities,
                record,
                machine,
                Construct::Machine,
            )?
            .get(position)
            .copied()
            .ok_or_else(missing)?;
            members.push((None, field, identity));
        }
        for (ordinal, case) in declaration.cases().iter().enumerate() {
            for (position, field) in case.fields.iter().enumerate() {
                let identity = terminal_check_tables::row(
                    &self.payload_identities,
                    record,
                    machine,
                    Construct::Machine,
                )?
                .get(ordinal)
                .and_then(|fields| fields.get(position))
                .copied()
                .ok_or_else(missing)?;
                members.push((Some(case.id), field, identity));
            }
        }
        for (case, field, identity) in members {
            let ValueType::Record(inner, qualification, _) = field.value_type else {
                continue;
            };
            let depth = prefix.len();
            if let Some(case) = case {
                prefix.push(StructuralPathSegment::Case(case));
            }
            prefix.push(StructuralPathSegment::Field(identity));
            self.collect_memberships(
                inner,
                qualification,
                prefix,
                qualifications,
                machine,
                memberships,
            )?;
            prefix.truncate(depth);
        }
        Ok(())
    }

    pub(crate) fn primitive_types(
        &self,
    ) -> impl Iterator<Item = (ValueType, StructuralTypeId)> + '_ {
        self.primitives
            .iter()
            .map(|(value_type, _, id)| (*value_type, *id))
    }

    pub(super) fn is_primitive_home(&self, record: StructuralTypeId) -> bool {
        self.primitives
            .iter()
            .any(|(_, _, primitive)| *primitive == record)
    }

    pub(in crate::lower) fn primitive_value_type(
        &self,
        record: StructuralTypeId,
    ) -> Option<ValueType> {
        self.primitives
            .iter()
            .find_map(|(value_type, _, primitive)| (*primitive == record).then_some(*value_type))
    }

    pub(in crate::lower) fn multiplicity(
        &self,
        record: StructuralTypeId,
        machine: MachineId,
    ) -> Checked<StructuralMultiplicity> {
        if self.is_primitive_home(record) {
            return Ok(StructuralMultiplicity::Unrestricted);
        }
        let record = terminal_check_tables::row(self.types, record, machine, Construct::Machine)?;
        Ok(record.multiplicity)
    }
    pub(in crate::lower) fn slot_homes(
        &self,
        member: MachineId,
        machine: MachineId,
    ) -> Checked<&[Option<StructuralTypeId>]> {
        let homes =
            terminal_check_tables::row(&self.slot_homes, member, machine, Construct::Machine)?;
        Ok(homes)
    }

    /// Looks up the published primitive storage type for this scalar source type.
    pub(in crate::lower) fn primitive(
        &self,
        value_type: ValueType,
        identity: Option<&str>,
        machine: MachineId,
    ) -> Checked<StructuralTypeId> {
        let mut matching = self.primitives.iter().filter(|(known, home, _)| {
            Some(home.as_str()) == identity
                && (*known == value_type
                    || (known.scalar() == value_type.scalar() && known.qualification().is_none()))
        });
        let found = matching.next();
        if let Some((_, _, home)) = found
            && matching.next().is_none()
        {
            return Ok(*home);
        }
        Err(Refusal {
            reason: RefusalReason::ForeignIdentity,
            site: terminal_check_tables::RefusalSite::Machine(machine, Construct::Machine),
            source_span: None,
            detail: String::from("a scalar place's exact primitive type is not uniquely declared"),
            obligation: None,
        })
    }
}

const PRIMITIVE_CARRIER_INLINE_LIMIT: usize = 16;

fn scalar_type_hash(scalar_key: ScalarType) -> u64 {
    std::hash::BuildHasher::hash_one(&arena::BuildIndexHasher, scalar_key)
}

#[derive(Default)]
struct PrimitiveCarrierMap {
    entries: Vec<(ScalarType, StructuralTypeId)>,
    slots: Option<Box<[Option<usize>]>>,
}

impl PrimitiveCarrierMap {
    fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    fn find_entry(&self, scalar_key: ScalarType) -> Option<usize> {
        let Some(slots) = self.slots.as_deref() else {
            return self
                .entries
                .iter()
                .position(|(existing_key, _)| *existing_key == scalar_key);
        };
        let slot_mask = slots.len() - 1;
        let mut slot_position = (scalar_type_hash(scalar_key) as usize) & slot_mask;
        loop {
            let entry_index = slots[slot_position]?;
            if self.entries[entry_index].0 == scalar_key {
                return Some(entry_index);
            }
            slot_position = (slot_position + 1) & slot_mask;
        }
    }

    fn rebuild_slots(&mut self, slot_count: usize) {
        let mut slots = vec![None; slot_count].into_boxed_slice();
        let slot_mask = slot_count - 1;
        for (entry_index, (scalar_key, _)) in self.entries.iter().copied().enumerate() {
            let mut slot_position = (scalar_type_hash(scalar_key) as usize) & slot_mask;
            while slots[slot_position].is_some() {
                slot_position = (slot_position + 1) & slot_mask;
            }
            slots[slot_position] = Some(entry_index);
        }
        self.slots = Some(slots);
    }

    fn record_min(&mut self, scalar_key: ScalarType, carrier_type_id: StructuralTypeId) {
        if let Some(entry_index) = self.find_entry(scalar_key) {
            self.entries[entry_index].1 = self.entries[entry_index].1.min(carrier_type_id);
            return;
        }
        let entry_index = self.entries.len();
        self.entries.push((scalar_key, carrier_type_id));
        if let Some(slots) = self.slots.as_deref_mut() {
            if self.entries.len() * 2 >= slots.len() {
                let next_slot_count = (slots.len() * 2).max(32);
                self.rebuild_slots(next_slot_count);
            } else {
                let slot_mask = slots.len() - 1;
                let mut slot_position = (scalar_type_hash(scalar_key) as usize) & slot_mask;
                while slots[slot_position].is_some() {
                    slot_position = (slot_position + 1) & slot_mask;
                }
                slots[slot_position] = Some(entry_index);
            }
        } else if self.entries.len() > PRIMITIVE_CARRIER_INLINE_LIMIT {
            self.rebuild_slots(64);
        }
    }

    fn get(&self, scalar_key: ScalarType) -> Option<StructuralTypeId> {
        let entry_index = self.find_entry(scalar_key)?;
        Some(self.entries[entry_index].1)
    }
}

#[cfg(test)]
mod primitive_carrier_tests {
    use super::*;
    use semantic_vocabulary::CallableContractId;

    #[test]
    fn primitive_carrier_map_tracks_min_type_id_across_rehash() {
        let mut carriers = PrimitiveCarrierMap::default();
        assert!(carriers.is_empty());

        let scalar_bool = ScalarType::Boolean;
        carriers.record_min(scalar_bool, StructuralTypeId::new(20).unwrap());
        carriers.record_min(scalar_bool, StructuralTypeId::new(5).unwrap());
        carriers.record_min(scalar_bool, StructuralTypeId::new(12).unwrap());
        assert_eq!(carriers.get(scalar_bool), StructuralTypeId::new(5));

        for step in 1u64..=30 {
            let scalar = ScalarType::Callable(CallableContractId::new(step).unwrap());
            carriers.record_min(scalar, StructuralTypeId::new(100 + step).unwrap());
            carriers.record_min(scalar, StructuralTypeId::new(50 + step).unwrap());
            carriers.record_min(scalar, StructuralTypeId::new(200 + step).unwrap());
        }
        assert!(carriers.slots.is_some());
        assert_eq!(carriers.get(scalar_bool), StructuralTypeId::new(5));
        for step in 1u64..=30 {
            let scalar = ScalarType::Callable(CallableContractId::new(step).unwrap());
            assert_eq!(carriers.get(scalar), StructuralTypeId::new(50 + step));
        }
        let missing = ScalarType::Callable(CallableContractId::new(999).unwrap());
        assert_eq!(carriers.get(missing), None);
    }
}
