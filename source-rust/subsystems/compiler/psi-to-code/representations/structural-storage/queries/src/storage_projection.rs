// Role: resolves structural projection paths to endpoint types, fixed collection windows, or inline byte/scalar fields.

use semantic_vocabulary::StructuralTypeId;
use terminal_psi::{
    ByteSequenceCarrier, ByteSequencePredicateSet, StructuralPathSegment, StructuralTypeDeclaration,
};
use terminal_semantics::{StructuralDeclarations, borrowed_referent_matches};

#[cfg(test)]
mod tests {
    use super::{StructuralStorageProjection, structural_storage_projection};
    use semantic_vocabulary::{StructuralCaseId, StructuralFieldId, StructuralTypeId};
    use terminal_psi::{
        BindingRelevance, ByteSequenceCarrier, ByteSequencePredicateSet, StructuralAccess,
        StructuralCaseDeclaration, StructuralFieldDeclaration, StructuralFieldType,
        StructuralPathSegment, StructuralTypeDeclaration, StructuralTypeShape,
    };

    const OWNER: ByteSequenceCarrier = ByteSequenceCarrier::BoundedOwned { capacity: 16 };
    const VIEW: ByteSequenceCarrier = ByteSequenceCarrier::BorrowedView {
        access: Some(StructuralAccess::SharedBorrow),
    };

    fn type_id(raw: u64) -> StructuralTypeId {
        StructuralTypeId::new(raw).unwrap()
    }

    fn utf8() -> ByteSequencePredicateSet {
        ByteSequencePredicateSet::from_bits(1).unwrap()
    }

    fn field(
        raw: u64,
        identity: terminal_psi::TerminalIdentityIndex,
        relevance: BindingRelevance,
        field_type: StructuralFieldType,
    ) -> StructuralFieldDeclaration {
        StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            inline_carrier: None,
            id: StructuralFieldId::new(raw).unwrap(),
            identity,
            relevance,
            field_type,
            storage: None,
        }
    }

    fn declaration(raw: u64, shape: StructuralTypeShape) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            requires: Vec::new(),
            quotient_carrier: None,
            owns_linear_claim: false,
            no_code_affine_cleanup: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Affine,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
            id: type_id(raw),
            identity: terminal_psi::TerminalIdentityIndex(10 + raw as u32),
            shape,
        }
    }

    fn catalog() -> Vec<StructuralTypeDeclaration> {
        let qualified = |carrier| StructuralFieldType::PredicateByteSequence {
            carrier,
            predicates: utf8(),
        };
        vec![
            declaration(
                1,
                StructuralTypeShape::Record {
                    fields: vec![
                        field(
                            1,
                            fixture_identity_index("text"),
                            BindingRelevance::Relevant,
                            qualified(OWNER),
                        ),
                        field(
                            2,
                            fixture_identity_index("name"),
                            BindingRelevance::Relevant,
                            qualified(VIEW),
                        ),
                        field(
                            3,
                            fixture_identity_index("proof"),
                            BindingRelevance::Erased,
                            StructuralFieldType::ByteSequence(OWNER),
                        ),
                    ],
                    storage: terminal_psi::StructuralRecordStorage::Packed,
                },
            ),
            declaration(
                2,
                StructuralTypeShape::Sum {
                    cases: vec![
                        StructuralCaseDeclaration {
                            declaration_identity: Default::default(),
                            id: StructuralCaseId::new(1).unwrap(),
                            identity: fixture_identity_index("Empty"),
                            fields: Vec::new(),
                        },
                        StructuralCaseDeclaration {
                            declaration_identity: Default::default(),
                            id: StructuralCaseId::new(2).unwrap(),
                            identity: fixture_identity_index("Full"),
                            fields: vec![field(
                                4,
                                fixture_identity_index("bytes"),
                                BindingRelevance::Relevant,
                                StructuralFieldType::ByteSequence(OWNER),
                            )],
                        },
                    ],
                },
            ),
        ]
    }

    fn fixture_identity_index(name: &str) -> terminal_psi::TerminalIdentityIndex {
        let index = match name {
            "text" => 1,
            "name" => 2,
            "bytes" => 3,
            "proof" => 4,
            "Empty" => 5,
            "Full" => 6,
            "byte" => 7,
            "wide" => 8,
            _ => 0,
        };
        terminal_psi::TerminalIdentityIndex(index)
    }

    fn named(identity: terminal_psi::TerminalIdentityIndex) -> StructuralPathSegment {
        StructuralPathSegment::Field(identity)
    }

    #[test]
    fn byte_fields_without_a_declared_carrier_name_their_field_storage() {
        let types = catalog();
        let owner = structural_storage_projection(
            types.iter(),
            type_id(1),
            &[named(fixture_identity_index("text"))],
        );
        let view = structural_storage_projection(
            types.iter(),
            type_id(1),
            &[named(fixture_identity_index("name"))],
        );
        assert_eq!(
            owner,
            Some(StructuralStorageProjection::ByteField {
                carrier: OWNER,
                predicates: utf8(),
            })
        );
        assert_eq!(
            view,
            Some(StructuralStorageProjection::ByteField {
                carrier: VIEW,
                predicates: utf8(),
            })
        );
        let (owner, view) = (owner.unwrap(), view.unwrap());
        assert!(owner.matches(types.iter(), owner));
        assert!(!owner.matches(types.iter(), view));
        assert_eq!(
            structural_storage_projection(
                types.iter(),
                type_id(1),
                &[named(fixture_identity_index("proof"))]
            ),
            None
        );
    }

    #[test]
    fn a_selected_payload_byte_field_names_its_case_storage() {
        let types = catalog();
        let full = StructuralPathSegment::Case(StructuralCaseId::new(2).unwrap());
        assert_eq!(
            structural_storage_projection(
                types.iter(),
                type_id(2),
                &[full, named(fixture_identity_index("bytes"))]
            ),
            Some(StructuralStorageProjection::ByteField {
                carrier: OWNER,
                predicates: ByteSequencePredicateSet::EMPTY,
            })
        );
        let empty = StructuralPathSegment::Case(StructuralCaseId::new(1).unwrap());
        assert_eq!(
            structural_storage_projection(
                types.iter(),
                type_id(2),
                &[empty, named(fixture_identity_index("bytes"))]
            ),
            None
        );
    }

    #[test]
    fn a_declared_owner_carrier_keeps_its_endpoint_spelling() {
        let mut types = catalog();
        types.push(declaration(3, StructuralTypeShape::ByteSequence(OWNER)));
        assert_eq!(
            structural_storage_projection(
                types.iter(),
                type_id(1),
                &[named(fixture_identity_index("text"))]
            ),
            Some(StructuralStorageProjection::Endpoint(type_id(3)))
        );
        assert!(matches!(
            structural_storage_projection(
                types.iter(),
                type_id(1),
                &[named(fixture_identity_index("name"))]
            ),
            Some(StructuralStorageProjection::ByteField { carrier: VIEW, .. })
        ));
    }

    #[test]
    fn inline_scalar_field_projection_reports_its_scalar_carrier() {
        let u8_scalar = semantic_vocabulary::ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 8)
                .unwrap(),
        );
        let u16_scalar = semantic_vocabulary::ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 16)
                .unwrap(),
        );
        let types = [declaration(
            1,
            StructuralTypeShape::Record {
                storage: terminal_psi::StructuralRecordStorage::Packed,
                fields: vec![
                    field(
                        1,
                        fixture_identity_index("byte"),
                        BindingRelevance::Relevant,
                        StructuralFieldType::Scalar(u8_scalar),
                    ),
                    field(
                        2,
                        fixture_identity_index("wide"),
                        BindingRelevance::Relevant,
                        StructuralFieldType::Scalar(u16_scalar),
                    ),
                ],
            },
        )];
        let byte = structural_storage_projection(
            types.iter(),
            type_id(1),
            &[named(fixture_identity_index("byte"))],
        );
        let wide = structural_storage_projection(
            types.iter(),
            type_id(1),
            &[named(fixture_identity_index("wide"))],
        );
        assert_eq!(
            byte,
            Some(StructuralStorageProjection::ScalarField(u8_scalar))
        );
        assert_eq!(
            wide,
            Some(StructuralStorageProjection::ScalarField(u16_scalar))
        );
        let (byte, wide) = (byte.unwrap(), wide.unwrap());
        assert!(byte.matches(types.iter(), byte));
        assert!(!byte.matches(types.iter(), wide));
    }

    #[test]
    fn borrowed_projection_disambiguates_duplicate_primitive_scalar_carriers() {
        let u8_scalar = semantic_vocabulary::ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 8)
                .unwrap(),
        );
        // Simulate a module carrying both a public `u8` carrier (`id 2`) and a
        // secret `Secret<u8>` carrier (`id 3`) alongside a borrowed byte view (`id 1`).
        let types = [
            declaration(1, StructuralTypeShape::ByteSequence(VIEW)),
            declaration(2, StructuralTypeShape::PrimitiveScalar(u8_scalar)),
            declaration(3, StructuralTypeShape::PrimitiveScalar(u8_scalar)),
        ];
        assert_eq!(
            super::structural_borrowed_storage_projection_expected(
                types.iter(),
                type_id(1),
                &[StructuralPathSegment::FixedIndex(0)],
                StructuralAccess::MutableBorrow,
                Some(type_id(2)),
            ),
            Some(StructuralStorageProjection::Endpoint(type_id(2)))
        );
        assert_eq!(
            super::structural_borrowed_storage_projection_expected(
                types.iter(),
                type_id(1),
                &[StructuralPathSegment::FixedIndex(0)],
                StructuralAccess::MutableBorrow,
                None,
            ),
            Some(StructuralStorageProjection::ScalarField(u8_scalar))
        );
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StructuralStorageProjection {
    Endpoint(StructuralTypeId), // Path lands on a declared structural type carrier.
    CollectionWindow {
        backing: StructuralTypeId, // Underlying collection carrier that owns the slice.
        offset: u64,               // Element offset of the fixed window within `backing`.
        length: u64,               // Element count of the fixed window.
    },
    ByteField {
        carrier: ByteSequenceCarrier, // Inline byte-sequence carrier when no standalone type declaration exists.
        predicates: ByteSequencePredicateSet, // Retained predicates on the byte field.
    },
    ScalarField(semantic_vocabulary::ScalarType), // Inline scalar field without a standalone structural carrier.
}

impl StructuralStorageProjection {
    pub fn matches<'types>(
        self,
        declarations: impl StructuralDeclarations<'types>,
        expected: Self,
    ) -> bool {
        match (self, expected) {
            (Self::Endpoint(actual), Self::Endpoint(expected)) => {
                borrowed_referent_matches(declarations, actual, expected)
            }
            (
                Self::CollectionWindow {
                    backing: actual,
                    offset,
                    length,
                },
                Self::CollectionWindow {
                    backing: expected,
                    offset: expected_offset,
                    length: expected_length,
                },
            ) => {
                offset == expected_offset
                    && length == expected_length
                    && borrowed_referent_matches(declarations, actual, expected)
            }
            (actual @ Self::ByteField { .. }, expected @ Self::ByteField { .. }) => {
                actual == expected
            }
            (Self::ScalarField(actual), Self::ScalarField(expected)) => actual == expected,
            _ => false,
        }
    }
}

pub fn structural_storage_projection<'types>(
    declarations: impl StructuralDeclarations<'types>,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Option<StructuralStorageProjection> {
    if matches!(path.last(), Some(StructuralPathSegment::FixedRange { .. })) {
        let window =
            terminal_semantics::fixed_collection_storage_window(declarations.clone(), root, path)?;
        Some(StructuralStorageProjection::CollectionWindow {
            backing: structural_projection_type(declarations, root, window.backing_path)?,
            offset: window.offset,
            length: window.length,
        })
    } else {
        structural_projection_type(declarations.clone(), root, path)
            .map(StructuralStorageProjection::Endpoint)
            .or_else(|| byte_field(declarations.clone(), root, path))
            .or_else(|| scalar_field(declarations, root, path))
    }
}

fn scalar_field<'types>(
    declarations: impl StructuralDeclarations<'types>,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Option<StructuralStorageProjection> {
    match terminal_semantics::runtime_read_projection_tip(declarations, root, path) {
        Some(terminal_semantics::Position::ScalarField(scalar)) => {
            Some(StructuralStorageProjection::ScalarField(scalar))
        }
        _ => None,
    }
}

pub fn structural_borrowed_storage_projection<'types>(
    declarations: impl StructuralDeclarations<'types>,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    access: terminal_psi::StructuralAccess,
) -> Option<StructuralStorageProjection> {
    structural_borrowed_storage_projection_expected(declarations, root, path, access, None)
}

pub fn structural_borrowed_storage_projection_expected<'types>(
    declarations: impl StructuralDeclarations<'types>,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    access: terminal_psi::StructuralAccess,
    expected: Option<StructuralTypeId>,
) -> Option<StructuralStorageProjection> {
    if access != terminal_psi::StructuralAccess::Owned
        && let Some(endpoint) = terminal_semantics::borrowed_primitive_projection_declaration(
            declarations.clone(),
            root,
            path,
            expected,
        )
    {
        return Some(StructuralStorageProjection::Endpoint(endpoint));
    }
    structural_storage_projection(declarations.clone(), root, path).or_else(|| {
        (access != terminal_psi::StructuralAccess::Owned && expected.is_none())
            .then(|| {
                terminal_semantics::primitive_read_projection_type(declarations, root, path)
                    .map(StructuralStorageProjection::ScalarField)
            })
            .flatten()
    })
}

fn byte_field<'types>(
    declarations: impl StructuralDeclarations<'types>,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Option<StructuralStorageProjection> {
    let (StructuralPathSegment::Field(identity), container) = path.split_last()? else {
        return None;
    };
    let (container, case) = match container.split_last() {
        Some((StructuralPathSegment::Case(case), container)) => (container, Some(case)),
        _ => (container, None),
    };
    let owner = structural_projection_type(declarations.clone(), root, container)?;
    let shape = &declarations.find_declaration(owner)?.shape;
    let fields = match case {
        Some(case) => shape
            .sum_cases()?
            .iter()
            .find(|candidate| candidate.id == *case)?
            .fields
            .as_slice(),
        None => shape.direct_fields()?,
    };
    let field = terminal_psi::live_field_by_identity(fields, *identity)?;
    Some(StructuralStorageProjection::ByteField {
        carrier: field.field_type.byte_sequence_carrier()?,
        predicates: field.field_type.byte_predicates(),
    })
}

pub fn structural_projection_type<'types>(
    declarations: impl StructuralDeclarations<'types>,
    structural_type: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Option<StructuralTypeId> {
    resolve_path(
        declarations.clone(),
        |identity| declarations.find_declaration(identity),
        structural_type,
        path,
        crate::owner_loans::loaned_field_type,
    )
    .or_else(|| {
        terminal_semantics::primitive_projection_declaration(declarations, structural_type, path)
    })
}

pub fn resolve_path<'types>(
    declarations: impl StructuralDeclarations<'types>,
    declaration: impl Fn(StructuralTypeId) -> Option<&'types StructuralTypeDeclaration>,
    mut structural_type: StructuralTypeId,
    path: &[StructuralPathSegment],
    field_type: impl Fn(&terminal_psi::StructuralFieldType) -> Option<terminal_psi::StructuralFieldType>,
) -> Option<StructuralTypeId> {
    let mut current = declaration(structural_type)?;
    let mut payload_fields = None;
    for (ordinal, segment) in path.iter().enumerate() {
        // A mid-path `FixedRange` is only valid as the immediate input to a
        // `RepresentationView`; terminal windows are handled by `structural_storage_projection`.
        if let StructuralPathSegment::FixedRange { start, end } = segment {
            let terminal_psi::StructuralTypeShape::FixedArray {
                length: terminal_psi::ArrayExtent::Literal(length),
                ..
            } = current.shape
            else {
                return None;
            };
            if payload_fields.is_some()
                || start > end
                || *end > length
                || !matches!(
                    path.get(ordinal + 1),
                    Some(StructuralPathSegment::RepresentationView { .. })
                )
            {
                return None;
            }
            continue;
        }
        if let StructuralPathSegment::Case(case) = segment {
            if payload_fields.is_some() {
                return None;
            }
            let selected = terminal_psi::find_structural_case(current.shape.sum_cases()?, *case)?;
            payload_fields = Some(selected.fields.as_slice());
            continue;
        }
        if payload_fields.is_some() && !matches!(segment, StructuralPathSegment::Field(_)) {
            return None;
        }
        let next_type = match (segment, &current.shape) {
            (
                StructuralPathSegment::RepresentationView {
                    structural_type: view,
                    stored_scalar,
                },
                shape,
            ) => {
                if matches!(shape, terminal_psi::StructuralTypeShape::Reference { .. }) {
                    return None;
                }
                declarations.representation_view(*view, *stored_scalar)?.id
            }
            (StructuralPathSegment::Field(identity), shape) => {
                let fields = match payload_fields.take() {
                    Some(fields) => fields,
                    None => match shape {
                        terminal_psi::record_or_mixed_shape_pattern!(fields) => fields.as_slice(),
                        terminal_psi::StructuralTypeShape::Opaque
                        | terminal_psi::StructuralTypeShape::BorrowingOpaque { .. }
                        | terminal_psi::StructuralTypeShape::Reference { .. }
                        | terminal_psi::StructuralTypeShape::PrimitiveScalar(_)
                        | terminal_psi::StructuralTypeShape::ByteSequence(_)
                        | terminal_psi::StructuralTypeShape::ElementView { .. }
                        | terminal_psi::StructuralTypeShape::FixedArray { .. }
                        | terminal_psi::StructuralTypeShape::Sum { .. }
                        | terminal_psi::StructuralTypeShape::AtomicCell(_)
                        | terminal_psi::StructuralTypeShape::TypeParameter => return None,
                    },
                };
                let field = terminal_psi::live_field_by_identity(fields, *identity)?;
                match &field.field_type {
                    terminal_psi::StructuralFieldType::Structural(next) => *next,
                    leaf @ (terminal_psi::StructuralFieldType::Scalar(_)
                    | terminal_psi::StructuralFieldType::Atomic(_)
                    | terminal_psi::StructuralFieldType::AtomicBoundedInteger(_)
                    | terminal_psi::StructuralFieldType::BoundedInteger(_)
                    | terminal_psi::StructuralFieldType::RefinedScalar(_)
                    | terminal_psi::StructuralFieldType::IeeeFloat(_)
                    | terminal_psi::StructuralFieldType::ByteSequence(_)
                    | terminal_psi::StructuralFieldType::PredicateByteSequence { .. }
                    | terminal_psi::StructuralFieldType::Erased { .. }) => {
                        declarations.leaf_declaration(&field_type(leaf)?)?.id
                    }
                }
            }
            (
                StructuralPathSegment::FixedIndex(index),
                terminal_psi::StructuralTypeShape::FixedArray {
                    element,
                    length: terminal_psi::ArrayExtent::Literal(length),
                },
            ) if index < length => *element,
            (
                StructuralPathSegment::RuntimeIndex { .. },
                terminal_psi::StructuralTypeShape::FixedArray { element, .. },
            ) => *element,
            (
                StructuralPathSegment::FixedIndex(_),
                terminal_psi::StructuralTypeShape::ElementView { element, .. },
            ) => *element,
            (
                StructuralPathSegment::RuntimeIndex { .. },
                terminal_psi::StructuralTypeShape::ElementView { element, .. },
            ) => *element,
            _ => return None,
        };
        structural_type = next_type;
        if ordinal + 1 < path.len() {
            current = declaration(structural_type)?;
        }
    }
    // A `Case` segment must be followed by a `Field` segment; leaving `payload_fields`
    // unconsumed means the path stopped on a variant tag instead of a storage endpoint.
    payload_fields.is_none().then_some(structural_type)
}
