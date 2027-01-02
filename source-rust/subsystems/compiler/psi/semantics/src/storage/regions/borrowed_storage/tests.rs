// Unit tests for borrowed_storage projections, window coordinate erasure,
// carried writable referents, and write-frame application compatibility.

use super::*;
use terminal_psi::TerminalIdentityIndex;

#[test]
fn returned_view_conversion_tracks_elements_without_asserting_an_address() {
    let word = StructuralTypeId::new(1).unwrap();
    let half = StructuralTypeId::new(2).unwrap();
    let byte = StructuralTypeId::new(3).unwrap();
    let mut first = Projection::new(&[]);
    first.convert_view(word, half);
    let mut second = Projection::new(&[]);
    second.convert_view(half, byte);
    let window = Projection::window(
        ValueId::new(1).unwrap(),
        ValueId::new(2).unwrap(),
        (BlockId::new(1).unwrap(), 0),
    );
    let returned = window
        .then(&first)
        .then(&second)
        .then(&window)
        .without_runtime_coordinates();
    assert_eq!(returned.converted_view_elements(), Some((word, byte)));
    assert!(!returned.exact);
    assert!(returned.captured_storage_path().is_none());
    assert_eq!(first.then(&first).converted_view_elements(), None);
    assert_eq!(
        first
            .then(&Projection::upgraded())
            .converted_view_elements(),
        None
    );
    let child = Projection::new(&[StructuralPathSegment::Field(TerminalIdentityIndex(1))]);
    assert_eq!(returned.then(&child).converted_view_elements(), None);
    let mut unknown = Projection::new(&[]);
    unknown.forget_address();
    assert_eq!(unknown.converted_view_elements(), None);
    assert_eq!(first.then(&unknown).converted_view_elements(), None);
}

#[test]
fn case_write_addresses_remain_exact_without_narrowing_alias_bounds() {
    let root = Some(PlaceId::new(1).unwrap());
    let path = |case| {
        vec![
            StructuralPathSegment::Case(semantic_vocabulary::StructuralCaseId::new(case).unwrap()),
            StructuralPathSegment::Field(TerminalIdentityIndex(7)),
        ]
    };
    let mut left = Region {
        root,
        projection: Projection::new(&path(1)),
    };
    let right = Region {
        root,
        projection: Projection::new(&path(2)),
    };
    assert!(
        left.overlaps(&right),
        "case payloads overlay the same storage"
    );
    assert_eq!(left.written_storage_path(), path(1));
    assert_eq!(
        left.projection.static_access_path().as_deref(),
        Some(path(1).as_slice())
    );
    assert_eq!(
        right.projection.static_access_path().as_deref(),
        Some(path(2).as_slice())
    );
    left.projection.forget_address();
    assert!(left.projection.static_access_path().is_none());
    assert_eq!(
        left.written_storage_path(),
        left.projection.path,
        "forgotten addresses retain their conservative write bound"
    );
    assert!(left.overlaps(&right));
}

#[test]
fn a_stripped_element_selector_keeps_the_storage_after_it() {
    use terminal_psi::ReferenceOriginProjection::{Element, Exact};
    let cells = StructuralPathSegment::Field(TerminalIdentityIndex(7));
    let selected_field = StructuralPathSegment::Field(TerminalIdentityIndex(8));
    let selector = StructuralPathSegment::RuntimeIndex {
        index: ValueId::new(3).unwrap(),
        obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
    };
    let address = Projection::new(&[cells.clone(), selector, selected_field.clone()]);
    let literal = |id| (id == ValueId::new(3).unwrap()).then_some(2);
    assert!(
        !address
            .clone()
            .without_runtime_coordinates_with(literal, |_| true)
            .exact
    );
    let selected = address.at((semantic_vocabulary::BlockId::new(1).unwrap(), 0));
    let known = selected
        .clone()
        .without_runtime_coordinates_with(literal, |_| true);
    assert!(known.exact);
    assert_eq!(known.path, known.captured_address_path().unwrap());
    assert_eq!(
        known.captured_address_path(),
        Ok(vec![
            cells.clone(),
            StructuralPathSegment::FixedIndex(2),
            selected_field.clone()
        ])
    );
    let at = (semantic_vocabulary::BlockId::new(1).unwrap(), 0);
    let within_window = Projection::new(std::slice::from_ref(&cells))
        .with_window(ValueId::new(1).unwrap(), ValueId::new(2).unwrap(), at)
        .then(
            &Projection::new(&[StructuralPathSegment::RuntimeIndex {
                index: ValueId::new(3).unwrap(),
                obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
            }])
            .at(at),
        );
    let absolute = within_window.clone().without_runtime_coordinates_with(
        |id| match id.get() {
            1 => Some(4),
            2 => Some(8),
            3 => Some(2),
            _ => None,
        },
        |_| true,
    );
    assert!(absolute.exact);
    assert_eq!(
        absolute.captured_storage_path(),
        Some(vec![cells.clone(), StructuralPathSegment::FixedIndex(6)])
    );
    assert!(
        !within_window
            .without_runtime_coordinates_with(literal, |_| true)
            .exact
    );
    // An open call can promise a region without proving the exact address.
    let mut region = Projection::new(&[]);
    region.exact = false;
    assert!(
        !region
            .without_runtime_coordinates_with(literal, |_| true)
            .exact
    );
    let stripped = selected.clone().without_runtime_coordinates();
    assert!(stripped.captured_address_path().is_err());
    assert_eq!(stripped.path.as_slice(), std::slice::from_ref(&cells));
    assert_eq!(
        stripped.stripped_origin_path(),
        Some(vec![
            Exact(cells.clone()),
            Element,
            Exact(selected_field.clone())
        ])
    );
    assert_eq!(
        stripped.clone().without_runtime_coordinates(),
        stripped,
        "stripping is idempotent"
    );
    let mut forgotten = selected;
    forgotten.forget_address();
    assert_eq!(forgotten.stripped_origin_path(), None);
    let window = Projection::new(std::slice::from_ref(&cells))
        .with_window(
            ValueId::new(1).unwrap(),
            ValueId::new(2).unwrap(),
            (semantic_vocabulary::BlockId::new(1).unwrap(), 0),
        )
        .without_runtime_coordinates();
    assert_eq!(
        window.stripped_origin_path(),
        None,
        "a stripped window has no known start"
    );
    let prefix = Exact(StructuralPathSegment::FixedIndex(0));
    let mut path = vec![prefix.clone()];
    assert!(!window.append_stripped_origin_path(&mut path));
    assert_eq!(path.as_slice(), std::slice::from_ref(&prefix));
    assert!(stripped.append_stripped_origin_path(&mut path));
    assert_eq!(path, [prefix, Exact(cells), Element, Exact(selected_field)]);
}

#[test]
fn captured_address_prefix_keeps_field_extensions_and_each_selector_capture() {
    let first = (semantic_vocabulary::BlockId::new(1).unwrap(), 0);
    let second = (semantic_vocabulary::BlockId::new(2).unwrap(), 0);
    let later = (semantic_vocabulary::BlockId::new(2).unwrap(), 1);
    let selector = |value| StructuralPathSegment::RuntimeIndex {
        index: ValueId::new(value).unwrap(),
        obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
    };
    let field = StructuralPathSegment::Field(TerminalIdentityIndex(7));
    let parent = Projection::new(&[selector(1)]).at(first);
    let child = parent.then(&Projection::new(std::slice::from_ref(&field)));
    assert_ne!(parent, child);
    assert!(parent.captured_address_is_prefix_of(&child));
    assert!(!child.captured_address_is_prefix_of(&parent));
    assert!(parent.captured_address_is_prefix_of(&parent));

    let nested = parent.then(&Projection::new(&[field.clone(), selector(2)]).at(second));
    let nested_child = nested.then(&Projection::new(std::slice::from_ref(&field)));
    assert_eq!(
        nested_child.index_captures().collect::<Vec<_>>(),
        [
            (ValueId::new(1).unwrap(), first),
            (ValueId::new(2).unwrap(), second)
        ]
    );
    assert!(parent.captured_address_is_prefix_of(&nested_child));
    assert!(nested.captured_address_is_prefix_of(&nested_child));
    let recaptured = parent.then(&Projection::new(&[field, selector(2)]).at(later));
    assert_eq!(nested.captured_at, recaptured.captured_at);
    assert_eq!(
        nested.captured_address_path(),
        recaptured.captured_address_path()
    );
    assert!(!nested.captured_address_is_prefix_of(&recaptured));
    assert!(!recaptured.captured_address_is_prefix_of(&nested_child));

    let window = Projection::window(ValueId::new(3).unwrap(), ValueId::new(4).unwrap(), later);
    let erased = window.clone().without_runtime_coordinates();
    for bounds in [window, erased] {
        let view = nested_child.then(&bounds);
        let backing = view.captured_indexed_window_backing(|_| true).unwrap();
        assert_eq!(backing, nested_child);
        assert!(!recaptured.captured_address_is_prefix_of(&backing));
        assert!(
            view.captured_indexed_window_backing(|at| at != second)
                .is_none()
        );
        let through = view.then(&Projection::new(&[StructuralPathSegment::FixedIndex(0)]));
        assert!(through.captured_indexed_window_backing(|_| true).is_none());
    }
    assert!(
        nested_child
            .captured_indexed_window_backing(|_| true)
            .is_none()
    );
}

#[test]
fn a_returned_element_window_keeps_only_the_callers_captured_array() {
    let first = (semantic_vocabulary::BlockId::new(1).unwrap(), 0);
    let later = (semantic_vocabulary::BlockId::new(1).unwrap(), 1);
    let selector = |id| StructuralPathSegment::RuntimeIndex {
        index: ValueId::new(id).unwrap(),
        obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
    };
    let row = |at| {
        Projection::new(&[
            selector(1),
            StructuralPathSegment::Field(TerminalIdentityIndex(7)),
        ])
        .at(at)
    };
    let array = row(first).then(&Projection::new(&[StructuralPathSegment::Field(
        TerminalIdentityIndex(8),
    )]));
    let slice = Projection::window(ValueId::new(3).unwrap(), ValueId::new(4).unwrap(), later);
    let result = |field| {
        Projection::new(&[selector(2), field])
            .at(later)
            .then(&slice)
    };
    let inner = result(StructuralPathSegment::Field(TerminalIdentityIndex(9)));
    let uncaptured = array.then(&inner.clone().without_runtime_coordinates());
    assert!(
        uncaptured
            .captured_window_element_enclosure(|_| true)
            .is_none()
    );
    let view = array.then(&inner.without_runtime_coordinates_with(|_| None, |at| at == later));
    let bound = view.captured_window_element_enclosure(|_| true).unwrap();
    assert_eq!(bound, array);
    assert!(row(first).captured_address_is_prefix_of(&bound));
    assert!(!row(later).captured_address_is_prefix_of(&bound));
    assert!(view.captured_indexed_window_backing(|_| true).is_none());
    assert!(view.captured_window_element_enclosure(|_| false).is_none());
    assert!(
        array
            .then(
                &result(StructuralPathSegment::Referent)
                    .without_runtime_coordinates_with(|_| None, |at| at == later)
            )
            .captured_window_element_enclosure(|_| true)
            .is_none()
    );
}

#[test]
fn captured_address_prefix_refuses_missing_erased_and_non_path_accounts() {
    let first = (semantic_vocabulary::BlockId::new(1).unwrap(), 0);
    let later = (semantic_vocabulary::BlockId::new(1).unwrap(), 1);
    let selector = StructuralPathSegment::RuntimeIndex {
        index: ValueId::new(1).unwrap(),
        obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
    };
    let parent = Projection::new(std::slice::from_ref(&selector)).at(first);
    let recaptured = Projection::new(std::slice::from_ref(&selector)).at(later);
    assert!(!parent.captured_address_is_prefix_of(&recaptured));
    let unsupported = [
        Projection::new(&[selector]),
        parent.clone().without_captured_address(),
        parent.clone().without_runtime_coordinates(),
        parent
            .clone()
            .with_window(ValueId::new(2).unwrap(), ValueId::new(3).unwrap(), first),
        parent.then(&Projection::new(&[StructuralPathSegment::AllElements])),
        parent.then(&Projection::new(&[StructuralPathSegment::FixedRange {
            start: 0,
            end: 1,
        }])),
    ];
    for account in unsupported {
        assert!(!account.captured_address_is_prefix_of(&parent));
        assert!(!parent.captured_address_is_prefix_of(&account));
        assert!(!Projection::new(&[]).captured_address_is_prefix_of(&account));
    }
}

#[test]
fn successive_windows_from_one_site_keep_their_source_without_claiming_an_offset() {
    let at = (semantic_vocabulary::BlockId::new(1).unwrap(), 2);
    let start = ValueId::new(1).unwrap();
    let end = ValueId::new(2).unwrap();
    let window = Projection::window(start, end, at);
    let recurring = window.then(&window);
    let field = StructuralPathSegment::Field(TerminalIdentityIndex(7));
    let projected = Projection::new(std::slice::from_ref(&field)).then(&recurring);
    assert_eq!(
        projected.captured_window_input_path(|pos| pos == at),
        Some(std::slice::from_ref(&field))
    );
    assert!(projected.captured_window_input_path(|_| false).is_none());
    assert!(
        projected
            .then(&Projection::new(&[StructuralPathSegment::FixedIndex(0)]))
            .captured_window_input_path(|_| true)
            .is_none()
    );
    assert!(
        projected
            .without_runtime_coordinates()
            .captured_window_input_path(|_| true)
            .is_none()
    );
    assert_eq!(recurring.then(&window), recurring);
    assert_eq!(
        recurring.validate_captured_storage_address(|pos| pos == at),
        Ok(None)
    );
    assert!(
        recurring
            .validate_captured_storage_address(|_| false)
            .is_err()
    );
    assert!(!recurring.captured_address_is_prefix_of(&recurring));
    assert_eq!(recurring.captured_at, None);
    // Index zero is in the current window. Its offset in the original
    // descriptor depends on how many times the loop selected a tail.
    let head = Projection::new(&[StructuralPathSegment::FixedIndex(0)]);
    let selected = recurring.then(&head).without_runtime_coordinates_with(
        |value| Some(if value == start { 1 } else { 8 }),
        |_| true,
    );
    assert_eq!(
        selected.stripped_origin_path(),
        Some(vec![terminal_psi::ReferenceOriginProjection::Element])
    );
    assert!(selected.captured_address_path().is_err());
    // Stripped of its coordinates the window still lies in its descriptor.
    assert_eq!(
        recurring
            .clone()
            .without_runtime_coordinates()
            .validate_captured_storage_address(|_| true),
        Ok(None)
    );
    assert!(
        window
            .then(&head)
            .then(&window)
            .validate_captured_storage_address(|_| true)
            .is_err()
    );
    assert!(
        window
            .then(&Projection::window(end, start, at))
            .validate_captured_storage_address(|_| true)
            .is_err()
    );
}

#[test]
fn complete_addresses_validate_every_capture_after_a_window() {
    let block = BlockId::new(1).unwrap();
    let window = Projection::window(
        ValueId::new(1).unwrap(),
        ValueId::new(2).unwrap(),
        (block, 1),
    );
    let selector = StructuralPathSegment::RuntimeIndex {
        index: ValueId::new(3).unwrap(),
        obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
    };
    let selection = Projection::new(&[selector]).at((block, 2));
    assert!(matches!(
        selection.finite_captured_path(|_| true),
        Ok(Some(std::borrow::Cow::Borrowed(_)))
    ));
    let through = window.then(&selection);
    assert_eq!(
        through.validate_captured_storage_address(|_| true),
        Ok(None)
    );
    assert!(
        through
            .captured_window_or_storage_address(|_| true)
            .is_none()
    );
    assert_eq!(
        through.validate_captured_storage_address(|position| position.1 == 1),
        Err("captured storage selector formation position is stale")
    );
    let nested = through.with_window(
        ValueId::new(4).unwrap(),
        ValueId::new(5).unwrap(),
        (block, 3),
    );
    assert!(
        nested
            .captured_window_or_storage_address(|_| true)
            .is_none()
    );
    assert_eq!(
        nested.validate_captured_storage_address(|position| position.1 != 3),
        Err("captured storage window formation position is stale")
    );
    assert_eq!(nested.validate_captured_storage_address(|_| true), Ok(None));
}

#[test]
fn full_captured_address_keeps_reference_crossings_without_inline_permission() {
    let path = vec![
        StructuralPathSegment::Referent,
        StructuralPathSegment::Referent,
        StructuralPathSegment::FixedIndex(1),
    ];
    let leading = Projection::new(&[StructuralPathSegment::Referent]);
    assert!(!leading.indirect);
    assert_eq!(leading.has_captured_reference_crossing(), Ok(true));
    assert_eq!(
        leading.captured_storage_path(),
        Some(vec![StructuralPathSegment::Referent])
    );
    let projection = Projection::new(&path);
    assert_eq!(projection.captured_address_path(), Ok(path));
    assert!(
        projection.captured_storage_path().is_none(),
        "physical address recovery must not grant inline loan permission"
    );
    let window = Projection::window(
        ValueId::new(1).unwrap(),
        ValueId::new(2).unwrap(),
        (semantic_vocabulary::BlockId::new(1).unwrap(), 0),
    );
    assert_eq!(window.validate_captured_storage_address(|_| true), Ok(None));
    assert_eq!(
        window.captured_address_path(),
        Err("captured storage window is not a finite structural path")
    );
    assert_eq!(
        projection
            .without_captured_address()
            .captured_address_path(),
        Err("captured storage address was forgotten")
    );
}

#[test]
fn a_slice_keeps_its_input_field_but_not_a_later_field_or_index() {
    let first = StructuralPathSegment::Field(TerminalIdentityIndex(7));
    let projection = Projection::new(std::slice::from_ref(&first))
        .with_window(
            ValueId::new(1).unwrap(),
            ValueId::new(2).unwrap(),
            (semantic_vocabulary::BlockId::new(1).unwrap(), 0),
        )
        .without_runtime_coordinates();
    assert_eq!(
        projection.original_descriptor_path(),
        Some(std::slice::from_ref(&first))
    );
    assert_eq!(
        projection
            .then(&Projection::new(&[]))
            .original_descriptor_path(),
        Some(std::slice::from_ref(&first))
    );
    for later in [
        StructuralPathSegment::Field(TerminalIdentityIndex(8)),
        StructuralPathSegment::FixedIndex(0),
    ] {
        let changed = projection
            .then(&Projection::new(&[later]))
            .without_runtime_coordinates();
        assert_eq!(
            changed.path.as_slice(),
            std::slice::from_ref(&first),
            "the overlap path stays conservative"
        );
        assert!(
            changed.original_descriptor_path().is_none(),
            "the old overlap path cannot identify a later borrowed field"
        );
    }
}

fn structural_decl(
    id: u64,
    shape: terminal_psi::StructuralTypeShape,
) -> terminal_psi::StructuralTypeDeclaration {
    terminal_psi::StructuralTypeDeclaration {
        id: semantic_vocabulary::StructuralTypeId::new(id).unwrap(),
        identity: TerminalIdentityIndex::ABSENT,
        declaration_identity: TerminalIdentityIndex::ABSENT,
        shape,
        multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
        owns_linear_claim: false,
        no_code_affine_cleanup: true,
        descriptor_cleanup: false,
        nominal_cleanup: None,
        quotient_carrier: None,
        scalar_restriction: None,
        has_erased_lifetimes: false,
        requires: Vec::new(),
    }
}

#[test]
fn writable_referents_use_the_whole_branch_and_reject_back_edges() {
    use semantic_vocabulary::{ScalarType, StructuralTypeId};
    use terminal_psi::{
        ArrayExtent, ResolvedStructuralPathSegment as Segment, StructuralAccess,
        StructuralTypeShape,
    };

    let identity = |value| StructuralTypeId::new(value).unwrap();
    let array = |element| StructuralTypeShape::FixedArray {
        element: identity(element),
        length: ArrayExtent::Literal(1),
    };
    let mut declarations: Vec<_> = (1..=1024)
        .map(|id| structural_decl(id, array(id + 1)))
        .collect();
    declarations.push(structural_decl(
        1025,
        StructuralTypeShape::Reference {
            referent: identity(1026),
            access: StructuralAccess::MutableBorrow,
        },
    ));
    declarations.push(structural_decl(
        1026,
        StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
            semantic_vocabulary::BooleanWidth::BYTE,
        )),
    ));

    let paths = carried_exclusive_referents(&declarations, identity(1), StructuralAccess::Owned)
        .expect("finite path through a deep array chain");
    let mut expected = vec![Segment::FixedIndex(0); 1024];
    expected.push(Segment::Referent);
    assert_eq!(
        paths.exact.iter().collect::<Vec<_>>(),
        [expected.as_slice()]
    );
    assert!(paths.element_views.is_empty());

    declarations[1025].shape = array(1019);
    assert!(
        carried_exclusive_referents(&declarations, identity(1), StructuralAccess::Owned).is_none()
    );
}

#[test]
fn writable_array_elements_are_checked_before_expanding_paths() {
    use semantic_vocabulary::{ScalarApplicationId, ScalarType, StructuralTypeId};
    use terminal_psi::{
        ArrayExtent, ResolvedStructuralPathSegment as Segment, StructuralAccess,
        StructuralTypeShape,
    };

    let identity = |value| StructuralTypeId::new(value).unwrap();
    let open = ArrayExtent::Application(ScalarApplicationId::new(1).unwrap());
    let array = |element, length| StructuralTypeShape::FixedArray {
        element: identity(element),
        length,
    };
    let mut declarations = [
        structural_decl(
            1,
            StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            )),
        ),
        structural_decl(
            2,
            StructuralTypeShape::Reference {
                referent: identity(1),
                access: StructuralAccess::MutableBorrow,
            },
        ),
        structural_decl(3, array(1, open)),
        structural_decl(4, array(2, open)),
        structural_decl(5, array(4, ArrayExtent::Literal(3))),
        structural_decl(
            6,
            StructuralTypeShape::ElementView {
                element: identity(5),
                access: Some(StructuralAccess::MutableBorrow),
            },
        ),
    ];
    let carried = |types: &[_], root| {
        carried_exclusive_referents(types, identity(root), StructuralAccess::Owned)
    };
    assert!(carried(&declarations, 3).unwrap().is_empty());
    assert!(carried(&declarations, 6).is_none());

    declarations[3].shape = array(2, ArrayExtent::Literal(2048));
    let nested = carried(&declarations, 5).unwrap();
    assert!(nested.element_views.is_empty());
    assert_eq!(nested.exact.len(), 6144);
    for (position, path) in nested.exact.iter().enumerate() {
        let position = position as u64;
        assert_eq!(
            path,
            [
                Segment::FixedIndex(position / 2048),
                Segment::FixedIndex(position % 2048),
                Segment::Referent,
            ]
        );
    }
    let view = carried(&declarations, 6).unwrap();
    assert!(view.exact.is_empty());
    assert_eq!(view.element_views.len(), 1);
    assert_eq!(view.element_views.get(0), Some(&[][..]));

    declarations[3].shape = array(2, ArrayExtent::Literal(4097));
    assert!(carried(&declarations, 6).is_none());
    declarations[3].shape = array(2, ArrayExtent::Literal(0));
    declarations[4].shape = array(4, open);
    assert!(carried(&declarations, 5).unwrap().is_empty());
    declarations[3].shape = array(7, ArrayExtent::Literal(0));
    assert!(carried(&declarations, 6).is_none());
}

#[test]
fn writable_array_fields_keep_distinct_referents_and_views() {
    use semantic_vocabulary::{ScalarType, StructuralFieldId, StructuralTypeId};
    use terminal_psi::{
        ArrayExtent, BindingRelevance, ResolvedStructuralPathSegment as Segment, StructuralAccess,
        StructuralFieldDeclaration, StructuralFieldType, StructuralRecordStorage,
        StructuralTypeShape,
    };

    let identity = |value| StructuralTypeId::new(value).unwrap();
    let field = |value| StructuralFieldId::new(value).unwrap();
    let declarations = [
        structural_decl(
            1,
            StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            )),
        ),
        structural_decl(
            2,
            StructuralTypeShape::ElementView {
                element: identity(1),
                access: Some(StructuralAccess::MutableBorrow),
            },
        ),
        structural_decl(
            3,
            StructuralTypeShape::Reference {
                referent: identity(2),
                access: StructuralAccess::SharedBorrow,
            },
        ),
        structural_decl(
            4,
            StructuralTypeShape::Record {
                fields: [1, 2]
                    .map(|index| StructuralFieldDeclaration {
                        declaration_identity: Default::default(),
                        inline_carrier: None,
                        id: field(index),
                        identity: TerminalIdentityIndex::ABSENT,
                        relevance: BindingRelevance::Relevant,
                        field_type: StructuralFieldType::Structural(identity(3)),
                        storage: None,
                    })
                    .into(),
                storage: StructuralRecordStorage::Packed,
            },
        ),
        structural_decl(
            5,
            StructuralTypeShape::FixedArray {
                element: identity(4),
                length: ArrayExtent::Literal(2),
            },
        ),
    ];
    let carried = |upgrade| {
        carried_writable_referents(&declarations, identity(5), StructuralAccess::Owned, upgrade)
            .unwrap()
    };
    assert!(carried(false).is_empty());
    let upgraded = carried(true);
    assert_eq!(upgraded.exact, upgraded.element_views);
    assert_eq!(upgraded.exact.len(), 4);
    for (position, path) in upgraded.exact.iter().enumerate() {
        let position = position as u64;
        assert_eq!(
            path,
            [
                Segment::FixedIndex(position / 2),
                Segment::Field(field(1 + position % 2)),
                Segment::Referent,
            ]
        );
    }
}

#[test]
fn sum_reachability_follows_shared_rows_and_cycles_across_words() {
    use crate::descriptors::descriptor_lifetimes::StructuralTypeIndex;
    use semantic_vocabulary::{ScalarType, StructuralFieldId, StructuralTypeId};
    use terminal_psi::{
        BindingRelevance, StructuralAccess, StructuralFieldDeclaration, StructuralFieldType,
        StructuralRecordStorage, StructuralTypeShape,
    };

    let identity = |position: u64| StructuralTypeId::new(1000 + 3 * position).unwrap();
    let field = |index, child, relevance| StructuralFieldDeclaration {
        declaration_identity: Default::default(),
        inline_carrier: None,
        id: StructuralFieldId::new(index).unwrap(),
        identity: TerminalIdentityIndex::ABSENT,
        relevance,
        field_type: StructuralFieldType::Structural(identity(child)),
        storage: None,
    };
    let mut declarations: Vec<_> = (0..129)
        .map(|position| {
            structural_decl(
                identity(position).get(),
                StructuralTypeShape::Record {
                    fields: vec![
                        field(1, position + 1, BindingRelevance::Relevant),
                        field(2, position + 1, BindingRelevance::Relevant),
                        field(3, 130, BindingRelevance::Erased),
                    ],
                    storage: StructuralRecordStorage::Packed,
                },
            )
        })
        .collect();
    declarations.push(structural_decl(
        identity(129).get(),
        StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
            semantic_vocabulary::BooleanWidth::BYTE,
        )),
    ));
    declarations.push(structural_decl(
        identity(130).get(),
        StructuralTypeShape::Sum { cases: Vec::new() },
    ));
    let types = StructuralTypeIndex::new(&declarations);
    let mut work = SumReachability::default();
    assert!(!type_may_reach_sum(&types, identity(0), &mut work));
    assert!(!type_may_reach_sum(&types, identity(64), &mut work));
    assert!(type_may_reach_sum(&types, identity(130), &mut work));

    declarations[129].shape = StructuralTypeShape::Reference {
        referent: identity(0),
        access: StructuralAccess::SharedBorrow,
    };
    let types = StructuralTypeIndex::new(&declarations);
    assert!(!type_may_reach_sum(
        &types,
        identity(0),
        &mut SumReachability::default()
    ));
    let incomplete = StructuralTypeIndex::new(&declarations[..129]);
    assert!(type_may_reach_sum(
        &incomplete,
        identity(0),
        &mut SumReachability::default()
    ));

    // A pending sibling must survive a cycle in a different word.
    let StructuralTypeShape::Record { fields, .. } = &mut declarations[0].shape else {
        unreachable!()
    };
    fields[0].field_type = StructuralFieldType::Structural(identity(130));
    fields[1].field_type = StructuralFieldType::Structural(identity(64));
    let types = StructuralTypeIndex::new(&declarations);
    assert!(type_may_reach_sum(
        &types,
        identity(0),
        &mut SumReachability::default()
    ));
}

#[test]
fn without_runtime_coordinates_in_type_refuses_out_of_extent_fixed_indices() {
    let element = structural_decl(
        1,
        terminal_psi::StructuralTypeShape::PrimitiveScalar(
            semantic_vocabulary::ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
    );
    let array = structural_decl(
        2,
        terminal_psi::StructuralTypeShape::FixedArray {
            element: element.id,
            length: terminal_psi::ArrayExtent::Literal(2),
        },
    );
    let bounded = structural_decl(
        3,
        terminal_psi::StructuralTypeShape::ByteSequence(
            terminal_psi::ByteSequenceCarrier::BoundedOwned { capacity: 2 },
        ),
    );
    let types = [element, array.clone(), bounded.clone()];
    let at = (semantic_vocabulary::BlockId::new(1).unwrap(), 0);
    let index_value = ValueId::new(3).unwrap();
    let selector = Projection::new(&[StructuralPathSegment::RuntimeIndex {
        index: index_value,
        obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
    }])
    .at(at);

    for root in [array.id, bounded.id] {
        // Positive twin: index 1 is within extent 2.
        let in_bounds = selector.clone().without_runtime_coordinates_in_type(
            |id| (id == index_value).then_some(1),
            |_| true,
            Some((&types, root)),
        );
        assert!(in_bounds.exact);
        assert_eq!(
            in_bounds.captured_address_path(),
            Ok(vec![StructuralPathSegment::FixedIndex(1)])
        );

        // Negative twin: index 2 is out of extent 2 and must stay erased.
        let out_of_bounds = selector.clone().without_runtime_coordinates_in_type(
            |id| (id == index_value).then_some(2),
            |_| true,
            Some((&types, root)),
        );
        assert!(!out_of_bounds.exact);
        assert!(out_of_bounds.captured_address_path().is_err());
    }
}

#[test]
fn without_runtime_coordinates_in_type_enforces_window_and_dynamic_slice_bounds() {
    let element = structural_decl(
        1,
        terminal_psi::StructuralTypeShape::PrimitiveScalar(
            semantic_vocabulary::ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
    );
    let array = structural_decl(
        2,
        terminal_psi::StructuralTypeShape::FixedArray {
            element: element.id,
            length: terminal_psi::ArrayExtent::Literal(8),
        },
    );
    let types = [element, array.clone()];
    let at = (semantic_vocabulary::BlockId::new(1).unwrap(), 0);
    let start = ValueId::new(1).unwrap();
    let end = ValueId::new(2).unwrap();
    let index = ValueId::new(3).unwrap();
    let within_window = Projection::new(&[]).with_window(start, end, at).then(
        &Projection::new(&[StructuralPathSegment::RuntimeIndex {
            index,
            obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
        }])
        .at(at),
    );

    // Positive twin: slice [2..4] indexed at 1 resolves to FixedIndex(3).
    let in_window = within_window.clone().without_runtime_coordinates_in_type(
        |id| match id.get() {
            1 => Some(2),
            2 => Some(4),
            3 => Some(1),
            _ => None,
        },
        |_| true,
        Some((&types, array.id)),
    );
    assert!(in_window.exact);
    assert_eq!(
        in_window.captured_storage_path(),
        Some(vec![StructuralPathSegment::FixedIndex(3)])
    );

    // Negative twin: slice [2..4] indexed at 5 is out of window bounds even
    // though 2 + 5 < 8.
    let past_window = within_window.clone().without_runtime_coordinates_in_type(
        |id| match id.get() {
            1 => Some(2),
            2 => Some(4),
            3 => Some(5),
            _ => None,
        },
        |_| true,
        Some((&types, array.id)),
    );
    assert!(!past_window.exact);
    assert!(past_window.captured_address_path().is_err());

    // Negative twin: dynamic-start slice indexed at literal 0 cannot resolve
    // to FixedIndex(0) of the backing array.
    let dynamic_start = within_window.without_runtime_coordinates_in_type(
        |id| match id.get() {
            2 => Some(4),
            3 => Some(0),
            _ => None,
        },
        |_| true,
        Some((&types, array.id)),
    );
    assert!(!dynamic_start.exact);
    assert!(dynamic_start.captured_address_path().is_err());

    // Negative twin: indexing a dynamic ElementView or unbounded ByteSequence
    // at literal 0 must stay erased rather than fabricating FixedIndex(0),
    // because those shapes have no statically fixed extent.
    let element_view = structural_decl(
        3,
        terminal_psi::StructuralTypeShape::ElementView {
            element: types[0].id,
            access: None,
        },
    );
    let byte_view = structural_decl(
        4,
        terminal_psi::StructuralTypeShape::ByteSequence(
            terminal_psi::ByteSequenceCarrier::BorrowedView { access: None },
        ),
    );
    let dynamic_types = [
        types[0].clone(),
        types[1].clone(),
        element_view.clone(),
        byte_view.clone(),
    ];
    let direct_index = Projection::new(&[StructuralPathSegment::RuntimeIndex {
        index,
        obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
    }])
    .at(at);
    for dynamic_root in [element_view.id, byte_view.id] {
        let erased = direct_index.clone().without_runtime_coordinates_in_type(
            |id| (id == index).then_some(0),
            |_| true,
            Some((&dynamic_types, dynamic_root)),
        );
        assert!(!erased.exact);
        assert!(erased.captured_address_path().is_err());
    }
}

/// byte_views.md: "unresolved callee-local range coordinates retain the
/// whole enclosing backing conservatively and never become caller scalar
/// IDs". A returned window is a complete storage family inside the storage
/// named before it, whether or not its bounds were constants at its
/// producer, and it is never one exact path. An erased element selector
/// stays refused.
#[test]
fn a_returned_window_is_a_complete_family_within_its_enclosing_backing() {
    let labels = StructuralPathSegment::Field(TerminalIdentityIndex(7));
    let at = (semantic_vocabulary::BlockId::new(1).unwrap(), 0);
    let (start, end) = (ValueId::new(1).unwrap(), ValueId::new(2).unwrap());
    let window = Projection::new(std::slice::from_ref(&labels)).with_window(start, end, at);
    for returned in [
        window.clone().without_runtime_coordinates(),
        window.clone().without_runtime_coordinates_with(
            |value| Some(if value == start { 2 } else { 4 }),
            |_| true,
        ),
    ] {
        assert_eq!(
            returned.validate_captured_storage_address(|_| false),
            Ok(None)
        );
        assert!(returned.captured_address_path().is_err());
        assert_eq!(returned.captured_storage_path(), None);
        assert_eq!(
            returned.captured_window_carrier_path(),
            Some((vec![labels.clone()], 1))
        );
        assert_eq!(returned.path.as_slice(), std::slice::from_ref(&labels));
        assert!(!returned.exact);
        assert!(returned.captured_window_input_path(|_| true).is_none());
        assert_eq!(
            returned.enclosing_window_input_path(|_| false),
            Some(std::slice::from_ref(&labels))
        );
        assert!(
            returned
                .then(&Projection::new(&[StructuralPathSegment::FixedIndex(0)]))
                .enclosing_window_input_path(|_| true)
                .is_none()
        );
    }

    let selector = StructuralPathSegment::RuntimeIndex {
        index: ValueId::new(3).unwrap(),
        obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
    };
    assert!(window.enclosing_window_input_path(|_| false).is_none());
    assert!(
        Projection::new(&[StructuralPathSegment::Referent])
            .with_window(start, end, at)
            .without_runtime_coordinates()
            .enclosing_window_input_path(|_| true)
            .is_none()
    );
    let element = Projection::new(&[labels, selector]).without_runtime_coordinates();
    assert!(element.enclosing_window_input_path(|_| true).is_none());
    assert_eq!(
        element.validate_captured_storage_address(|_| true),
        Err("captured storage address has an erased element selector")
    );
}

#[test]
fn window_reference_resolves_each_capture_once_and_checks_view_authority() {
    use terminal_psi::{ArrayExtent, StructuralAccess, StructuralTypeShape};
    let element = structural_decl(
        1,
        StructuralTypeShape::PrimitiveScalar(semantic_vocabulary::ScalarType::BooleanBits(
            semantic_vocabulary::BooleanWidth::BYTE,
        )),
    );
    let array = structural_decl(
        2,
        StructuralTypeShape::FixedArray {
            element: element.id,
            length: ArrayExtent::Literal(2),
        },
    );
    let view = structural_decl(
        3,
        StructuralTypeShape::ElementView {
            element: element.id,
            access: None,
        },
    );
    let reference = structural_decl(
        4,
        StructuralTypeShape::Reference {
            referent: array.id,
            access: StructuralAccess::SharedBorrow,
        },
    );
    let writable = structural_decl(
        5,
        StructuralTypeShape::Reference {
            referent: array.id,
            access: StructuralAccess::MutableBorrow,
        },
    );
    let outer = structural_decl(
        6,
        StructuralTypeShape::FixedArray {
            element: array.id,
            length: ArrayExtent::Literal(2),
        },
    );
    let types = [&element, &array, &view, &reference, &writable, &outer];
    let position = (BlockId::new(1).unwrap(), 0);
    let projection =
        Projection::window(ValueId::new(1).unwrap(), ValueId::new(2).unwrap(), position).then(
            &Projection::new(&[StructuralPathSegment::RepresentationView {
                structural_type: array.id,
                stored_scalar: None,
            }]),
        );
    for (root, target, access, allowed) in [
        (array.id, reference.id, None, true),
        (view.id, reference.id, None, false),
        (
            view.id,
            reference.id,
            Some(StructuralAccess::SharedBorrow),
            true,
        ),
        (
            view.id,
            writable.id,
            Some(StructuralAccess::SharedBorrow),
            false,
        ),
        (
            view.id,
            writable.id,
            Some(StructuralAccess::MutableBorrow),
            true,
        ),
    ] {
        let mut visits = 0;
        let backing = projection.captured_window_reference_backing(
            types.into_iter(),
            root,
            target,
            access,
            |capture| {
                visits += 1;
                capture == position
            },
        );
        assert_eq!(visits, 1);
        assert_eq!(
            backing,
            allowed.then_some((Vec::new(), false)),
            "{root:?} {target:?} {access:?}"
        );
    }
    assert!(
        projection
            .captured_array_window(types.into_iter(), view.id, |_| true)
            .is_none()
    );
    let prefix = [StructuralPathSegment::FixedIndex(1)];
    let nested = Projection::new(&prefix).then(&projection);
    let window = nested
        .window_presentation(types.into_iter(), outer.id, |_| true)
        .unwrap();
    assert!(matches!(window.path, std::borrow::Cow::Owned(_)));
    let original = window.path.as_ptr();
    let backing = window.into_backing();
    assert_eq!(backing, prefix);
    assert_eq!(backing.as_ptr(), original);
}

#[test]
fn a_byte_offset_in_a_word_array_is_not_an_element_index() {
    use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType};
    use terminal_psi::{ArrayExtent, StructuralTypeShape};

    let word = structural_decl(
        1,
        StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 16).unwrap(),
        )),
    );
    let array = |id, length| {
        structural_decl(
            id,
            StructuralTypeShape::FixedArray {
                element: word.id,
                length: ArrayExtent::Literal(length),
            },
        )
    };
    let backing = array(2, 4);
    let pair = array(3, 2);
    let types = [&word, &backing, &pair];
    let at = (semantic_vocabulary::BlockId::new(1).unwrap(), 0);
    let (start, end) = (ValueId::new(1).unwrap(), ValueId::new(2).unwrap());
    let view = Projection::new(&[StructuralPathSegment::RepresentationView {
        structural_type: pair.id,
        stored_scalar: None,
    }]);
    let elements = Projection::window(start, end, at);
    for (range, expected) in [
        (elements.clone(), Some((start, end))),
        (elements.with_window(start, end, (at.0, 1)), None),
        (
            Projection::new(&[]).with_presented_window(start, end, at, Some(pair.id)),
            None,
        ),
    ] {
        let projection = range.then(&view);
        let offsets = projection
            .captured_array_window(types.into_iter(), backing.id, |position| {
                position.0 == at.0 && position.1 <= 1
            })
            .and_then(|window| window.element_offsets);
        assert_eq!(offsets, expected);
    }
}

#[test]
fn mutually_recursive_windows_keep_one_repeated_cycle_while_presentation_cycles_drop() {
    use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType};
    use terminal_psi::{ArrayExtent, StructuralTypeShape};

    let at_a = (semantic_vocabulary::BlockId::new(1).unwrap(), 0);
    let at_b = (semantic_vocabulary::BlockId::new(1).unwrap(), 1);
    let (start, end) = (ValueId::new(1).unwrap(), ValueId::new(2).unwrap());
    let win_a = Projection::window(start, end, at_a);
    let win_b = Projection::window(start, end, at_b);
    let cycle = win_a.then(&win_b).then(&win_a);
    assert!(cycle.enclosing_window_input_path(|_| true) == Some(&[]));
    let steps = cycle
        .address
        .as_ref()
        .expect("window cycle remains bounded");
    assert_eq!(steps.len(), 2);
    assert!(
        steps
            .iter()
            .all(|step| matches!(step, AddressStep::Window { repeated: true, .. }))
    );

    let byte = structural_decl(
        1,
        StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 8).unwrap(),
        )),
    );
    let view = Projection::new(&[StructuralPathSegment::RepresentationView {
        structural_type: structural_decl(
            2,
            StructuralTypeShape::FixedArray {
                element: byte.id,
                length: ArrayExtent::Literal(4),
            },
        )
        .id,
        stored_scalar: None,
    }]);
    let blocked = win_a.then(&view).then(&win_b).then(&win_a);
    assert!(blocked.address.is_none());
}

#[test]
fn captured_window_or_storage_address_allows_trailing_windows_only() {
    let at = (semantic_vocabulary::BlockId::new(1).unwrap(), 0);
    let field_a = StructuralPathSegment::Field(TerminalIdentityIndex(7));
    let field_b = StructuralPathSegment::Field(TerminalIdentityIndex(8));
    let selector = StructuralPathSegment::RuntimeIndex {
        index: ValueId::new(3).unwrap(),
        obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
    };
    let (start, end) = (ValueId::new(1).unwrap(), ValueId::new(2).unwrap());
    let path_before_window = [
        StructuralPathSegment::Referent,
        field_a.clone(),
        selector,
        field_b.clone(),
    ];
    let path_without_runtime = [
        StructuralPathSegment::Referent,
        field_a.clone(),
        StructuralPathSegment::FixedIndex(2),
        field_b.clone(),
    ];
    let projection = Projection::new(&path_before_window)
        .at(at)
        .with_window(start, end, at);
    let backing = projection
        .captured_window_or_storage_address(|position| position == at)
        .unwrap();
    assert!(matches!(backing, std::borrow::Cow::Borrowed(_)));
    assert_eq!(backing.as_ref(), &path_before_window);
    assert!(
        Projection::new(&path_before_window)
            .captured_window_or_storage_address(|_| true)
            .is_none()
    );
    assert_eq!(
        Projection::new(&path_without_runtime)
            .with_window(start, end, at)
            .without_runtime_coordinates()
            .captured_window_or_storage_address(|position| position == at)
            .as_deref(),
        Some(path_without_runtime.as_slice())
    );
    assert_eq!(
        projection
            .then(&Projection::new(&[field_a]))
            .captured_window_or_storage_address(|position| position == at),
        None
    );
    assert_eq!(
        Projection::new(&[field_b])
            .at(at)
            .with_window(start, end, at)
            .then(
                &Projection::new(&[StructuralPathSegment::RuntimeIndex {
                    index: ValueId::new(4).unwrap(),
                    obligation: semantic_vocabulary::ObligationId::new(2).unwrap(),
                }])
                .without_runtime_coordinates()
            )
            .captured_window_or_storage_address(|_| true),
        None
    );
}

#[test]
fn view_backing_joins_distinct_captures_only_after_validating_trailing_windows() {
    let block = BlockId::new(1).unwrap();
    let selector = |index| StructuralPathSegment::RuntimeIndex {
        index: ValueId::new(index).unwrap(),
        obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
    };
    let projection = Projection::new(&[selector(1)])
        .at((block, 1))
        .then(&Projection::new(&[selector(2)]).at((block, 2)))
        .with_window(
            ValueId::new(3).unwrap(),
            ValueId::new(4).unwrap(),
            (block, 3),
        );
    let backing = projection
        .captured_window_or_storage_address(|_| true)
        .unwrap();
    assert!(matches!(backing, std::borrow::Cow::Owned(_)));
    assert_eq!(backing.as_ref(), &[selector(1), selector(2)]);
    for missing in 1..=3 {
        assert!(
            projection
                .captured_window_or_storage_address(|position| position != (block, missing))
                .is_none()
        );
    }
}

#[test]
fn window_presentation_input_path_requires_plain_owned_array_elements() {
    use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType};
    use terminal_psi::{ArrayExtent, StructuralAccess, StructuralTypeShape};

    let byte = structural_decl(
        1,
        StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 8).unwrap(),
        )),
    );
    let ref_byte = structural_decl(
        2,
        StructuralTypeShape::Reference {
            referent: byte.id,
            access: StructuralAccess::SharedBorrow,
        },
    );
    let plain_array = structural_decl(
        3,
        StructuralTypeShape::FixedArray {
            element: byte.id,
            length: ArrayExtent::Literal(4),
        },
    );
    let ref_array = structural_decl(
        4,
        StructuralTypeShape::FixedArray {
            element: ref_byte.id,
            length: ArrayExtent::Literal(4),
        },
    );
    let types = [&byte, &ref_byte, &plain_array, &ref_array];
    let at = (semantic_vocabulary::BlockId::new(1).unwrap(), 0);
    let (start, end) = (ValueId::new(1).unwrap(), ValueId::new(2).unwrap());
    let field = StructuralPathSegment::Field(TerminalIdentityIndex(7));
    let index = StructuralPathSegment::RuntimeIndex {
        index: ValueId::new(3).unwrap(),
        obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
    };
    let plain_view = Projection::new(&[StructuralPathSegment::RepresentationView {
        structural_type: plain_array.id,
        stored_scalar: None,
    }]);
    let ref_view = Projection::new(&[StructuralPathSegment::RepresentationView {
        structural_type: ref_array.id,
        stored_scalar: None,
    }]);
    let idx_proj = Projection::new(&[index]).at(at);
    let base = Projection::new(std::slice::from_ref(&field)).with_window(start, end, at);
    let ok = base.then(&plain_view).then(&idx_proj);
    assert_eq!(
        ok.window_presentation_input_path(types.into_iter(), |p| p == at),
        Some(std::slice::from_ref(&field))
    );
    let bad = base.then(&ref_view).then(&idx_proj);
    assert_eq!(
        bad.window_presentation_input_path(types.into_iter(), |p| p == at),
        None
    );
}

#[test]
fn access_through_a_window_keeps_the_field_of_the_selected_element() {
    use crate::descriptors::descriptor_lifetimes::{
        DescriptorContentsQuery, DescriptorContentsStep, StructuralTypeIndex,
    };
    use semantic_vocabulary::{BlockId, ObligationId, ScalarType, StructuralFieldId};
    use terminal_psi::{
        ArrayExtent, BindingRelevance, StructuralFieldDeclaration, StructuralFieldType,
        StructuralRecordStorage, StructuralTypeShape,
    };

    let flag = structural_decl(
        1,
        StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
            semantic_vocabulary::BooleanWidth::BYTE,
        )),
    );
    let row = structural_decl(
        2,
        StructuralTypeShape::Record {
            fields: vec![StructuralFieldDeclaration {
                declaration_identity: Default::default(),
                inline_carrier: None,
                id: StructuralFieldId::new(1).unwrap(),
                identity: TerminalIdentityIndex(7),
                relevance: BindingRelevance::Relevant,
                field_type: StructuralFieldType::Structural(flag.id),
                storage: None,
            }],
            storage: StructuralRecordStorage::Packed,
        },
    );
    let rows = structural_decl(
        3,
        StructuralTypeShape::FixedArray {
            element: row.id,
            length: ArrayExtent::Literal(4),
        },
    );
    let (member, element, root) = (flag.id, row.id, rows.id);
    let declarations = [flag, row, rows];
    let types = StructuralTypeIndex::new(&declarations);
    let query = DescriptorContentsQuery {
        root: PlaceId::new(1).unwrap(),
        steps: Vec::new(),
    };
    let at = (BlockId::new(1).unwrap(), 0);
    let window = Projection::window(ValueId::new(1).unwrap(), ValueId::new(2).unwrap(), at);
    let index = Projection::new(&[StructuralPathSegment::RuntimeIndex {
        index: ValueId::new(3).unwrap(),
        obligation: ObligationId::new(1).unwrap(),
    }]);
    let captured = index.clone().at(at);
    let field = Projection::new(&[StructuralPathSegment::Field(TerminalIdentityIndex(7))]);
    let select = |projection: &Projection| {
        query.access_bound(&types, root, projection, false, |position| position == at)
    };
    for selector in [
        captured.clone(),
        captured.without_runtime_coordinates_with(|_| None, |position| position == at),
    ] {
        let access = window.then(&selector).then(&field);
        let bound = select(&access).unwrap();
        assert_eq!(bound.steps.len(), 2);
        assert_eq!(bound.steps[0], DescriptorContentsStep::any_element(element));
        assert_eq!(
            bound.selected_type_indexed(&types, root),
            Some(Some(member))
        );
        assert!(
            query
                .access_bound(&types, root, &access, false, |_| false)
                .is_none()
        );
    }
    assert!(select(&window.then(&field)).is_none());
    let uncaptured = window
        .then(&index.without_runtime_coordinates())
        .then(&field);
    assert!(select(&uncaptured).is_none());
}

#[test]
fn captured_window_element_bound_path_bounds_indexed_element_prefix_before_trailing_windows() {
    use terminal_psi::ReferenceOriginProjection::{Element, Exact};

    let at = (semantic_vocabulary::BlockId::new(1).unwrap(), 0);
    let other_at = (semantic_vocabulary::BlockId::new(2).unwrap(), 0);
    let (start, end) = (ValueId::new(1).unwrap(), ValueId::new(2).unwrap());
    let index = StructuralPathSegment::RuntimeIndex {
        index: ValueId::new(3).unwrap(),
        obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
    };
    let field_a = StructuralPathSegment::Field(TerminalIdentityIndex(7));
    let field_v = StructuralPathSegment::Field(TerminalIdentityIndex(8));

    // Positive: runtime-indexed element -> nested field -> trailing erased window.
    let runtime_then_erased_window = Projection::new(std::slice::from_ref(&index))
        .at(at)
        .then(&Projection::new(&[field_a.clone(), field_v.clone()]))
        .then(&Projection::window(start, end, at).without_runtime_coordinates());
    assert_eq!(
        runtime_then_erased_window.captured_window_element_bound_path(|p| p == at),
        Some(vec![
            Element,
            Exact(field_a.clone()),
            Exact(field_v.clone())
        ])
    );

    // Positive: captured erased element -> nested field -> trailing live window.
    let erased_elem_then_window = Projection::new(std::slice::from_ref(&index))
        .at(at)
        .without_runtime_coordinates_with(|_| None, |p| p == at)
        .then(&Projection::new(&[field_a.clone(), field_v.clone()]))
        .then(&Projection::window(start, end, at));
    assert_eq!(
        erased_elem_then_window.captured_window_element_bound_path(|p| p == at),
        Some(vec![
            Element,
            Exact(field_a.clone()),
            Exact(field_v.clone())
        ])
    );

    // Negative: stale capture position is refused.
    assert_eq!(
        runtime_then_erased_window.captured_window_element_bound_path(|p| p == other_at),
        None
    );

    // Negative: no trailing window returns None (handled by captured_element_bound_path).
    let no_window = Projection::new(std::slice::from_ref(&index))
        .at(at)
        .then(&Projection::new(&[field_a.clone(), field_v.clone()]));
    assert_eq!(
        no_window.captured_window_element_bound_path(|p| p == at),
        None
    );

    // Negative: field projection after a window is refused.
    let field_after_window =
        runtime_then_erased_window.then(&Projection::new(std::slice::from_ref(&field_a)));
    assert_eq!(
        field_after_window.captured_window_element_bound_path(|p| p == at),
        None
    );

    // Negative: uncaptured erased element is refused.
    let uncaptured = Projection::new(std::slice::from_ref(&index))
        .without_runtime_coordinates()
        .then(&Projection::new(&[field_a, field_v]))
        .then(&Projection::window(start, end, at));
    assert_eq!(
        uncaptured.captured_window_element_bound_path(|p| p == at),
        None
    );
}

#[test]
fn write_frame_actual_compatible_application_admits_lifetime_views_and_rejects_mismatched_shapes() {
    use crate::descriptors::descriptor_lifetimes::StructuralTypeIndex;
    use semantic_vocabulary::ScalarType;
    use terminal_psi::{ByteSequenceCarrier, StructuralAccess, StructuralTypeShape};

    let mut_byte_view = structural_decl(
        1,
        StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
            access: Some(StructuralAccess::MutableBorrow),
        }),
    );
    let bounded_mut_byte_view = structural_decl(
        2,
        StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedView {
            access: Some(StructuralAccess::MutableBorrow),
            capacity: 64,
        }),
    );
    let owned_bytes = structural_decl(
        3,
        StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedOwned { capacity: 64 }),
    );
    let word = structural_decl(
        4,
        StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
            semantic_vocabulary::BooleanWidth::BYTE,
        )),
    );
    let mut_word_view = structural_decl(
        5,
        StructuralTypeShape::ElementView {
            element: word.id,
            access: Some(StructuralAccess::MutableBorrow),
        },
    );
    let shared_word_view = structural_decl(
        6,
        StructuralTypeShape::ElementView {
            element: word.id,
            access: Some(StructuralAccess::SharedBorrow),
        },
    );
    let declarations = [
        mut_byte_view.clone(),
        bounded_mut_byte_view.clone(),
        owned_bytes.clone(),
        word.clone(),
        mut_word_view.clone(),
        shared_word_view.clone(),
    ];
    let types = StructuralTypeIndex::new(&declarations);

    // Positive: bounded and unbounded borrowed byte views match across lifetime instantiations.
    assert!(write_frame_actual_compatible_application(
        &types,
        Some(bounded_mut_byte_view.id),
        mut_byte_view.id,
    ));
    // Negative: owned fixed byte array does not match a borrowed byte view.
    assert!(!write_frame_actual_compatible_application(
        &types,
        Some(owned_bytes.id),
        mut_byte_view.id,
    ));
    // Negative: shared element view does not match a mutable element view or byte view.
    assert!(!write_frame_actual_compatible_application(
        &types,
        Some(shared_word_view.id),
        mut_word_view.id,
    ));
    assert!(!write_frame_actual_compatible_application(
        &types,
        Some(mut_word_view.id),
        mut_byte_view.id,
    ));

    // Fixed-array slice loans: [u16; 4] -> @mutable [u16] and [u8; 4] -> @mutable [u8].
    let u8_scalar = structural_decl(
        7,
        StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 8)
                .unwrap(),
        )),
    );
    let u16_scalar = structural_decl(
        8,
        StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 16)
                .unwrap(),
        )),
    );
    let u32_scalar = structural_decl(
        9,
        StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 32)
                .unwrap(),
        )),
    );
    let u16_array = structural_decl(
        10,
        StructuralTypeShape::FixedArray {
            element: u16_scalar.id,
            length: terminal_psi::ArrayExtent::Literal(4),
        },
    );
    let u8_array = structural_decl(
        11,
        StructuralTypeShape::FixedArray {
            element: u8_scalar.id,
            length: terminal_psi::ArrayExtent::Literal(4),
        },
    );
    let mut_u16_view = structural_decl(
        12,
        StructuralTypeShape::ElementView {
            element: u16_scalar.id,
            access: Some(StructuralAccess::MutableBorrow),
        },
    );
    let param_u16_view = structural_decl(
        13,
        StructuralTypeShape::ElementView {
            element: u16_scalar.id,
            access: None,
        },
    );
    let mut_u32_view = structural_decl(
        14,
        StructuralTypeShape::ElementView {
            element: u32_scalar.id,
            access: Some(StructuralAccess::MutableBorrow),
        },
    );
    let loan_declarations = [
        mut_byte_view.clone(),
        bounded_mut_byte_view.clone(),
        u8_scalar,
        u16_scalar,
        u32_scalar,
        u16_array.clone(),
        u8_array.clone(),
        mut_u16_view.clone(),
        param_u16_view.clone(),
        mut_u32_view.clone(),
    ];
    let loan_types = StructuralTypeIndex::new(&loan_declarations);
    assert!(write_frame_actual_compatible_application(
        &loan_types,
        Some(mut_u16_view.id),
        param_u16_view.id,
    ));
    assert!(write_frame_actual_compatible_application(
        &loan_types,
        Some(u16_array.id),
        mut_u16_view.id,
    ));
    assert!(write_frame_actual_compatible_application(
        &loan_types,
        Some(u8_array.id),
        mut_byte_view.id,
    ));
    assert!(!write_frame_actual_compatible_application(
        &loan_types,
        Some(u16_array.id),
        mut_u32_view.id,
    ));
    assert!(!write_frame_actual_compatible_application(
        &loan_types,
        Some(u16_array.id),
        mut_byte_view.id,
    ));
    assert_eq!(
        write_frame_selected_type(
            &loan_types,
            u16_array.id,
            &[StructuralPathSegment::FixedRange { start: 1, end: 3 }],
            mut_u16_view.id,
        ),
        Some(u16_array.id),
    );
}

#[test]
fn precise_call_write_regions_slab_matches_blocks_with_cleared_callee_blocks() {
    use semantic_vocabulary::{
        BlockId, ContractId, EdgeId, IntegerSign, IntegerType, MachineId, OperationId, PlaceId,
        StructuralCaseId, StructuralFieldId, StructuralPlaceKind, StructuralTypeId,
    };
    use terminal_psi::machines::body_slab::WaveBodyBuilder;
    use terminal_psi::{
        BindingRelevance, Block, MachineContract, Operation, OperationKind, OperationResult,
        RegisterTargetApplicability, StructuralAccess, StructuralArgument,
        StructuralCaseDeclaration, StructuralFieldDeclaration, StructuralFieldType,
        StructuralMultiplicity, StructuralParameterDeclaration, StructuralPlaceDeclaration,
        StructuralTypeShape, TerminalIdentityIndex, TerminalMachine, TerminalModule, Terminator,
    };

    let sum_ty = StructuralTypeId::new(1).unwrap();
    let case_id = StructuralCaseId::new(1).unwrap();
    let field_id = StructuralFieldId::new(1).unwrap();
    let u8_ty = semantic_vocabulary::ScalarType::Integer(
        IntegerType::new(IntegerSign::Unsigned, 8).unwrap(),
    );

    let mut module = TerminalModule::declarations();
    module.types.structural_types = vec![structural_decl(
        sum_ty.get(),
        StructuralTypeShape::Sum {
            cases: vec![StructuralCaseDeclaration {
                declaration_identity: Default::default(),
                id: case_id,
                identity: TerminalIdentityIndex(2),
                fields: vec![StructuralFieldDeclaration {
                    declaration_identity: Default::default(),
                    inline_carrier: None,
                    id: field_id,
                    field_type: StructuralFieldType::Scalar(u8_ty),
                    identity: TerminalIdentityIndex(3),
                    relevance: BindingRelevance::Relevant,
                    storage: None,
                }],
            }],
        },
    )];

    let param_decl = StructuralParameterDeclaration {
        place: PlaceId::new(1).unwrap(),
        position: 0,
        structural_type: sum_ty,
        multiplicity: StructuralMultiplicity::Unrestricted,
        access: StructuralAccess::MutableBorrow,
        qualifications: Default::default(),
        projected_qualifications: Default::default(),
        additional_input_qualifications: Default::default(),
    };
    let place_decl = StructuralPlaceDeclaration {
        id: PlaceId::new(1).unwrap(),
        kind: StructuralPlaceKind::Parameter { position: 0 },
    };

    let call_op = Operation::unsuspended(
        OperationId::new(1).unwrap(),
        OperationResult::Unit,
        OperationKind::CallUnit {
            callee: MachineId::new(2).unwrap(),
            arguments: Default::default(),
            erased_arguments: Default::default(),
            erased_proof_arguments: Default::default(),
            structural_arguments: vec![StructuralArgument::whole(
                PlaceId::new(1).unwrap(),
                StructuralAccess::MutableBorrow,
            )]
            .into(),
            claim_transfers: Default::default(),
            requirement_obligations: Default::default(),
            crash_continuations: Default::default(),
        },
    );

    let mut caller_contract = MachineContract::empty(ContractId::new(1).unwrap());
    caller_contract.structural_parameters = vec![param_decl.clone()];
    let mut caller_block = Block::plain(
        BlockId::new(1).unwrap(),
        Vec::new(),
        Terminator::ReturnUnit {
            edge: EdgeId::new(1).unwrap(),
            cleanup_actions: Vec::new().into(),
        },
    );
    caller_block.operations = vec![call_op.clone()].into();
    let caller = TerminalMachine {
        assembly_target_requirement: RegisterTargetApplicability::Any,
        assembly_verbatim: false,
        id: MachineId::new(1).unwrap(),
        attachment: None,
        ranked_scc: None,
        structural_places: vec![place_decl].into(),
        block_entry_claims: Default::default(),
        call_formations: Default::default(),
        loan_completions: Default::default(),
        content_identity_reshuffles: Default::default(),
        content_partition_compositions: Default::default(),
        entry: BlockId::new(1).unwrap(),
        blocks: vec![caller_block].into(),
        contract: caller_contract,
    };

    let mut callee_contract = MachineContract::empty(ContractId::new(2).unwrap());
    callee_contract.structural_parameters = vec![param_decl];
    callee_contract.published_writes = Some(vec![(0, Vec::new())]);
    let mut callee_block = Block::plain(
        BlockId::new(1).unwrap(),
        Vec::new(),
        Terminator::ReturnUnit {
            edge: EdgeId::new(1).unwrap(),
            cleanup_actions: Vec::new().into(),
        },
    );
    callee_block.operations = vec![
        Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Scalar(terminal_psi::ValueDeclaration {
                id: ValueId::new(1).unwrap(),
                scalar_type: u8_ty,
                qualifications: Default::default(),
                secrecy: Default::default(),
            }),
            OperationKind::IntegerConstant {
                value: semantic_vocabulary::IntegerValue::Unsigned(3),
            },
        ),
        Operation::unsuspended(
            OperationId::new(2).unwrap(),
            OperationResult::Unit,
            OperationKind::StructuralScalarFieldStore {
                destination: PlaceId::new(1).unwrap(),
                path: vec![StructuralPathSegment::Case(case_id)],
                field: field_id,
                value: ValueId::new(1).unwrap(),
                range_obligation: None,
            },
        ),
    ]
    .into();
    let callee = TerminalMachine {
        assembly_target_requirement: RegisterTargetApplicability::Any,
        assembly_verbatim: false,
        id: MachineId::new(2).unwrap(),
        attachment: None,
        ranked_scc: None,
        structural_places: vec![place_decl].into(),
        block_entry_claims: Default::default(),
        call_formations: Default::default(),
        loan_completions: Default::default(),
        content_identity_reshuffles: Default::default(),
        content_partition_compositions: Default::default(),
        entry: BlockId::new(1).unwrap(),
        blocks: vec![callee_block].into(),
        contract: callee_contract,
    };

    module.machines.push(caller);
    module.machines.push(callee);

    let mut builder = WaveBodyBuilder::new(0);
    let spans: Vec<_> = module
        .machines
        .iter()
        .map(|m| builder.push_blocks(&m.blocks))
        .collect();
    let slab = builder.finish();
    let mut cleared = module.clone();
    for m in &mut cleared.machines {
        m.blocks.clear();
    }

    let rows = crate::descriptor_results::terminal_borrowed_storage_graph_from(
        &module,
        [MachineId::new(1).unwrap(), MachineId::new(2).unwrap()],
        &[],
    )
    .expect("borrowed storage graph");
    let mut analysis_blk =
        crate::descriptors::dataflow::DescriptorAnalysis::with_borrowed_storage_slots(
            &module.types.structural_types,
            crate::DescriptorRowView::from(rows.as_slice()),
        );
    let mut analysis_slb =
        crate::descriptors::dataflow::DescriptorAnalysis::with_borrowed_storage_slots(
            &cleared.types.structural_types,
            crate::DescriptorRowView::from(rows.as_slice()),
        );

    let assert_regions_eq = |left: &Option<Vec<CallWriteRegion>>,
                             right: &Option<Vec<CallWriteRegion>>| {
        match (left, right) {
            (None, None) => {}
            (Some(l), Some(r)) => {
                assert_eq!(l.len(), r.len());
                for (a, b) in l.iter().zip(r) {
                    assert_eq!(a.region.root, b.region.root);
                    assert_eq!(a.written_storage_path(), b.written_storage_path());
                    assert_eq!(a.shared_atomic, b.shared_atomic);
                    assert_eq!(a.referent_path, b.referent_path);
                }
            }
            _ => panic!("mismatched Option<Vec<CallWriteRegion>>"),
        }
    };

    let expected =
        precise_call_write_regions(&module, &module.machines[0], &call_op, &mut analysis_blk)
            .expect("block precise call write regions");
    let actual = precise_call_write_regions_slab(
        &cleared,
        &cleared.machines[0],
        &call_op,
        &slab,
        &spans,
        &mut analysis_slb,
    )
    .expect("slab precise call write regions");
    assert_regions_eq(&expected, &actual);

    // Bodyless callee parity (span.blocks_len == 0 matches callee.blocks.is_empty()).
    let mut bodyless_module = module.clone();
    bodyless_module.machines[1].blocks.clear();
    let mut bodyless_builder = WaveBodyBuilder::new(0);
    let bodyless_spans: Vec<_> = bodyless_module
        .machines
        .iter()
        .map(|m| bodyless_builder.push_blocks(&m.blocks))
        .collect();
    let bodyless_slab = bodyless_builder.finish();
    let mut bodyless_cleared = bodyless_module.clone();
    bodyless_cleared.machines[0].blocks.clear();

    let expected_bodyless = precise_call_write_regions(
        &bodyless_module,
        &bodyless_module.machines[0],
        &call_op,
        &mut analysis_blk,
    )
    .expect("bodyless block");
    let actual_bodyless = precise_call_write_regions_slab(
        &bodyless_cleared,
        &bodyless_cleared.machines[0],
        &call_op,
        &bodyless_slab,
        &bodyless_spans,
        &mut analysis_slb,
    )
    .expect("bodyless slab");
    assert_regions_eq(&expected_bodyless, &actual_bodyless);
}
