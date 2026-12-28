// Unit tests for `ContentTerm::separate`, structural-place validation,
// streaming fingerprint byte equivalence, and projection traversal order.

use super::{
    ContentAlgebra, ContentAlgebraKind, ContentConservation, ContentDomainId, ContentPlaceSegment,
    ContentPlaceVersion, ContentProjectionIdentity, ContentStructuralPlace, ContentTerm, PlaceId,
    PropositionError, StructuralPlaceKind,
};
use crate::{Proposition, PropositionContext};
use std::collections::BTreeMap;

fn projection(root: PlaceId, version: ContentPlaceVersion, field: &str) -> ContentTerm {
    ContentTerm::Projection {
        projection: ContentProjectionIdentity {
            domain: ContentDomainId::new(1).expect("domain"),
            projection_report_fingerprint: 2,
        },
        subject: ContentStructuralPlace {
            version,
            root,
            segments: vec![ContentPlaceSegment::Field(field.into())],
        },
    }
}

#[test]
fn separate_flattens_and_sorts_but_rejects_duplicate_authority() {
    let root = PlaceId::new(1).expect("place");
    let first_field = projection(root, ContentPlaceVersion::Current, "a");
    let second_field = projection(root, ContentPlaceVersion::Current, "b");
    let third_field = projection(root, ContentPlaceVersion::Current, "c");
    let nested = ContentTerm::Separate(vec![third_field.clone(), first_field.clone()]);

    assert_eq!(
        ContentTerm::separate([second_field.clone(), nested]),
        Ok(ContentTerm::Separate(vec![
            first_field.clone(),
            second_field.clone(),
            third_field
        ]))
    );
    assert_eq!(
        ContentTerm::separate([first_field.clone(), first_field]),
        Err(PropositionError::NonCanonicalContentSeparationOrder)
    );
}

#[test]
fn structural_place_context_rejects_unknown_roots_and_entry_results() {
    let parameter = PlaceId::new(1).expect("parameter");
    let result = PlaceId::new(2).expect("result");
    let algebra = ContentAlgebra {
        kind: ContentAlgebraKind::IntervalSet,
        parameter: "Address".into(),
    };
    let proposition = |term: ContentTerm| {
        Proposition::ContentConservation(ContentConservation::new(
            algebra.clone(),
            term.clone(),
            term,
        ))
    };
    let context = PropositionContext::from_value_types_and_places(
        [],
        [
            (parameter, StructuralPlaceKind::Parameter { position: 0 }),
            (result, StructuralPlaceKind::Result),
        ],
    )
    .expect("context");

    assert_eq!(
        context.validate(&proposition(projection(
            PlaceId::new(3).expect("unknown"),
            ContentPlaceVersion::Current,
            "bytes",
        ))),
        Err(PropositionError::UnknownStructuralPlace(
            PlaceId::new(3).expect("unknown")
        ))
    );
    assert_eq!(
        context.validate(&proposition(projection(
            result,
            ContentPlaceVersion::Entry,
            "bytes",
        ))),
        Err(PropositionError::EntryResultStructuralPlace(result))
    );
}

#[test]
fn block_parameters_cannot_supply_entry_or_current_content_authority() {
    let place = PlaceId::new(1).expect("place");
    let places = BTreeMap::from([(
        place,
        StructuralPlaceKind::BlockParameter {
            block: crate::BlockId::new(2).expect("block"),
            position: 0,
        },
    )]);
    let context = PropositionContext::from_value_types_and_places(
        [],
        places.iter().map(|(place, kind)| (*place, *kind)),
    )
    .expect("block place context");
    for version in [ContentPlaceVersion::Entry, ContentPlaceVersion::Current] {
        let term = projection(place, version, "bytes");
        let conservation = ContentConservation::new(
            ContentAlgebra {
                kind: ContentAlgebraKind::IntervalSet,
                parameter: "Address".into(),
            },
            term.clone(),
            term,
        );
        assert_eq!(
            context.validate(&Proposition::ContentConservation(conservation.clone())),
            Err(PropositionError::UnsupportedContentLocalStructuralPlace(
                place
            ))
        );
        assert_eq!(
            conservation.report_fingerprint(|id| places.get(&id).copied()),
            None
        );
    }
}

#[test]
fn streaming_content_fingerprints_match_materialized_wire_bytes() {
    use super::{ContentProjectionExpression, ContentProjectionScalar, encode_fingerprint_string};

    let algebra = ContentAlgebra {
        kind: ContentAlgebraKind::IntervalSet,
        parameter: "Address".into(),
    };
    let expression = ContentProjectionExpression::IntervalSet(vec![(
        ContentProjectionScalar::SubjectField(vec!["base".into()]),
        ContentProjectionScalar::Add(
            Box::new(ContentProjectionScalar::SubjectField(vec!["base".into()])),
            Box::new(ContentProjectionScalar::Natural("8".into())),
        ),
    )]);
    let mut expected = vec![3u8];
    encode_fingerprint_string("Address", &mut expected);
    expected.push(3);
    expected.extend_from_slice(&1u64.to_le_bytes());
    expected.push(1);
    expected.extend_from_slice(&1u64.to_le_bytes());
    encode_fingerprint_string("base", &mut expected);
    expected.push(5);
    expected.push(1);
    expected.push(1);
    expected.extend_from_slice(&1u64.to_le_bytes());
    encode_fingerprint_string("base", &mut expected);
    expected.push(3);
    encode_fingerprint_string("8", &mut expected);
    let mut ref_hash = wire::fnv1a::Fnv1a::new();
    ref_hash.bytes(&expected);
    assert_eq!(expression.report_fingerprint(&algebra), ref_hash.finish());

    let parameter = PlaceId::new(1).expect("param");
    let result = PlaceId::new(2).expect("result");
    let cons = ContentConservation::new(
        algebra,
        projection(parameter, ContentPlaceVersion::Entry, "bytes"),
        projection(result, ContentPlaceVersion::Current, "bytes"),
    );
    let places = BTreeMap::from([
        (parameter, StructuralPlaceKind::Parameter { position: 0 }),
        (result, StructuralPlaceKind::Result),
    ]);
    assert!(
        cons.report_fingerprint(|id| places.get(&id).copied())
            .is_some()
    );
}

#[test]
fn content_scalar_leaf_paths_and_projection_visits_preserve_exact_order() {
    use super::ContentProjectionScalar;
    use std::cmp::Ordering;

    let leaf = ContentProjectionScalar::SubjectField(vec!["len".into()]);
    assert_eq!(leaf.clone(), leaf);
    assert_eq!(leaf.cmp(&leaf), Ordering::Equal);

    let nested = ContentProjectionScalar::Add(
        Box::new(ContentProjectionScalar::Successor(Box::new(leaf.clone()))),
        Box::new(ContentProjectionScalar::Natural("3".into())),
    );
    let cloned = nested.clone();
    assert_eq!(nested, cloned);
    assert_eq!(nested.cmp(&cloned), Ordering::Equal);
    assert_eq!(leaf.cmp(&nested), Ordering::Less);

    let root = PlaceId::new(1).expect("place");
    let first_entry_field = projection(root, ContentPlaceVersion::Entry, "a");
    let second_entry_field = projection(root, ContentPlaceVersion::Entry, "b");
    let first_current_field = projection(root, ContentPlaceVersion::Current, "c");
    let second_current_field = projection(root, ContentPlaceVersion::Current, "d");
    let algebra = ContentAlgebra {
        kind: ContentAlgebraKind::Quantity,
        parameter: "Bytes".into(),
    };

    // ContentConservation::new canonicalizes left <= right, placing Projection before Separate.
    let flat_sep = ContentTerm::separate([second_entry_field.clone(), first_entry_field.clone()])
        .expect("flat");
    let flat_cons =
        ContentConservation::new(algebra.clone(), flat_sep, first_current_field.clone());
    let mut visited = Vec::new();
    flat_cons
        .try_for_each_projection::<()>(|_, subject| {
            visited.push(subject.segments.clone());
            Ok(())
        })
        .expect("visit");
    assert_eq!(
        visited,
        vec![
            vec![ContentPlaceSegment::Field("c".into())],
            vec![ContentPlaceSegment::Field("a".into())],
            vec![ContentPlaceSegment::Field("b".into())],
        ]
    );

    // Unvalidated nested Separate still visits left-to-right in depth-first order.
    let nested_sep = ContentTerm::Separate(vec![
        first_entry_field,
        ContentTerm::Separate(vec![second_entry_field, first_current_field]),
        second_current_field,
    ]);
    let nested_cons = ContentConservation::new(
        algebra,
        nested_sep,
        projection(root, ContentPlaceVersion::Current, "e"),
    );
    let mut nested_visited = Vec::new();
    nested_cons
        .try_for_each_projection::<()>(|_, subject| {
            nested_visited.push(subject.segments.clone());
            Ok(())
        })
        .expect("visit nested");
    assert_eq!(
        nested_visited,
        vec![
            vec![ContentPlaceSegment::Field("e".into())],
            vec![ContentPlaceSegment::Field("a".into())],
            vec![ContentPlaceSegment::Field("b".into())],
            vec![ContentPlaceSegment::Field("c".into())],
            vec![ContentPlaceSegment::Field("d".into())],
        ]
    );
}
