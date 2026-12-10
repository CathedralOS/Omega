use super::{
    ContentAlgebra, ContentAlgebraKind, ContentConservation, ContentDomainId, ContentPlaceSegment,
    ContentPlaceVersion, ContentProjectionIdentity, ContentStructuralPlace, ContentTerm, PlaceId,
    PropositionError, StructuralPlaceKind, content_conservation_report_fingerprint,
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
            segments: vec![ContentPlaceSegment::Field(field.to_owned())],
        },
    }
}

#[test]
fn separate_flattens_and_sorts_but_rejects_duplicate_authority() {
    let root = PlaceId::new(1).expect("place");
    let a = projection(root, ContentPlaceVersion::Current, "a");
    let b = projection(root, ContentPlaceVersion::Current, "b");
    let c = projection(root, ContentPlaceVersion::Current, "c");
    let nested = ContentTerm::Separate(vec![c.clone(), a.clone()]);

    assert_eq!(
        ContentTerm::separate([b.clone(), nested]),
        Ok(ContentTerm::Separate(vec![a.clone(), b.clone(), c]))
    );
    assert_eq!(
        ContentTerm::separate([a.clone(), a]),
        Err(PropositionError::NonCanonicalContentSeparationOrder)
    );
}

#[test]
fn structural_place_context_rejects_unknown_roots_and_entry_results() {
    let parameter = PlaceId::new(1).expect("parameter");
    let result = PlaceId::new(2).expect("result");
    let algebra = ContentAlgebra {
        kind: ContentAlgebraKind::IntervalSet,
        parameter: "Address".to_owned(),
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
            content_conservation_report_fingerprint(&conservation, |id| places.get(&id).copied()),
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
    let expr = ContentProjectionExpression::IntervalSet(vec![(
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
    assert_eq!(expr.report_fingerprint(&algebra), ref_hash.finish());

    let param = PlaceId::new(1).expect("param");
    let result = PlaceId::new(2).expect("result");
    let cons = ContentConservation::new(
        algebra,
        projection(param, ContentPlaceVersion::Entry, "bytes"),
        projection(result, ContentPlaceVersion::Current, "bytes"),
    );
    let places = BTreeMap::from([
        (param, StructuralPlaceKind::Parameter { position: 0 }),
        (result, StructuralPlaceKind::Result),
    ]);
    assert!(
        content_conservation_report_fingerprint(&cons, |id| places.get(&id).copied()).is_some()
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
    let a = projection(root, ContentPlaceVersion::Entry, "a");
    let b = projection(root, ContentPlaceVersion::Entry, "b");
    let c = projection(root, ContentPlaceVersion::Current, "c");
    let d = projection(root, ContentPlaceVersion::Current, "d");
    let algebra = ContentAlgebra {
        kind: ContentAlgebraKind::CountedQuantity,
        parameter: "Bytes".into(),
    };

    // ContentConservation::new canonicalizes left <= right, placing Projection before Separate.
    let flat_sep = ContentTerm::separate([b.clone(), a.clone()]).expect("flat");
    let flat_cons = ContentConservation::new(algebra.clone(), flat_sep, c.clone());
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
    let nested_sep = ContentTerm::Separate(vec![a, ContentTerm::Separate(vec![b, c]), d]);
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
