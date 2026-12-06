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
