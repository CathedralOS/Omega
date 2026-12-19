// Tests for `NativePublicationFacts` sealing, `Arc` payload sharing, digest commitment, and ordering/alignment rejections.

use super::*;

fn function() -> NativeFunctionPublication {
    let operation = OperationId::new(1).unwrap();
    NativeFunctionPublication {
        call_targets: Vec::new(),
        machine: MachineId::new(1).unwrap(),
        operation_count: 2,
        sites: vec![
            (PsiProvenance::Operation(operation), 0),
            (
                PsiProvenance::Edge(semantic_vocabulary::EdgeId::new(1).unwrap()),
                1,
            ),
        ],
        byte_literals: vec![NativeByteLiteral {
            operation,
            place: PlaceId::new(1).unwrap(),
            alignment: 1,
            bytes: Arc::from(b"kept".as_slice()),
        }],
    }
}

#[test]
fn publication_shares_payloads_and_commits_exact_sites_and_bytes() {
    let row = function();
    let bytes = Arc::clone(&row.byte_literals[0].bytes);
    let facts = NativePublicationFacts::seal(vec![row.clone()], Default::default()).unwrap();
    let copy = facts.clone();
    assert!(Arc::ptr_eq(&facts.functions, &copy.functions));
    assert!(Arc::ptr_eq(
        &bytes,
        &facts.functions()[0].byte_literals[0].bytes
    ));
    let mut encoded = Vec::new();
    facts.encode(&mut encoded);
    assert_eq!(
        facts.identity_bytes(),
        ::wire::digest_encoder::content_identity(&encoded)
    );
    let mut ordinal = row.clone();
    ordinal.sites[0].1 = 1;
    assert_ne!(
        facts.identity_bytes(),
        NativePublicationFacts::seal(vec![ordinal], Default::default())
            .unwrap()
            .identity_bytes()
    );
    let mut literal = row.clone();
    literal.byte_literals[0].bytes = Arc::from(b"other".as_slice());
    assert_ne!(
        facts.identity_bytes(),
        NativePublicationFacts::seal(vec![literal], Default::default())
            .unwrap()
            .identity_bytes()
    );
    let mut aligned = row;
    aligned.byte_literals[0].alignment = 4;
    assert_ne!(
        facts.identity_bytes(),
        NativePublicationFacts::seal(vec![aligned], Default::default())
            .unwrap()
            .identity_bytes()
    );
}

#[test]
fn publication_commits_only_ordered_boundary_owners_from_its_roster() {
    let first = function();
    let mut second = first.clone();
    second.machine = MachineId::new(2).unwrap();
    let seal = |owners| {
        NativePublicationFacts::seal_with_boundary_owners(
            vec![first.clone(), second.clone()],
            Default::default(),
            owners,
        )
    };
    let facts = seal(vec![second.machine]).unwrap();
    assert!(!facts.owns_boundary(first.machine));
    assert!(facts.owns_boundary(second.machine));
    assert_ne!(
        facts.identity_bytes(),
        seal(Vec::new()).unwrap().identity_bytes()
    );
    let mut bytes = Vec::new();
    facts.encode(&mut bytes);
    assert_eq!(
        bytes.len(),
        encoded_len(
            &facts.functions,
            &facts.code_catalogs,
            &facts.boundary_owners
        )
    );
    assert_eq!(
        facts.identity_bytes(),
        ::wire::digest_encoder::content_identity(&bytes)
    );
    assert!(seal(vec![second.machine, first.machine]).is_err());
    assert!(seal(vec![first.machine, first.machine]).is_err());
    assert!(seal(vec![MachineId::new(3).unwrap()]).is_err());
}

#[test]
fn publication_refuses_duplicate_missing_and_out_of_range_source_rows() {
    let original = function();
    let mut duplicate = original.clone();
    duplicate.sites.push(duplicate.sites[1]);
    let mut missing = original.clone();
    missing.sites.remove(0);
    let mut outside = original.clone();
    outside.sites[0].1 = outside.operation_count;
    let mut literal = original.clone();
    literal.byte_literals.push(literal.byte_literals[0].clone());
    let mut zero_alignment = original.clone();
    zero_alignment.byte_literals[0].alignment = 0;
    let mut non_power_alignment = original.clone();
    non_power_alignment.byte_literals[0].alignment = 6;
    let mut over_pool_alignment = original.clone();
    over_pool_alignment.byte_literals[0].alignment = 32;
    for row in [
        duplicate,
        missing,
        outside,
        literal,
        zero_alignment,
        non_power_alignment,
        over_pool_alignment,
    ] {
        assert!(NativePublicationFacts::seal(vec![row], Default::default()).is_err());
    }
    assert!(
        NativePublicationFacts::seal(vec![original.clone(), original], Default::default()).is_err()
    );
}
