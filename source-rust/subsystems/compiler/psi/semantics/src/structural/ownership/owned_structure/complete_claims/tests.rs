// Unit tests for `complete_claims`: sparse claim rosters, duplicate-claim
// frontier refusal, and single-read sum-tag checks on components.

use super::*;
use terminal_psi::{
    BindingRelevance, StructuralFieldType, StructuralMultiplicity, StructuralRecordStorage,
    TerminalIdentityIndex,
};

fn empty(identity: u64) -> StructuralTypeDeclaration {
    StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        id: StructuralTypeId::new(identity).unwrap(),
        identity: TerminalIdentityIndex(1),
        owns_linear_claim: false,
        multiplicity: StructuralMultiplicity::Affine,
        no_code_affine_cleanup: true,
        descriptor_cleanup: true,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        quotient_carrier: None,
        scalar_restriction: None,
        requires: Vec::new(),
        shape: StructuralTypeShape::Record {
            storage: StructuralRecordStorage::Packed,
            fields: Vec::new(),
        },
    }
}

#[test]
fn claim_scratch_follows_declared_rows_with_sparse_identities() {
    let child = empty(u64::MAX - 1);
    let mut root = empty(7);
    root.multiplicity = StructuralMultiplicity::Linear;
    root.owns_linear_claim = true;
    let field = terminal_psi::StructuralFieldDeclaration {
        declaration_identity: Default::default(),
        id: semantic_vocabulary::StructuralFieldId::new(1).unwrap(),
        identity: TerminalIdentityIndex(2),
        relevance: BindingRelevance::Relevant,
        storage: None,
        field_type: StructuralFieldType::Structural(child.id),
        inline_carrier: None,
    };
    let StructuralTypeShape::Record { fields, .. } = &mut root.shape else {
        unreachable!()
    };
    fields.push(field);
    // Unsorted, widely separated IDs still get exactly two slots.
    let mut declarations = [child, root];
    let types = ClaimTypes::new(&declarations).unwrap();
    assert_eq!(types.roster.present.len(), 2);
    assert!(!contains_claim(declarations[0].id, &types).unwrap());
    assert!(contains_claim(declarations[1].id, &types).unwrap());
    super::super::validate_intrinsic_claim_roots(&declarations).unwrap();
    assert_eq!(
        super::super::intrinsic_claim_root_by(&types, declarations[1].id),
        Ok(true)
    );
    let paths = super::super::claim_catalogue(&types, declarations[1].id, 1).unwrap();
    assert_eq!(paths, vec![Vec::new()]);
    // A roster prepared once and read through another lookup over the same
    // declarations answers exactly as a freshly built one.
    let roster = ClaimRoster::prepare(&declarations).unwrap();
    let lookup = |identity| declarations.iter().find(|row| row.id == identity);
    let prepared = ClaimTypes::prepared(&lookup, &roster);
    for row in &declarations {
        assert_eq!(
            contains_claim(row.id, &prepared),
            contains_claim(row.id, &types)
        );
    }
    assert_eq!(
        super::super::claim_catalogue(&prepared, declarations[1].id, 1),
        Ok(paths.clone())
    );
    assert!(contains_claim(StructuralTypeId::new(99).unwrap(), &prepared).is_err());
    validate_complete_claim_frontier(
        &types,
        declarations[1].id,
        &[],
        paths.iter().map(Vec::as_slice),
        &|_, _| false,
    )
    .unwrap();
    assert!(
        validate_complete_claim_frontier(
            &types,
            declarations[1].id,
            &[],
            std::iter::empty(),
            &|_, _| false,
        )
        .is_err()
    );
    assert!(ClaimTypes::new([&declarations[0], &declarations[0]]).is_err());
    // Clearing the nominal root or forging a claim on the affine
    // child cannot evade the declaration checks.
    declarations[1].owns_linear_claim = false;
    assert!(super::super::validate_intrinsic_claim_roots(&declarations).is_err());
    declarations[0].owns_linear_claim = true;
    assert!(super::super::validate_intrinsic_claim_roots(&declarations).is_err());
    // A referenced type must be present in this exact roster.
    assert!(ClaimTypes::new([&declarations[1]]).is_err());
    let self_id = declarations[1].id;
    let StructuralTypeShape::Record { fields, .. } = &mut declarations[1].shape else {
        unreachable!()
    };
    fields[0].field_type = StructuralFieldType::Structural(self_id);
    assert!(ClaimTypes::new([&declarations[1]]).is_err());
}

#[test]
fn complete_frontier_cannot_spend_one_claim_on_two_fields() {
    let mut leaf = empty(1);
    leaf.owns_linear_claim = true;
    leaf.multiplicity = StructuralMultiplicity::Linear;
    let mut root = empty(2);
    let held = (1..=65)
        .map(|identity| [Path::Field(TerminalIdentityIndex(identity))])
        .collect::<Vec<_>>();
    let validate = |root: &StructuralTypeDeclaration| {
        let types = ClaimTypes::new([&leaf, root]).unwrap();
        validate_complete_claim_frontier(
            &types,
            root.id,
            &[],
            held.iter().map(|path| path.as_slice()),
            &|_, _| false,
        )
    };
    let StructuralTypeShape::Record { fields, .. } = &mut root.shape else {
        unreachable!()
    };
    for identity in (1..=65).rev() {
        fields.push(terminal_psi::StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            id: semantic_vocabulary::StructuralFieldId::new(u64::from(identity)).unwrap(),
            identity: TerminalIdentityIndex(identity),
            relevance: BindingRelevance::Relevant,
            storage: None,
            field_type: StructuralFieldType::Structural(leaf.id),
            inline_carrier: None,
        });
    }
    validate(&root).unwrap();
    // A repeated leaf in a malformed declaration cannot cover the unused claim.
    // Try both a slot above bit 63 and a path consumed in the sorted prefix.
    for (first, last) in [(65, 65), (1, 65), (1, 1)] {
        let StructuralTypeShape::Record { fields, .. } = &mut root.shape else {
            unreachable!()
        };
        fields[0].identity = TerminalIdentityIndex(first);
        fields[64].identity = TerminalIdentityIndex(last);
        assert_eq!(validate(&root).is_ok(), first != last);
    }
}

#[test]
fn a_component_reads_each_sum_tag_once_at_its_root_relative_path() {
    use std::cell::Cell;
    let mut leaf = empty(1);
    leaf.owns_linear_claim = true;
    leaf.multiplicity = StructuralMultiplicity::Linear;
    let mut component = empty(2);
    let active = StructuralCaseId::new(4).unwrap();
    let member = TerminalIdentityIndex(9);
    component.shape = StructuralTypeShape::Sum {
        cases: (1..=8)
            .map(|identity| {
                let id = StructuralCaseId::new(identity).unwrap();
                let mut fields = Vec::new();
                if id == active {
                    fields.push(terminal_psi::StructuralFieldDeclaration {
                        declaration_identity: Default::default(),
                        id: semantic_vocabulary::StructuralFieldId::new(1).unwrap(),
                        identity: member,
                        relevance: BindingRelevance::Relevant,
                        storage: None,
                        field_type: StructuralFieldType::Structural(leaf.id),
                        inline_carrier: None,
                    });
                }
                terminal_psi::StructuralCaseDeclaration {
                    id,
                    identity: TerminalIdentityIndex(u32::try_from(identity).unwrap()),
                    declaration_identity: Default::default(),
                    fields,
                }
            })
            .collect(),
    };
    let types = ClaimTypes::new([&leaf, &component]).unwrap();
    let claim = [Path::FixedIndex(7), Path::Case(active), Path::Field(member)];
    let prefix = &claim[..1];
    for region in [prefix, &claim[..]] {
        let reads = Cell::new(0);
        let validate = |stored| {
            validate_complete_component_claims(
                &types,
                component.id,
                prefix,
                region,
                &mut [&claim[..]],
                &|path| {
                    assert_eq!(path, prefix);
                    reads.set(reads.get() + 1);
                    stored
                },
            )
        };
        validate(Some(active)).unwrap();
        assert_eq!(reads.get(), 1);
        assert!(validate(None).is_err());
        assert!(validate(StructuralCaseId::new(2)).is_err());
    }
}
