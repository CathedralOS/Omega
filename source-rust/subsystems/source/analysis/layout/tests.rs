// Unit tests for field-ordering optimality, `u24` gap packing, and standalone-Psi padding findings.
use super::*;
use semantic_vocabulary::{AuthoredRecordStorage, IntegerSign, IntegerType, ScalarType};
use terminal_psi::{BindingRelevance, StructuralFieldDeclaration, StructuralMultiplicity};

fn shapes(choices: &[(u32, u32)]) -> Vec<Placement> {
    choices
        .iter()
        .enumerate()
        .map(|(ordinal, &(size, alignment))| Placement {
            id: StructuralFieldId::new(ordinal as u64 + 1).unwrap(),
            ordinal,
            size,
            alignment,
            offset: 0,
        })
        .collect()
}

fn pack(fields: &[Placement], order: &[u32], alignment: u32) -> u32 {
    let mut end = 0u32;
    for &index in order {
        let field = &fields[index as usize];
        end = end.next_multiple_of(field.alignment) + field.size;
    }
    end.next_multiple_of(alignment)
}

fn enumerate(fields: &[Placement], order: &mut [u32], next: usize, alignment: u32) -> u32 {
    if next == order.len() {
        return pack(fields, order, alignment);
    }
    let mut minimum = u32::MAX;
    for index in next..order.len() {
        order.swap(next, index);
        minimum = minimum.min(enumerate(fields, order, next + 1, alignment));
        order.swap(next, index);
    }
    minimum
}

#[test]
fn all_five_field_inputs_agree_with_independent_permutation_search() {
    let choices = [(1, 1), (2, 2), (3, 4), (4, 4), (8, 8)];
    for mut code in 0..choices.len().pow(5) {
        let input: [_; 5] = std::array::from_fn(|_| {
            let choice = choices[code % choices.len()];
            code /= choices.len();
            choice
        });
        let fields = shapes(&input);
        let alignment = fields.iter().map(|field| field.alignment).max().unwrap();
        let storage = fields.iter().map(|field| field.size).sum::<u32>();
        let bound = storage.next_multiple_of(alignment);
        let (candidate, mut order) =
            ordering::candidate(&fields, alignment, bound, &mut 0).unwrap();
        assert_eq!(
            candidate,
            enumerate(&fields, &mut [0, 1, 2, 3, 4], 0, alignment),
            "{input:?}"
        );
        assert_eq!(candidate, pack(&fields, &order, alignment));
        order.sort_unstable();
        assert_eq!(order, [0, 1, 2, 3, 4]);
    }
}

#[test]
fn alignment_sort_alone_misses_gaps_after_two_u24_fields() {
    let fields = shapes(&[(3, 4), (3, 4), (1, 1), (1, 1)]);
    assert_eq!(pack(&fields, &[0, 1, 2, 3], 4), 12);
    let mut peak = 0;
    assert_eq!(ordering::candidate(&fields, 4, 8, &mut peak).unwrap().0, 8);
    assert!(peak >= 16 * size_of::<Option<(u32, usize)>>() + 4 * size_of::<u32>());
}

#[test]
fn standalone_psi_preserves_the_field_identity_and_respects_fixed_storage() {
    let mut module = Psi::declarations();
    let mut identities = module.identities.into_builder();
    let identity = identities.intern("Frame");
    let owner = StructuralTypeId::new(41).unwrap();
    let fields = [64, 8, 64, 8, 64, 8]
        .into_iter()
        .enumerate()
        .map(|(index, bits)| {
            let identity = identities.intern(&format!("member{index}"));
            StructuralFieldDeclaration {
                id: StructuralFieldId::new(index as u64 + 1).unwrap(),
                identity,
                declaration_identity: identity,
                relevance: BindingRelevance::Relevant,
                field_type: StructuralFieldType::Scalar(ScalarType::Integer(
                    IntegerType::new(IntegerSign::Unsigned, bits).unwrap(),
                )),
                inline_carrier: None,
                storage: None,
            }
        })
        .collect();
    module.identities = identities.build();
    module
        .types
        .structural_types
        .push(StructuralTypeDeclaration {
            id: owner,
            identity,
            declaration_identity: identity,
            shape: StructuralTypeShape::Record {
                fields,
                storage: StructuralRecordStorage::Packed,
            },
            multiplicity: StructuralMultiplicity::Unrestricted,
            owns_linear_claim: false,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            quotient_carrier: None,
            scalar_restriction: None,
            requires: Vec::new(),
        });
    let analyze = |module: &Psi| {
        super::super::analyze(module, TargetProfile::LinuxX64, &(), Config::default()).unwrap()
    };
    let report = analyze(&module);
    let [finding] = report.findings.as_slice() else {
        panic!("{report:?}");
    };
    assert_eq!(finding.subject, "Frame");
    assert!(finding.location.is_none());
    let Evidence::Padding(padding) = &finding.evidence else {
        panic!("{finding:?}");
    };
    assert_eq!(
        (padding.size, padding.alternative, padding.storage),
        (48, 32, 27)
    );
    assert_eq!((padding.interior, padding.trailing), (14, 7));
    assert_eq!(padding.order, [0, 2, 4, 1, 3, 5]);
    assert_eq!(padding.fields[2].name, "member2");
    assert_eq!(padding.fields[2].offset, 16);
    let StructuralTypeShape::Record { storage, .. } = &mut module.types.structural_types[0].shape
    else {
        unreachable!()
    };
    *storage = StructuralRecordStorage::Authored(AuthoredRecordStorage {
        byte_size: 48,
        byte_alignment: 8,
    });
    assert!(analyze(&module).findings.is_empty());
    assert!(Layouts::new(&module, TargetProfile::Wasm32Wasi).is_err());
}

#[test]
fn constraints_handle_sparse_unsorted_ids_and_out_of_range_identities_without_panicking() {
    use terminal_psi::TerminalIdentityIndex;

    let mut module = Psi::declarations();
    let mut identities = module.identities.into_builder();
    let outer_id_text = identities.intern("Outer");
    let inner_id_text = identities.intern("Inner");
    let unconstrained_text = identities.intern("Free");
    module.identities = identities.build();

    let outer_type = StructuralTypeId::new(100).unwrap();
    let inner_type = StructuralTypeId::new(5).unwrap();
    let free_type = StructuralTypeId::new(50).unwrap();
    let bad_identity = TerminalIdentityIndex(9999);

    let make_record = |id, decl_id, fields, storage| StructuralTypeDeclaration {
        id,
        identity: decl_id,
        declaration_identity: decl_id,
        shape: StructuralTypeShape::Record { fields, storage },
        multiplicity: StructuralMultiplicity::Unrestricted,
        owns_linear_claim: false,
        no_code_affine_cleanup: false,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        quotient_carrier: None,
        scalar_restriction: None,
        requires: Vec::new(),
    };

    // Unsorted and sparse structural type IDs: 100 (Authored) -> 5 (Packed), plus 50 (Packed)
    // and 200 (Authored with an out-of-range declaration_identity).
    let outer_field = StructuralFieldDeclaration {
        id: StructuralFieldId::new(1).unwrap(),
        identity: inner_id_text,
        declaration_identity: inner_id_text,
        relevance: BindingRelevance::Relevant,
        field_type: StructuralFieldType::Structural(inner_type),
        inline_carrier: None,
        storage: None,
    };
    module.types.structural_types.push(make_record(
        outer_type,
        outer_id_text,
        vec![outer_field],
        StructuralRecordStorage::Authored(AuthoredRecordStorage {
            byte_size: 8,
            byte_alignment: 8,
        }),
    ));
    module.types.structural_types.push(make_record(
        inner_type,
        inner_id_text,
        Vec::new(),
        StructuralRecordStorage::Packed,
    ));
    module.types.structural_types.push(make_record(
        free_type,
        unconstrained_text,
        Vec::new(),
        StructuralRecordStorage::Packed,
    ));
    module.types.structural_types.push(make_record(
        StructuralTypeId::new(200).unwrap(),
        bad_identity,
        Vec::new(),
        StructuralRecordStorage::Authored(AuthoredRecordStorage {
            byte_size: 4,
            byte_alignment: 4,
        }),
    ));

    let mut peak = 0;
    let constrained = constraints::declarations(&module, &mut peak);
    assert!(constrained[outer_id_text.0 as usize]);
    assert!(constrained[inner_id_text.0 as usize]);
    assert!(!constrained[unconstrained_text.0 as usize]);

    // Constraint propagation tolerates these IDs. Record and field sizes
    // share a dense table, so layout analysis must reject the same input.
    let result = super::super::analyze(&module, TargetProfile::LinuxX64, &(), Config::default());
    assert_eq!(
        result.err().as_deref(),
        Some("native geometry requires dense structural type identities")
    );
}

#[test]
fn findings_fail_closed_on_out_of_range_declaration_identity_and_padding_checks_arithmetic() {
    use terminal_psi::TerminalIdentityIndex;

    let mut module = Psi::declarations();
    let mut identities = module.identities.into_builder();
    let field_name_id = identities.intern("field");
    module.identities = identities.build();

    let fields = [64, 8, 64, 8, 64, 8]
        .into_iter()
        .enumerate()
        .map(|(index, bits)| StructuralFieldDeclaration {
            id: StructuralFieldId::new(index as u64 + 1).unwrap(),
            identity: field_name_id,
            declaration_identity: field_name_id,
            relevance: BindingRelevance::Relevant,
            field_type: StructuralFieldType::Scalar(ScalarType::Integer(
                IntegerType::new(IntegerSign::Unsigned, bits).unwrap(),
            )),
            inline_carrier: None,
            storage: None,
        })
        .collect();
    module
        .types
        .structural_types
        .push(StructuralTypeDeclaration {
            id: StructuralTypeId::new(1).unwrap(),
            identity: TerminalIdentityIndex(9999),
            declaration_identity: TerminalIdentityIndex(9999),
            shape: StructuralTypeShape::Record {
                fields,
                storage: StructuralRecordStorage::Packed,
            },
            multiplicity: StructuralMultiplicity::Unrestricted,
            owns_linear_claim: false,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            quotient_carrier: None,
            scalar_restriction: None,
            requires: Vec::new(),
        });

    // Out-of-range declaration_identity must fail closed (no finding, no panic).
    let report =
        super::super::analyze(&module, TargetProfile::LinuxX64, &(), Config::default()).unwrap();
    assert!(report.findings.is_empty());

    // Overflowing storage sum in `padding` must return None without panicking.
    let overflow_fields = [
        Placement {
            id: StructuralFieldId::new(1).unwrap(),
            ordinal: 0,
            offset: 0,
            size: u32::MAX,
            alignment: 1,
        },
        Placement {
            id: StructuralFieldId::new(2).unwrap(),
            ordinal: 1,
            offset: 0,
            size: 1,
            alignment: 1,
        },
    ];
    let dummy_record = Record {
        declaration: &module.types.structural_types[0],
        size: u32::MAX,
        alignment: 1,
        fields: 0..2,
    };
    assert!(
        padding(
            &dummy_record,
            &overflow_fields,
            &Config::default(),
            &mut 0,
            |_| "f".into(),
        )
        .is_none()
    );

    // Inconsistent record size smaller than last.offset + last.size must return None without panicking.
    let inconsistent_fields = [
        Placement {
            id: StructuralFieldId::new(1).unwrap(),
            ordinal: 0,
            offset: 0,
            size: 1,
            alignment: 1,
        },
        Placement {
            id: StructuralFieldId::new(2).unwrap(),
            ordinal: 1,
            offset: 24,
            size: 8,
            alignment: 8,
        },
    ];
    let undersized_record = Record {
        declaration: &module.types.structural_types[0],
        size: 24,
        alignment: 8,
        fields: 0..2,
    };
    assert!(
        padding(
            &undersized_record,
            &inconsistent_fields,
            &Config::default(),
            &mut 0,
            |_| "f".into(),
        )
        .is_none()
    );
}
