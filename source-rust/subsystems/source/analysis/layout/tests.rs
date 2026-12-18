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
