// Unit tests for canonical borrowed-storage layout sealing, decoding, extent
// bounds, duplicate detection, and explicit discriminator widths.

use super::*;
use semantic_vocabulary::{
    IntegerSign, IntegerType, MachineId, StructuralFieldId, ValueId, WidthParameter,
};

fn layout() -> NativeBorrowedStorageLayout {
    NativeBorrowedStorageLayout::new(
        StructuralTypeId::new(1).unwrap(),
        8,
        4,
        [(
            Vec::new(),
            Vec::new(),
            4,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 13).unwrap()),
        )],
        [],
        [],
    )
}

fn full_layout() -> NativeBorrowedStorageLayout {
    let path = vec![
        CanonicalStructuralPathSegment::Field(StructuralFieldId::new(2).unwrap()),
        CanonicalStructuralPathSegment::FixedIndex(0),
        CanonicalStructuralPathSegment::Case(StructuralCaseId::new(3).unwrap()),
        CanonicalStructuralPathSegment::Referent,
    ];
    let repetitions = vec![NativeStorageRepetition {
        path_position: 1,
        length: 3,
        byte_stride: 8,
    }];
    NativeBorrowedStorageLayout::new(
        StructuralTypeId::new(1).unwrap(),
        32,
        8,
        [(
            path.clone(),
            repetitions.clone(),
            0,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        )],
        [(
            path.clone(),
            repetitions.clone(),
            StructuralTypeId::new(4).unwrap(),
            4,
            4,
            vec![NativeStorageCaseTag {
                case: StructuralCaseId::new(3).unwrap(),
                native_tag: u64::from(u32::MAX - 1),
            }],
        )],
        [(path, repetitions, 8, 8)],
    )
}

fn discriminator_mut(
    layout: &mut NativeBorrowedStorageLayout,
) -> &mut NativeBorrowedStorageDiscriminator {
    layout
        .discriminator_storage
        .span_mut(layout.discriminators)
        .unwrap()[0]
        .0
        .as_mut()
        .unwrap()
}

fn case_mut(layout: &mut NativeBorrowedStorageLayout) -> &mut NativeStorageCaseTagSlot {
    let span = discriminator_mut(layout).cases;
    &mut layout.cases.span_mut(span).unwrap()[0]
}

#[test]
fn canonical_bytes_pin_geometry_and_scalar_identity() {
    let roster = NativeBorrowedStorageLayouts::seal(vec![layout()]).unwrap();
    let mut expected = b"omega.native-borrowed-storage.v2\0".to_vec();
    expected.extend_from_slice(&[
        1, 0, 0, 0, 0, 0, 0, 0, // layouts
        1, 0, 0, 0, 0, 0, 0, 0, // structural type
        8, 0, 0, 0, 4, 0, // byte size, alignment
        1, 0, 0, 0, 0, 0, 0, 0, // fields
        0, 0, 0, 0, 0, 0, 0, 0, // path
        0, 0, 0, 0, 0, 0, 0, 0, // repetitions
        4, 0, 0, 0, 5, 8, 0, 2, 1, 2, 13, 0, // offset, bool8, fixed unsigned 13-bit scalar
        0, 0, 0, 0, 0, 0, 0, 0, // discriminators
        0, 0, 0, 0, 0, 0, 0, 0, // opaque regions
    ]);
    assert_eq!(roster.canonical_bytes(), expected);
    assert_eq!(
        roster.identity_bytes(),
        <[u8; 32]>::from(wire::crypto::blake3::hash(&expected))
    );
    assert_eq!(
        NativeBorrowedStorageLayouts::decode(&expected).unwrap(),
        roster
    );
    assert_eq!(
        NativeBorrowedStorageLayouts::seal(vec![layout()]).unwrap(),
        roster
    );
    assert!(Arc::ptr_eq(&roster.0, &roster.clone().0));
    expected[LAYOUT_DOMAIN.len() - 2] = b'1';
    assert!(NativeBorrowedStorageLayouts::decode(&expected).is_err());
    expected[LAYOUT_DOMAIN.len() - 2] = b'2';
    let logical_scalar = LAYOUT_DOMAIN.len() + 50;
    expected[logical_scalar] = 1;
    assert!(NativeBorrowedStorageLayouts::decode(&expected).is_err());
    expected[logical_scalar] = 5;
    expected[logical_scalar + 1] = 0;
    assert!(NativeBorrowedStorageLayouts::decode(&expected).is_err());
    expected[logical_scalar + 1] = 13;
    let wider = NativeBorrowedStorageLayouts::decode(&expected).unwrap();
    assert_eq!(
        wider.layouts()[0].fields()[0].logical_scalar,
        ScalarType::boolean_storage_type(13).unwrap()
    );
    assert_ne!(wider.identity_bytes(), roster.identity_bytes());
}

#[test]
fn borrowed_storage_rows_fit_the_root_and_each_repeated_element() {
    let mut scalar = layout();
    scalar.byte_size = 6; // The 13-bit stored field occupies bytes 4..6.
    let valid = NativeBorrowedStorageLayouts::seal(vec![scalar.clone()]).unwrap();
    assert_eq!(
        NativeBorrowedStorageLayouts::decode(valid.canonical_bytes()).unwrap(),
        valid
    );
    let mut short_wire = valid.canonical_bytes().to_vec();
    let size_offset = LAYOUT_DOMAIN.len() + 8 + 8;
    short_wire[size_offset..size_offset + 4].copy_from_slice(&5u32.to_le_bytes());
    assert!(NativeBorrowedStorageLayouts::decode(&short_wire).is_err());
    scalar.byte_size = 5;
    assert!(NativeBorrowedStorageLayouts::seal(vec![scalar]).is_err());

    let mut repeated = full_layout();
    repeated.byte_size = 31; // The last opaque region occupies bytes 24..32.
    assert!(NativeBorrowedStorageLayouts::seal(vec![repeated]).is_err());

    let mut tag = full_layout();
    discriminator_mut(&mut tag).byte_offset = 13; // Last tag would end at 33.
    assert!(NativeBorrowedStorageLayouts::seal(vec![tag]).is_err());

    let mut empty = full_layout();
    let region = empty.opaque_regions()[0].repetitions;
    empty.repetitions.span_mut(region).unwrap()[0].length = 0;
    empty.opaque_storage.span_mut(empty.opaque_regions).unwrap()[0].byte_size = u32::MAX;
    assert!(NativeBorrowedStorageLayouts::seal(vec![empty]).is_ok());

    let mut overflow = full_layout();
    let field = overflow.fields()[0].repetitions;
    overflow.repetitions.span_mut(field).unwrap()[0].length = u64::MAX;
    assert!(NativeBorrowedStorageLayouts::seal(vec![overflow]).is_err());

    for alignment in [0, 3] {
        let mut invalid = layout();
        invalid.alignment = alignment;
        assert!(NativeBorrowedStorageLayouts::seal(vec![invalid]).is_err());
    }
}

#[test]
fn complete_geometry_round_trips_and_binds_each_row() {
    let original = full_layout();
    let roster = NativeBorrowedStorageLayouts::seal(vec![original.clone()]).unwrap();
    let decoded = NativeBorrowedStorageLayouts::decode(roster.canonical_bytes()).unwrap();
    assert_eq!(decoded, roster);
    assert_eq!(
        decoded.layouts()[0]
            .field_path(&decoded.layouts()[0].fields()[0])
            .collect::<Vec<_>>(),
        original
            .field_path(&original.fields()[0])
            .collect::<Vec<_>>()
    );
    let mutations: [fn(&mut NativeBorrowedStorageLayout); 9] = [
        |layout| layout.byte_size += 1,
        |layout| layout.alignment *= 2,
        |layout| layout.storage.span_mut(layout.fields).unwrap()[0].byte_offset += 1,
        |layout| {
            let span = layout.fields()[0].repetitions;
            layout.repetitions.span_mut(span).unwrap()[0].byte_stride += 1;
        },
        |layout| {
            let span = layout.fields()[0].path;
            layout.paths.span_mut(span).unwrap()[0].0 =
                CanonicalStructuralPathSegment::FixedIndex(7)
        },
        |layout| discriminator_mut(layout).structural_type = StructuralTypeId::new(9).unwrap(),
        |layout| discriminator_mut(layout).byte_offset += 1,
        |layout| case_mut(layout).0.as_mut().unwrap().native_tag += 1,
        |layout| {
            layout
                .opaque_storage
                .span_mut(layout.opaque_regions)
                .unwrap()[0]
                .byte_size -= 1
        },
    ];
    for mutate in mutations {
        let mut changed = original.clone();
        mutate(&mut changed);
        assert_ne!(
            NativeBorrowedStorageLayouts::seal(vec![changed]).unwrap(),
            roster
        );
    }
}

#[test]
fn unreadable_missing_and_unclosed_rows_refuse_before_identity() {
    let mut unreadable = full_layout();
    assert!(unreadable.storage.free(unreadable.fields.start()));
    assert_eq!(
        NativeBorrowedStorageLayouts::seal(vec![unreadable])
            .unwrap_err()
            .reason,
        "unreadable arena span"
    );
    let mut missing = full_layout();
    case_mut(&mut missing).0 = None;
    assert_eq!(
        NativeBorrowedStorageLayouts::seal(vec![missing])
            .unwrap_err()
            .reason,
        "missing discriminator case row"
    );
    let mut missing = full_layout();
    missing
        .discriminator_storage
        .span_mut(missing.discriminators)
        .unwrap()[0]
        .0 = None;
    assert_eq!(
        NativeBorrowedStorageLayouts::seal(vec![missing])
            .unwrap_err()
            .reason,
        "missing discriminator row"
    );
    let mut unclosed = layout();
    unclosed.storage.span_mut(unclosed.fields).unwrap()[0].logical_scalar =
        ScalarType::Integer(IntegerType::parameterized(
            IntegerSign::Unsigned,
            WidthParameter {
                owner: MachineId::new(1).unwrap(),
                value: ValueId::new(2).unwrap(),
            },
        ));
    assert_eq!(
        NativeBorrowedStorageLayouts::seal(vec![unclosed])
            .unwrap_err()
            .reason,
        "unclosed scalar type"
    );
    assert!(NativeBorrowedStorageLayouts::seal(vec![layout(), layout()]).is_err());
}

#[test]
fn foreign_encoding_refuses_truncation_and_noncanonical_tails() {
    let roster = NativeBorrowedStorageLayouts::seal(vec![full_layout()]).unwrap();
    for end in 0..roster.canonical_bytes().len() {
        assert!(
            NativeBorrowedStorageLayouts::decode(&roster.canonical_bytes()[..end]).is_err(),
            "prefix {end}"
        );
    }
    let mut trailing = roster.canonical_bytes().to_vec();
    trailing.push(0);
    assert!(NativeBorrowedStorageLayouts::decode(&trailing).is_err());
    let mut hostile = roster.canonical_bytes()[..33].to_vec();
    hostile.extend_from_slice(&u64::MAX.to_le_bytes());
    assert!(NativeBorrowedStorageLayouts::decode(&hostile).is_err());
}

#[test]
fn incomplete_layout_reports_its_position_in_the_roster() {
    let mut second = layout();
    second.structural_type = StructuralTypeId::new(2).unwrap();
    let roster = NativeBorrowedStorageLayouts::seal(vec![layout(), second]).unwrap();
    let bytes = roster.canonical_bytes();
    assert!(NativeBorrowedStorageLayouts::decode(bytes).is_ok());
    let error = NativeBorrowedStorageLayouts::decode(&bytes[..bytes.len() - 1]).unwrap_err();
    assert_eq!(error.layout, 1);
    assert_eq!(error.reason, "truncated layout encoding");
}

#[test]
fn ambiguous_geometry_rosters_refuse_without_reordering_rows() {
    let mut duplicate_discriminator = full_layout();
    let row = duplicate_discriminator
        .discriminator_storage
        .span(duplicate_discriminator.discriminators)
        .unwrap()[0]
        .clone();
    duplicate_discriminator.discriminators = duplicate_discriminator
        .discriminator_storage
        .insert_many([row.clone(), row]);
    assert_eq!(
        NativeBorrowedStorageLayouts::seal(vec![duplicate_discriminator])
            .unwrap_err()
            .reason,
        "duplicate storage path"
    );
    let mut duplicate_tag = full_layout();
    let first = case_mut(&mut duplicate_tag).clone();
    let mut second = first.clone();
    second.0.as_mut().unwrap().case = StructuralCaseId::new(5).unwrap();
    let span = duplicate_tag.cases.insert_many([first, second]);
    discriminator_mut(&mut duplicate_tag).cases = span;
    assert_eq!(
        NativeBorrowedStorageLayouts::seal(vec![duplicate_tag])
            .unwrap_err()
            .reason,
        "duplicate native discriminator tag"
    );
    let mut duplicate_case = full_layout();
    let case = case_mut(&mut duplicate_case).clone();
    let span = duplicate_case.cases.insert_many([case.clone(), case]);
    discriminator_mut(&mut duplicate_case).cases = span;
    assert_eq!(
        NativeBorrowedStorageLayouts::seal(vec![duplicate_case])
            .unwrap_err()
            .reason,
        "duplicate discriminator case"
    );
    let mut duplicate_path = layout();
    let field = duplicate_path.fields()[0].clone();
    duplicate_path.fields = duplicate_path.storage.insert_many([field.clone(), field]);
    assert_eq!(
        NativeBorrowedStorageLayouts::seal(vec![duplicate_path])
            .unwrap_err()
            .reason,
        "duplicate storage path"
    );
    let mut repeated_dimension = full_layout();
    let repetition = repeated_dimension.field_repetitions(&repeated_dimension.fields()[0])[0];
    let span = repeated_dimension
        .repetitions
        .insert_many([repetition, repetition]);
    repeated_dimension
        .storage
        .span_mut(repeated_dimension.fields)
        .unwrap()[0]
        .repetitions = span;
    assert_eq!(
        NativeBorrowedStorageLayouts::seal(vec![repeated_dimension])
            .unwrap_err()
            .reason,
        "repeated or unordered array dimensions"
    );
    let mut other = layout();
    other.structural_type = StructuralTypeId::new(2).unwrap();
    let forward = NativeBorrowedStorageLayouts::seal(vec![layout(), other.clone()]).unwrap();
    let reverse = NativeBorrowedStorageLayouts::seal(vec![other, layout()]).unwrap();
    assert_ne!(forward, reverse);
    assert_eq!(
        NativeBorrowedStorageLayouts::decode(reverse.canonical_bytes()).unwrap(),
        reverse
    );
}

#[test]
fn explicit_discriminator_width_bounds_and_preserves_the_physical_tag() {
    let mut narrow = full_layout();
    discriminator_mut(&mut narrow).tag_byte_size = 1;
    let tag = &mut case_mut(&mut narrow).0.as_mut().unwrap().native_tag;
    *tag = 256;
    assert!(NativeBorrowedStorageLayouts::seal(vec![narrow.clone()]).is_err());
    case_mut(&mut narrow).0.as_mut().unwrap().native_tag = 42;
    let sealed = NativeBorrowedStorageLayouts::seal(vec![narrow]).unwrap();
    assert!(sealed.canonical_bytes().starts_with(LAYOUT_DOMAIN));
    assert_eq!(
        NativeBorrowedStorageLayouts::decode(sealed.canonical_bytes()).unwrap(),
        sealed
    );
    let mut wide = full_layout();
    discriminator_mut(&mut wide).tag_byte_size = 8;
    case_mut(&mut wide).0.as_mut().unwrap().native_tag = 0x8000_0000_0000_0007;
    let sealed = NativeBorrowedStorageLayouts::seal(vec![wide]).unwrap();
    assert_eq!(
        NativeBorrowedStorageLayouts::decode(sealed.canonical_bytes()).unwrap(),
        sealed
    );
}

#[test]
fn sorted_fast_paths_and_unsorted_non_adjacent_duplicates_agree() {
    let path_a = vec![CanonicalStructuralPathSegment::Field(
        StructuralFieldId::new(1).unwrap(),
    )];
    let path_b = vec![CanonicalStructuralPathSegment::Field(
        StructuralFieldId::new(2).unwrap(),
    )];
    let path_c = vec![CanonicalStructuralPathSegment::Field(
        StructuralFieldId::new(3).unwrap(),
    )];
    let sorted_layout = NativeBorrowedStorageLayout::new(
        StructuralTypeId::new(10).unwrap(),
        32,
        8,
        [
            (
                path_a.clone(),
                Vec::new(),
                0,
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            ),
            (
                path_b.clone(),
                Vec::new(),
                1,
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            ),
            (
                path_c.clone(),
                Vec::new(),
                2,
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            ),
        ],
        [(
            path_a.clone(),
            Vec::new(),
            StructuralTypeId::new(20).unwrap(),
            4,
            4,
            vec![
                NativeStorageCaseTag {
                    case: StructuralCaseId::new(1).unwrap(),
                    native_tag: 0,
                },
                NativeStorageCaseTag {
                    case: StructuralCaseId::new(2).unwrap(),
                    native_tag: 1,
                },
                NativeStorageCaseTag {
                    case: StructuralCaseId::new(3).unwrap(),
                    native_tag: 2,
                },
            ],
        )],
        [],
    );
    assert!(NativeBorrowedStorageLayouts::seal(vec![sorted_layout]).is_ok());

    let non_adjacent_dup_path = NativeBorrowedStorageLayout::new(
        StructuralTypeId::new(11).unwrap(),
        32,
        8,
        [
            (
                path_c.clone(),
                Vec::new(),
                0,
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            ),
            (
                path_a.clone(),
                Vec::new(),
                1,
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            ),
            (
                path_c,
                Vec::new(),
                2,
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            ),
        ],
        [],
        [],
    );
    assert_eq!(
        NativeBorrowedStorageLayouts::seal(vec![non_adjacent_dup_path])
            .unwrap_err()
            .reason,
        "duplicate storage path"
    );

    let non_adjacent_dup_case = NativeBorrowedStorageLayout::new(
        StructuralTypeId::new(12).unwrap(),
        32,
        8,
        [],
        [(
            path_a.clone(),
            Vec::new(),
            StructuralTypeId::new(20).unwrap(),
            4,
            4,
            vec![
                NativeStorageCaseTag {
                    case: StructuralCaseId::new(3).unwrap(),
                    native_tag: 0,
                },
                NativeStorageCaseTag {
                    case: StructuralCaseId::new(1).unwrap(),
                    native_tag: 1,
                },
                NativeStorageCaseTag {
                    case: StructuralCaseId::new(3).unwrap(),
                    native_tag: 2,
                },
            ],
        )],
        [],
    );
    assert_eq!(
        NativeBorrowedStorageLayouts::seal(vec![non_adjacent_dup_case])
            .unwrap_err()
            .reason,
        "duplicate discriminator case"
    );

    let non_adjacent_dup_tag = NativeBorrowedStorageLayout::new(
        StructuralTypeId::new(13).unwrap(),
        32,
        8,
        [],
        [(
            path_a,
            Vec::new(),
            StructuralTypeId::new(20).unwrap(),
            4,
            4,
            vec![
                NativeStorageCaseTag {
                    case: StructuralCaseId::new(1).unwrap(),
                    native_tag: 9,
                },
                NativeStorageCaseTag {
                    case: StructuralCaseId::new(2).unwrap(),
                    native_tag: 2,
                },
                NativeStorageCaseTag {
                    case: StructuralCaseId::new(3).unwrap(),
                    native_tag: 9,
                },
            ],
        )],
        [],
    );
    assert_eq!(
        NativeBorrowedStorageLayouts::seal(vec![non_adjacent_dup_tag])
            .unwrap_err()
            .reason,
        "duplicate native discriminator tag"
    );
}
