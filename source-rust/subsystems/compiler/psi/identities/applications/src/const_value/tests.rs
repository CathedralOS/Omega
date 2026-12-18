// Unit tests for canonical constant encoding, decoding, application/index key
// projection, float declaration-only rules, and depth/node/byte bounds.
use super::{
    CanonicalConstIdentity, CanonicalConstValue, DecodedCanonicalConstValue, MAX_DECODE_DEPTH,
    MAX_DECODED_NODES, MAX_ENCODING_BYTES, boolean_literal_spelling, framed,
};

fn decode(encoding: impl Into<String>) -> Option<DecodedCanonicalConstValue> {
    CanonicalConstValue::new("ignored outer carrier", encoding, "ignored display").decode_encoding()
}

#[test]
fn finite_scalar_application_keys_preserve_values_not_display_text() {
    use super::FiniteScalarValue;
    for value in [i128::MIN, -42, 0, 16, i128::MAX] {
        let constant = CanonicalConstValue::new(
            "i128",
            framed("integer", ["i128", &value.to_string()]),
            "not an integer spelling",
        );
        let expected = format!("named(integer-const({value}))");
        assert_eq!(constant.application_identity(), Some(expected.clone()));
        assert_eq!(
            FiniteScalarValue::Integer(value).canonical_identity(),
            expected
        );
    }
    assert_eq!(
        FiniteScalarValue::Boolean(false).canonical_identity(),
        "named(canonical-const(type(bool),encoding(boolean5:false)))"
    );
    assert_eq!(
        FiniteScalarValue::Boolean(true).canonical_identity(),
        "named(canonical-const(type(bool),encoding(boolean4:true)))"
    );
    assert!(
        CanonicalConstValue::new("u32", "broken", "16")
            .application_identity()
            .is_none()
    );
}

#[test]
fn static_callable_records_round_trip_exact_selections_and_field_order() {
    let selected = DecodedCanonicalConstValue::StaticCallable {
        declaration: "named-callable(path(pkg::write),parameters(),result-dispatch())".into(),
        application: Some("application(type(u8),value(7))".into()),
        requirement: Some("closed-requirement(pkg::Writer::write)".into()),
    };
    assert!(CanonicalConstValue::from_decoded(&selected, "no inferred carrier").is_none());
    let atom =
        CanonicalConstValue::from_decoded_in_type("callable-contract", &selected, "write").unwrap();
    assert_eq!(atom.decode_encoding(), Some(selected.clone()));
    assert!(atom.is_canonical_static_value());
    assert!(!atom.is_scalar());
    let record = DecodedCanonicalConstValue::Record {
        type_name: "Operations".into(),
        fields: vec![
            ("write".into(), selected.clone()),
            ("enabled".into(), DecodedCanonicalConstValue::Boolean(true)),
        ],
    };
    let canonical = CanonicalConstValue::from_decoded(&record, "source spelling").unwrap();
    assert_eq!(canonical.decode_encoding(), Some(record.clone()));
    assert_eq!(
        canonical.index_identity(),
        CanonicalConstValue::from_decoded(&record, "different display")
            .unwrap()
            .index_identity()
    );
    let mut reordered = record.clone();
    let DecodedCanonicalConstValue::Record { fields, .. } = &mut reordered else {
        unreachable!()
    };
    fields.swap(0, 1);
    assert_ne!(
        canonical.index_identity(),
        CanonicalConstValue::from_decoded(&reordered, "same value fields")
            .unwrap()
            .index_identity()
    );
    for ordinal in 0..3 {
        let mut changed = selected.clone();
        let DecodedCanonicalConstValue::StaticCallable {
            declaration,
            application,
            requirement,
        } = &mut changed
        else {
            unreachable!()
        };
        match ordinal {
            0 => declaration.push_str("::other-overload"),
            1 => *application = Some("application(type(u16),value(7))".into()),
            _ => *requirement = Some("closed-requirement(pkg::Other::write)".into()),
        }
        assert_ne!(
            atom.identity(),
            CanonicalConstValue::from_decoded_in_type("callable-contract", &changed, "write")
                .unwrap()
                .identity()
        );
    }
    for invalid in [
        DecodedCanonicalConstValue::StaticCallable {
            declaration: "".into(),
            application: None,
            requirement: None,
        },
        DecodedCanonicalConstValue::StaticCallable {
            declaration: "selected".into(),
            application: Some("".into()),
            requirement: None,
        },
        DecodedCanonicalConstValue::StaticCallable {
            declaration: "selected".into(),
            application: None,
            requirement: Some("".into()),
        },
    ] {
        assert!(
            CanonicalConstValue::from_decoded_in_type("callable-contract", &invalid, "").is_none()
        );
    }
    let absent = DecodedCanonicalConstValue::StaticCallable {
        declaration: "selected".into(),
        application: None,
        requirement: None,
    };
    let absent =
        CanonicalConstValue::from_decoded_in_type("callable-contract", &absent, "").unwrap();
    assert_eq!(
        absent.decode_encoding(),
        Some(DecodedCanonicalConstValue::StaticCallable {
            declaration: "selected".into(),
            application: None,
            requirement: None,
        })
    );
    for invalid in [
        CanonicalConstValue::new("", "boolean4:true", ""),
        CanonicalConstValue::new("u8", framed("integer", ["u8", "256"]), ""),
        CanonicalConstValue::new("u8", framed("integer", ["u8", "01"]), ""),
        CanonicalConstValue::new(
            "callable-contract",
            framed("static-callable", ["", "", ""]),
            "",
        ),
        CanonicalConstValue::new("callable-contract", format!("{}junk", atom.encoding), ""),
    ] {
        assert!(!invalid.is_canonical_static_value());
        assert!(invalid.index_identity().is_none());
    }
    for scalar in [
        CanonicalConstValue::boolean(true),
        CanonicalConstValue::new("u8", framed("integer", ["u8", "7"]), "7"),
    ] {
        assert_eq!(scalar.index_identity(), scalar.scalar_index_identity());
    }
}

#[test]
fn structural_writer_preserves_existing_canonical_encoding() {
    let integer = framed("integer", ["u64", "7"]);
    let record = framed("record", ["Configuration", "minimum", integer.as_str()]);
    let value = CanonicalConstValue::new("Configuration", record.clone(), "source")
        .decode_encoding()
        .expect("existing record encoding");
    let written = CanonicalConstValue::from_decoded(&value, "different diagnostic display")
        .expect("bounded structural writer");
    assert_eq!(written.encoding.as_str(), record);
    assert_eq!(written.decode_encoding(), Some(value));
}

#[test]
fn canonical_const_atom_round_trips_delimiters_and_unicode() {
    let value =
        CanonicalConstValue::new("pkg::Unit", "record(2:a=1:b)", "Unit { symbol: \"μ:m\" }");
    assert_eq!(CanonicalConstValue::from_atom(&value.atom()), Some(value));
}

#[test]
fn boolean_literal_spellings_round_trip_through_the_canonical_atom() {
    for value in [true, false] {
        let spelling = value.to_string();
        assert_eq!(boolean_literal_spelling(&spelling), Some(value));
        let atom = CanonicalConstValue::boolean(value);
        assert_eq!(atom.display, spelling);
        assert_eq!(
            atom.decode_encoding(),
            Some(DecodedCanonicalConstValue::Boolean(value))
        );
    }
}

#[test]
fn semantic_identity_omits_display_and_integer_builder_is_canonical() {
    let first = CanonicalConstValue::new("u64", framed("integer", ["u64", "4"]), "2 + 2");
    let second = CanonicalConstValue::new("u64", framed("integer", ["u64", "4"]), "4");
    assert_eq!(first.identity(), second.identity());
    assert_eq!(
        first.identity(),
        CanonicalConstIdentity::integer(super::LandedIntegerType::U64, 4)
    );
    assert_eq!(
        first.identity().decode_encoding(),
        Some(DecodedCanonicalConstValue::Integer {
            integer_type: super::LandedIntegerType::U64,
            value: 4.into(),
        })
    );
}

#[test]
fn canonical_inner_scalars_decode() {
    let canonical_true = CanonicalConstValue::boolean(true);
    assert_eq!(
        CanonicalConstValue::from_atom(&canonical_true.atom()),
        Some(canonical_true.clone())
    );
    assert_eq!(
        canonical_true.decode_encoding(),
        Some(DecodedCanonicalConstValue::Boolean(true))
    );
    assert_eq!(
        decode(framed("integer", ["i64", "-42"])),
        Some(DecodedCanonicalConstValue::Integer {
            integer_type: super::LandedIntegerType::Fixed(
                numerics::integer_carrier::FixedInteger::signed(64)
            ),
            value: (-42).into(),
        })
    );
    assert_eq!(
        decode(framed("boolean", ["true"])),
        Some(DecodedCanonicalConstValue::Boolean(true))
    );
}

#[test]
fn canonical_inner_compounds_preserve_order_and_decode_variants() {
    let one = framed("integer", ["u8", "1"]);
    let yes = framed("boolean", ["false"]);
    let record = framed(
        "record",
        ["pkg::Pair", "left", one.as_str(), "right", yes.as_str()],
    );
    let array = framed("array", ["[pkg::Pair; 1]", record.as_str()]);
    let variant = framed("variant", ["pkg::Maybe", "Some", "items", array.as_str()]);

    assert_eq!(
        decode(variant),
        Some(DecodedCanonicalConstValue::Variant {
            type_name: "pkg::Maybe".to_owned(),
            case_name: "Some".to_owned(),
            fields: vec![(
                "items".to_owned(),
                DecodedCanonicalConstValue::Array {
                    type_name: "[pkg::Pair; 1]".to_owned(),
                    values: vec![DecodedCanonicalConstValue::Record {
                        type_name: "pkg::Pair".to_owned(),
                        fields: vec![
                            (
                                "left".to_owned(),
                                DecodedCanonicalConstValue::Integer {
                                    integer_type: super::LandedIntegerType::U8,
                                    value: 1.into(),
                                },
                            ),
                            (
                                "right".to_owned(),
                                DecodedCanonicalConstValue::Boolean(false),
                            ),
                        ],
                    }],
                },
            )],
        })
    );
}

#[test]
fn malformed_tags_arities_and_scalar_spellings_are_rejected() {
    for encoding in [
        framed("mystery", ["true"]),
        framed("integer", ["i64"]),
        framed("integer", ["i64", "1", "extra"]),
        framed("integer", ["i64", "+1"]),
        framed("integer", ["i64", "01"]),
        framed("integer", ["i64", "-0"]),
        framed(
            "integer",
            ["i64", "170141183460469231731687303715884105728"],
        ),
        framed("boolean", [] as [&str; 0]),
        framed("boolean", ["TRUE"]),
        framed("boolean", ["false", "extra"]),
        framed("array", [] as [&str; 0]),
        framed("record", ["pkg::R", "field"]),
        framed("variant", ["pkg::V"]),
        framed("variant", ["pkg::V", "Case", "field"]),
    ] {
        assert!(decode(encoding).is_none());
    }
}

#[test]
fn malformed_framing_and_nested_trailing_bytes_are_rejected() {
    let malformed_child = format!("{}junk", framed("boolean", ["true"]));
    for encoding in [
        "integer03:i641:1".to_owned(),
        "integerx:i641:1".to_owned(),
        "integer3:i641".to_owned(),
        "integer1:\u{00b5}1:1".to_owned(),
        "integer3:i641:1junk".to_string(),
        framed("array", ["[bool; 1]", malformed_child.as_str()]),
    ] {
        assert!(decode(encoding).is_none());
    }
}

#[test]
fn empty_names_and_duplicate_fields_are_rejected() {
    let value = framed("boolean", ["true"]);
    for encoding in [
        framed("integer", ["", "1"]),
        framed("array", [""]),
        framed("record", [""]),
        framed("record", ["R", "", value.as_str()]),
        framed("record", ["R", "x", value.as_str(), "x", value.as_str()]),
        framed("variant", ["", "Case"]),
        framed("variant", ["V", ""]),
    ] {
        assert!(decode(encoding).is_none());
    }
}

#[test]
fn declaration_floats_do_not_become_structural_indices() {
    for (scalar, format, bits) in [
        (
            "float:f32:80000000",
            numeric_literals::FloatFormat::F32,
            0x80000000,
        ),
        (
            "float:f64:8000000000000000",
            numeric_literals::FloatFormat::F64,
            0x8000000000000000,
        ),
    ] {
        let record = framed("record", ["Cell", "value", scalar]);
        let array = framed("array", ["[Cell; 1]", record.as_str()]);
        for encoding in [scalar.to_owned(), record, array] {
            let value = CanonicalConstValue::new("encoded claim", &encoding, "display");
            assert!(value.decode_encoding().is_none());
            assert!(value.identity().decode_encoding().is_none());
            let forged = CanonicalConstValue::from_atom(&value.atom()).unwrap();
            assert!(forged.decode_encoding().is_none());
            assert!(value.identity().decode_declaration_encoding().is_some());
        }
        assert_eq!(
            CanonicalConstValue::new("", scalar, "")
                .identity()
                .decode_declaration_encoding(),
            Some(DecodedCanonicalConstValue::Float { format, bits }),
        );
    }
    // A NaN written with explicit bits keeps its sign, kind and payload.
    for (encoding, format, bits) in [
        (
            "float:f32:ff800123",
            numeric_literals::FloatFormat::F32,
            0xff80_0123,
        ),
        (
            "float:f64:7ff8000000000001",
            numeric_literals::FloatFormat::F64,
            0x7ff8_0000_0000_0001,
        ),
    ] {
        let value = DecodedCanonicalConstValue::Float { format, bits };
        assert_eq!(
            CanonicalConstValue::new("", encoding, "")
                .identity()
                .decode_declaration_encoding(),
            Some(value.clone()),
        );
        assert_eq!(
            CanonicalConstIdentity::from_declaration_value(&value)
                .map(|identity| identity.encoding),
            Some(encoding.to_owned()),
        );
    }
    for encoding in [
        "float:f32:0",
        "float:f32:000000000",
        "float:f32:0000000A",
        "float:f32:100000000",
        "float:f64:0000000000000000x",
        "float:f16:0000",
    ] {
        let nested = framed("array", ["[f32; 1]", encoding]);
        assert!(
            CanonicalConstValue::new("", nested, "")
                .identity()
                .decode_declaration_encoding()
                .is_none(),
            "{encoding}"
        );
    }
}

#[test]
fn decoder_enforces_depth_node_and_byte_bounds() {
    let mut too_deep = framed("boolean", ["true"]);
    for _ in 0..MAX_DECODE_DEPTH {
        too_deep = framed("array", ["Nested", too_deep.as_str()]);
    }
    assert!(decode(too_deep).is_none());

    let child = framed("array", ["A"]);
    let too_many_nodes = framed(
        "array",
        std::iter::once("Many").chain(std::iter::repeat_n(child.as_str(), MAX_DECODED_NODES)),
    );
    assert!(too_many_nodes.len() <= MAX_ENCODING_BYTES);
    assert!(decode(too_many_nodes).is_none());

    assert!(decode("x".repeat(MAX_ENCODING_BYTES + 1)).is_none());
}

fn table(length: usize) -> DecodedCanonicalConstValue {
    DecodedCanonicalConstValue::Array {
        type_name: format!("[u32; {length}]"),
        values: (0..length)
            .map(|index| DecodedCanonicalConstValue::Integer {
                integer_type: super::LandedIntegerType::from_name("u32")
                    .expect("u32 is a fixed integer"),
                value: (4_000_000_000u64 - index as u64).into(),
            })
            .collect(),
    }
}

#[test]
fn a_declaration_value_may_be_larger_than_an_application_key() {
    // 3,072 wide integers encode past both bounds on a key, as an
    // authored lookup table does.
    let value = table(3_072);
    assert!(super::encoding::encode(&value).is_none());
    let identity = CanonicalConstIdentity::from_declaration_value(&value)
        .expect("a declaration value past the key bounds still encodes");
    assert!(identity.encoding.len() > MAX_ENCODING_BYTES);
    assert_eq!(identity.decode_declaration_encoding(), Some(value));
    assert!(identity.decode_encoding().is_none());
}

#[test]
fn a_declaration_value_past_its_own_node_bound_is_refused() {
    // The array is one node and each element another.
    let flags = |length| DecodedCanonicalConstValue::Array {
        type_name: format!("[bool; {length}]"),
        values: vec![DecodedCanonicalConstValue::Boolean(true); length],
    };
    let limit = CanonicalConstValue::MAXIMUM_DECLARATION_NODES;
    assert!(CanonicalConstIdentity::from_declaration_value(&flags(limit - 1)).is_some());
    assert!(CanonicalConstIdentity::from_declaration_value(&flags(limit)).is_none());
}

#[test]
fn canonical_const_identities_escape_delimiters_and_reject_malformed_values() {
    let int_val = CanonicalConstValue::from_decoded(
        &DecodedCanonicalConstValue::Integer {
            integer_type: super::LandedIntegerType::from_name("u32").expect("u32 integer type"),
            value: 42.into(),
        },
        "42",
    )
    .expect("valid integer const");
    assert_eq!(int_val.index_identity().as_deref(), Some("integer(42)"));
    assert_eq!(
        int_val.application_identity().as_deref(),
        Some("named(integer-const(42))")
    );

    let bool_val = CanonicalConstValue::boolean(true);
    assert_eq!(bool_val.index_identity().as_deref(), Some("boolean(true)"));
    assert_eq!(
        bool_val.application_identity().as_deref(),
        Some("named(canonical-const(type(bool),encoding(boolean4:true)))")
    );

    // Aggregate with delimiters `(`, `)`, `,`, `\` and multi-byte UTF-8 in type name.
    let agg_decoded = DecodedCanonicalConstValue::Record {
        type_name: "pkg::Pair(a,b\\μ)".to_owned(),
        fields: vec![(
            "flag".to_owned(),
            DecodedCanonicalConstValue::Boolean(false),
        )],
    };
    let agg = CanonicalConstValue::from_decoded(&agg_decoded, "Pair").expect("valid aggregate");
    let expected_compound = format!(
        "canonical-const(type(pkg::Pair\\(a\\,b\\\\μ\\)),encoding({}))",
        agg.encoding
            .replace('\\', "\\\\")
            .replace('(', "\\(")
            .replace(')', "\\)")
            .replace(',', "\\,")
    );
    assert_eq!(
        agg.index_identity().as_deref(),
        Some(expected_compound.as_str())
    );
    assert_eq!(
        agg.application_identity().as_deref(),
        Some(format!("named({expected_compound})").as_str())
    );

    // Negative controls: empty type_name and non-canonical encoding must be rejected.
    let empty_type = CanonicalConstValue::new("", agg.encoding.clone(), "Pair");
    assert_eq!(empty_type.index_identity(), None);
    let malformed = CanonicalConstValue::new("u32", "integer03:u322:42", "42");
    assert_eq!(malformed.index_identity(), None);
    assert_eq!(malformed.application_identity(), None);
}
