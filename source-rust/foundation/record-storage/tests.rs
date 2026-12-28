// Unit tests for `record_storage` covering shared identity, budgets, canonical collection order, varints, and generation remapping.

use crate::{Record, RecordLimits, decode, encode};
use std::sync::Arc;

#[test]
fn an_external_value_is_supplied_by_the_reader_and_never_copied() {
    #[derive(Debug, PartialEq, Eq, Record)]
    struct Holder {
        ambient: Arc<String>,
        again: Arc<String>,
        own: u64,
    }
    let limits = RecordLimits::default();
    let ambient = Arc::new("first compile".to_owned());
    let holder = Holder {
        ambient: Arc::clone(&ambient),
        again: Arc::clone(&ambient),
        own: 7,
    };
    let bytes = crate::encode_beside(&holder, &ambient, limits).unwrap();
    let other = Arc::new("second compile".to_owned());
    let other_bytes = crate::encode_beside(
        &Holder {
            ambient: Arc::clone(&other),
            again: Arc::clone(&other),
            own: 7,
        },
        &other,
        limits,
    )
    .unwrap();
    assert_eq!(bytes, other_bytes);
    let restored: Holder = crate::decode_beside(&bytes, Arc::clone(&other), limits).unwrap();
    assert!(Arc::ptr_eq(&restored.ambient, &other) && Arc::ptr_eq(&restored.again, &other));

    let stray = Holder {
        ambient: Arc::clone(&ambient),
        again: Arc::new("first compile".to_owned()),
        own: 7,
    };
    assert!(crate::encode_beside(&stray, &ambient, limits).is_err());
}

#[test]
fn equal_hashed_collections_write_equal_bytes() {
    let ascending_key_map: std::collections::HashMap<u64, String> =
        (0..64).map(|key| (key, key.to_string())).collect();
    let descending_key_map: std::collections::HashMap<u64, String> =
        (0..64).rev().map(|key| (key, key.to_string())).collect();
    let limits = RecordLimits::default();
    let encoded_map_bytes = encode(&ascending_key_map, limits).unwrap();
    assert_eq!(
        encoded_map_bytes,
        encode(&descending_key_map, limits).unwrap()
    );
    let restored_map: std::collections::HashMap<u64, String> =
        decode(&encoded_map_bytes, limits).unwrap();
    assert_eq!(restored_map, ascending_key_map);

    let ascending_value_set: std::collections::HashSet<String> =
        (0..64).map(|value| value.to_string()).collect();
    let descending_value_set: std::collections::HashSet<String> =
        (0..64).rev().map(|value| value.to_string()).collect();
    assert_eq!(
        encode(&ascending_value_set, limits).unwrap(),
        encode(&descending_value_set, limits).unwrap()
    );
}

#[derive(Debug, PartialEq, Eq, Record)]
enum Payload {
    Empty,
    Count(u64),
    Named { name: Arc<str>, data: Vec<u16> },
}

#[derive(Debug, Record)]
struct Shared {
    first: Arc<Payload>,
    second: Arc<Payload>,
    #[record(skip)]
    derived: Vec<usize>,
}

#[test]
fn shares_one_graph_object_and_rebuilds_derived_state() {
    let value = Arc::new(Payload::Named {
        name: Arc::from("declaration"),
        data: vec![1, 2, 65535],
    });
    let original = Shared {
        first: Arc::clone(&value),
        second: value,
        derived: vec![3, 9],
    };
    let bytes = encode(&original, RecordLimits::default()).unwrap();
    let restored: Shared = decode(&bytes, RecordLimits::default()).unwrap();
    assert_eq!(restored.first, original.first);
    assert!(Arc::ptr_eq(&restored.first, &restored.second));
    assert!(restored.derived.is_empty());
}

#[test]
fn rejects_every_truncation_trailing_data_and_foreign_variants() {
    let value = Payload::Named {
        name: Arc::from("source"),
        data: vec![4, 7],
    };
    let bytes = encode(&value, RecordLimits::default()).unwrap();
    for length in 0..bytes.len() {
        assert!(decode::<Payload>(&bytes[..length], RecordLimits::default()).is_err());
    }
    let mut trailing = bytes.clone();
    trailing.push(0);
    assert!(decode::<Payload>(&trailing, RecordLimits::default()).is_err());
    let mut foreign = bytes;
    foreign[0] = 0x7f;
    assert!(decode::<Payload>(&foreign, RecordLimits::default()).is_err());
}

#[test]
fn rejects_allocation_abuse_and_unpublished_shared_references() {
    let bytes = [0xffu8, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x01];
    assert!(decode::<Vec<u64>>(&bytes, RecordLimits::default()).is_err());
    let mut reference = 1u64.to_le_bytes().to_vec();
    reference.push(0);
    assert!(decode::<Arc<u64>>(&reference, RecordLimits::default()).is_err());
    let mut definition = 2u64.to_le_bytes().to_vec();
    definition.push(1);
    definition.extend_from_slice(&4u64.to_le_bytes());
    assert!(decode::<Arc<u64>>(&definition, RecordLimits::default()).is_err());
}

#[test]
fn varint_roundtrip_and_overflow_refusal() {
    for value in [
        0usize,
        1,
        127,
        128,
        16383,
        16384,
        u32::MAX as usize,
        usize::MAX,
    ] {
        let bytes = encode(&value, RecordLimits::default()).unwrap();
        assert_eq!(
            decode::<usize>(&bytes, RecordLimits::default()).unwrap(),
            value
        );
        for prefix_length in 0..bytes.len() {
            assert!(decode::<usize>(&bytes[..prefix_length], RecordLimits::default()).is_err());
        }
    }
    let overflow = [0xffu8, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x02];
    assert!(decode::<usize>(&overflow, RecordLimits::default()).is_err());
}

#[test]
fn shared_allocation_budgets_include_alignment_and_zero_sized_values() {
    #[derive(Debug, PartialEq, Eq, Record)]
    struct Empty;
    #[repr(align(4096))]
    #[derive(Debug, PartialEq, Eq, Record)]
    struct Aligned(u8);
    #[repr(align(4096))]
    #[derive(Debug, Clone, PartialEq, Eq, Record)]
    struct AlignedEmpty;

    fn check<Value: Record + std::fmt::Debug + PartialEq + 'static>(value: Value) {
        check_arc(Arc::new(value), std::alloc::Layout::new::<Value>(), 0);
    }
    fn check_arc<Value: std::fmt::Debug + PartialEq + ?Sized + 'static>(
        value: Arc<Value>,
        layout: std::alloc::Layout,
        value_allocation: usize,
    ) where
        Arc<Value>: Record,
    {
        let bytes = encode(&value, RecordLimits::default()).unwrap();
        let allocation = std::mem::size_of::<Option<Box<dyn std::any::Any>>>()
            + crate::shared_allocation_bytes(layout).unwrap()
            + std::mem::size_of::<Arc<Value>>()
            + value_allocation;
        let limits = RecordLimits {
            allocation,
            ..RecordLimits::default()
        };
        assert_eq!(*decode::<Arc<Value>>(&bytes, limits).unwrap(), *value);
        assert!(
            decode::<Arc<Value>>(
                &bytes,
                RecordLimits {
                    allocation: allocation - 1,
                    ..limits
                }
            )
            .is_err()
        );
    }
    check(7u32);
    check(Empty);
    check(Aligned(7));
    check(AlignedEmpty);
    check_arc(
        Arc::<str>::from("abc"),
        std::alloc::Layout::array::<u8>(3).unwrap(),
        3,
    );
    check_arc(
        Arc::<[u16]>::from([1, 2]),
        std::alloc::Layout::array::<u16>(2).unwrap(),
        4,
    );
    check_arc(
        Arc::<[AlignedEmpty]>::from(vec![AlignedEmpty; 3]),
        std::alloc::Layout::array::<AlignedEmpty>(3).unwrap(),
        0,
    );
}

#[test]
fn insufficient_shared_layout_budget_refuses_before_reading_the_value() {
    use std::sync::atomic::{AtomicUsize, Ordering};
    static READS: AtomicUsize = AtomicUsize::new(0);
    #[repr(align(4096))]
    struct AlignedEmpty;
    impl Record for AlignedEmpty {
        fn write(&self, _: &mut crate::RecordWriter) -> Result<(), crate::RecordError> {
            Ok(())
        }
        fn read<Context>(
            _: &mut crate::RecordReader<'_, Context>,
        ) -> Result<Self, crate::RecordError> {
            READS.fetch_add(1, Ordering::Relaxed);
            Ok(Self)
        }
    }
    let value = Arc::new(AlignedEmpty);
    let bytes = encode(&value, RecordLimits::default()).unwrap();
    let allocation = std::mem::size_of::<Option<Box<dyn std::any::Any>>>()
        + crate::shared_allocation_bytes(std::alloc::Layout::new::<AlignedEmpty>()).unwrap()
        - 1;
    assert!(
        decode::<Arc<AlignedEmpty>>(
            &bytes,
            RecordLimits {
                allocation,
                ..RecordLimits::default()
            }
        )
        .is_err()
    );
    assert_eq!(READS.load(Ordering::Relaxed), 0);
}

#[derive(Debug, Record)]
struct Link(Option<Box<Link>>);

#[test]
fn bounds_both_encoding_and_decoding_depth() {
    let value = Link(Some(Box::new(Link(Some(Box::new(Link(None)))))));
    let limits = RecordLimits {
        depth: 3,
        ..RecordLimits::default()
    };
    assert!(encode(&value, limits).is_err());
    let bytes = encode(&value, RecordLimits::default()).unwrap();
    assert!(decode::<Link>(&bytes, limits).is_err());
}

#[test]
fn fixed_width_sequences_keep_little_endian_bits_and_shared_array_identity() {
    let values = [0_u32, 1, u32::MAX, 0x10203040];
    let mut bytes = vec![4_u8];
    for value in values {
        bytes.extend_from_slice(&value.to_le_bytes());
    }
    assert_eq!(
        decode::<Vec<u32>>(&bytes, RecordLimits::default()).unwrap(),
        values
    );
    assert_eq!(
        decode::<[u32; 4]>(&bytes, RecordLimits::default()).unwrap(),
        values
    );
    assert_eq!(encode(&values, RecordLimits::default()).unwrap(), bytes);
    let shared = Arc::new([0_u8, 7, 128, 255]);
    let original = (shared.clone(), shared);
    let restored: (Arc<[u8; 4]>, Arc<[u8; 4]>) = decode(
        &encode(&original, RecordLimits::default()).unwrap(),
        RecordLimits::default(),
    )
    .unwrap();
    assert_eq!(*restored.0, [0, 7, 128, 255]);
    assert!(Arc::ptr_eq(&restored.0, &restored.1));
    let bits = [
        0x7ff8000000000001_u64,
        0x8000000000000000,
        0xfff0000000000000,
    ];
    let floats = bits.map(f64::from_bits);
    let restored: [f64; 3] = decode(
        &encode(&floats, RecordLimits::default()).unwrap(),
        RecordLimits::default(),
    )
    .unwrap();
    assert_eq!(restored.map(f64::to_bits), bits);
    let signed = [i16::MIN, -1, 0, i16::MAX];
    assert_eq!(
        decode::<[i16; 4]>(
            &encode(&signed, RecordLimits::default()).unwrap(),
            RecordLimits::default()
        )
        .unwrap(),
        signed
    );
}

#[test]
fn fixed_width_sequences_keep_size_budget_and_value_refusals() {
    let bytes = encode(&[1_u32, 2, 3], RecordLimits::default()).unwrap();
    for length in 0..bytes.len() {
        assert!(decode::<[u32; 3]>(&bytes[..length], RecordLimits::default()).is_err());
        assert!(decode::<Vec<u32>>(&bytes[..length], RecordLimits::default()).is_err());
    }
    assert!(decode::<[u32; 2]>(&bytes, RecordLimits::default()).is_err());
    for limits in [
        RecordLimits {
            allocation: 11,
            ..RecordLimits::default()
        },
        RecordLimits {
            elements: 2,
            ..RecordLimits::default()
        },
    ] {
        assert!(decode::<[u32; 3]>(&bytes, limits).is_err());
        assert!(decode::<Vec<u32>>(&bytes, limits).is_err());
    }
    let invalid_bool = vec![2_u8, 0, 2];
    assert!(decode::<Vec<bool>>(&invalid_bool, RecordLimits::default()).is_err());
    assert!(decode::<[bool; 2]>(&invalid_bool, RecordLimits::default()).is_err());
    assert_eq!(
        decode::<[u32; 0]>(&[0_u8], RecordLimits::default()).unwrap(),
        []
    );
}

#[test]
fn generation_domains_preserve_semantic_handles_and_separate_equal_old_tags() {
    struct Text;
    struct OtherText;
    struct Semantic;
    let mut input = crate::RecordReader::<()>::new(&[], RecordLimits::default()).unwrap();
    input.remap_generations::<Text>();
    assert_eq!(input.generation::<Semantic>(3).unwrap(), 3);
    assert!(input.generation::<Text>(3).is_err());
    assert_eq!(
        input
            .define_generation::<Text, _>(3, &"source", || Ok(11))
            .unwrap(),
        11
    );
    assert_eq!(
        input
            .define_generation::<OtherText, _>(3, &"other", || Ok(22))
            .unwrap(),
        22
    );
    input.remap_generations::<Text>();
    assert_eq!(
        input
            .define_generation::<Text, _>(3, &"source", || panic!(
                "must reuse the existing correspondence"
            ))
            .unwrap(),
        11
    );
    assert!(
        input
            .define_generation::<Text, _>(3, &"changed", || Ok(33))
            .is_err()
    );
    assert!(
        input
            .define_generation::<Text, _>(3, &17_u32, || Ok(33))
            .is_err()
    );
    assert_eq!(input.generation::<Text>(3).unwrap(), 11);
    assert_eq!(input.generation::<OtherText>(3).unwrap(), 22);
    assert_eq!(input.generation::<Semantic>(3).unwrap(), 3);
}

#[test]
fn failed_generation_publication_does_not_register_or_publish_a_domain() {
    struct Text;
    for limits in [
        RecordLimits {
            allocation: 0,
            ..RecordLimits::default()
        },
        RecordLimits {
            elements: 0,
            ..RecordLimits::default()
        },
    ] {
        let mut input = crate::RecordReader::<()>::new(&[], limits).unwrap();
        assert!(
            input
                .define_generation::<Text, _>(3, &"source", || panic!(
                    "budget must refuse before allocating a generation"
                ))
                .is_err()
        );
        assert_eq!(input.generation::<Text>(3).unwrap(), 3);
    }
    let mut input = crate::RecordReader::<()>::new(&[], RecordLimits::default()).unwrap();
    assert!(
        input
            .define_generation::<Text, _>(3, &"source", || Err("generation exhausted"))
            .is_err()
    );
    assert_eq!(input.generation::<Text>(3).unwrap(), 3);
    input.remap_generations::<Text>();
    assert!(
        input
            .define_generation::<Text, _>(3, &"source", || Err("generation exhausted"))
            .is_err()
    );
    assert!(input.generation::<Text>(3).is_err());
}

#[test]
fn out_of_order_generation_remappings_lookup_canonically() {
    struct Domain;
    let mut input = crate::RecordReader::<()>::new(&[], RecordLimits::default()).unwrap();
    input.remap_generations::<Domain>();
    for (original_generation, restored_generation, label) in [
        (30_u32, 300_u32, "thirty"),
        (10, 100, "ten"),
        (50, 500, "fifty"),
        (20, 200, "twenty"),
        (40, 400, "forty"),
    ] {
        assert_eq!(
            input
                .define_generation::<Domain, _>(original_generation, &label, || Ok(
                    restored_generation
                ))
                .unwrap(),
            restored_generation
        );
    }
    for (original_generation, restored_generation, label) in [
        (10_u32, 100_u32, "ten"),
        (20, 200, "twenty"),
        (30, 300, "thirty"),
        (40, 400, "forty"),
        (50, 500, "fifty"),
    ] {
        assert_eq!(
            input.generation::<Domain>(original_generation).unwrap(),
            restored_generation
        );
        assert_eq!(
            input
                .define_generation::<Domain, _>(original_generation, &label, || panic!(
                    "already defined"
                ))
                .unwrap(),
            restored_generation
        );
    }
    assert!(
        input
            .define_generation::<Domain, _>(30, &"mismatch", || Ok(999))
            .is_err()
    );
    assert!(input.generation::<Domain>(25).is_err());
}

#[test]
fn empty_singleton_and_multi_entry_collections_encode_canonically() {
    use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

    let limits = RecordLimits::default();

    let empty_map: HashMap<String, u32> = HashMap::new();
    assert_eq!(
        decode::<HashMap<String, u32>>(&encode(&empty_map, limits).unwrap(), limits).unwrap(),
        empty_map
    );
    let single_map: HashMap<String, u32> = HashMap::from([("only".to_owned(), 7)]);
    assert_eq!(
        decode::<HashMap<String, u32>>(&encode(&single_map, limits).unwrap(), limits).unwrap(),
        single_map
    );
    let single_set: HashSet<String> = HashSet::from(["only".to_owned()]);
    assert_eq!(
        decode::<HashSet<String>>(&encode(&single_set, limits).unwrap(), limits).unwrap(),
        single_set
    );

    let map_a: HashMap<String, u32> = HashMap::from([
        ("beta".to_owned(), 2),
        ("alpha".to_owned(), 1),
        ("gamma".to_owned(), 3),
    ]);
    let map_b: HashMap<String, u32> = HashMap::from([
        ("gamma".to_owned(), 3),
        ("beta".to_owned(), 2),
        ("alpha".to_owned(), 1),
    ]);
    assert_eq!(
        encode(&map_a, limits).unwrap(),
        encode(&map_b, limits).unwrap()
    );
    assert_eq!(
        decode::<HashMap<String, u32>>(&encode(&map_a, limits).unwrap(), limits).unwrap(),
        map_a
    );

    let set_a: HashSet<u32> = HashSet::from([30, 10, 20]);
    let set_b: HashSet<u32> = HashSet::from([10, 30, 20]);
    assert_eq!(
        encode(&set_a, limits).unwrap(),
        encode(&set_b, limits).unwrap()
    );

    let bmap_single: BTreeMap<u32, u32> = BTreeMap::from([(1, 100)]);
    let bset_single: BTreeSet<u32> = BTreeSet::from([1]);
    assert_eq!(
        decode::<BTreeMap<u32, u32>>(&encode(&bmap_single, limits).unwrap(), limits).unwrap(),
        bmap_single
    );
    assert_eq!(
        decode::<BTreeSet<u32>>(&encode(&bset_single, limits).unwrap(), limits).unwrap(),
        bset_single
    );
}

#[test]
fn bulk_byte_containers_preserve_wire_format_sharing_and_limits() {
    #[derive(Debug, PartialEq, Eq, Record)]
    struct ByteBundle {
        vec_bytes: Vec<u8>,
        boxed_bytes: Box<[u8]>,
        shared_first: Arc<[u8]>,
        shared_second: Arc<[u8]>,
        digest: [u8; 32],
        empty: [u8; 0],
        cow_bytes: std::borrow::Cow<'static, [u8]>,
    }

    let limits = RecordLimits::default();
    let shared: Arc<[u8]> = Arc::from(&b"shared-bulk-payload"[..]);
    let digest: [u8; 32] = std::array::from_fn(|index| (index as u8).wrapping_mul(7));
    let bundle = ByteBundle {
        vec_bytes: (0u8..=255).collect(),
        boxed_bytes: Box::from(&b"boxed-bytes"[..]),
        shared_first: Arc::clone(&shared),
        shared_second: shared,
        digest,
        empty: [],
        cow_bytes: std::borrow::Cow::Borrowed(b"borrowed-cow"),
    };

    let encoded = encode(&bundle, limits).unwrap();
    // Wire format for `[u8; 32]` is varint length 32 followed by raw bytes.
    let encoded_digest = encode(&digest, limits).unwrap();
    assert_eq!(encoded_digest[0], 32);
    assert_eq!(&encoded_digest[1..], &digest);

    let restored: ByteBundle = decode(&encoded, limits).unwrap();
    assert_eq!(restored, bundle);
    assert!(Arc::ptr_eq(&restored.shared_first, &restored.shared_second));

    // Every truncation point of every byte container fails cleanly.
    for prefix_length in 0..encoded_digest.len() {
        assert!(decode::<[u8; 32]>(&encoded_digest[..prefix_length], limits).is_err());
    }
    let encoded_vec = encode(&bundle.vec_bytes, limits).unwrap();
    for prefix_length in 0..encoded_vec.len() {
        assert!(decode::<Vec<u8>>(&encoded_vec[..prefix_length], limits).is_err());
    }
    let encoded_arc = encode(&bundle.shared_first, limits).unwrap();
    for prefix_length in 0..encoded_arc.len() {
        assert!(decode::<Arc<[u8]>>(&encoded_arc[..prefix_length], limits).is_err());
    }
}

#[test]
fn shared_values_preserve_identity_across_inline_to_map_spill() {
    use crate::{RecordWriter, decode_beside, encode_beside};

    #[derive(Debug, PartialEq, Eq, Record)]
    struct ExternalContext(u64);

    #[derive(Debug, PartialEq, Eq, Record)]
    struct ManyShared {
        context: Arc<ExternalContext>,
        items: Vec<Arc<String>>,
        repeated: Vec<Arc<String>>,
    }

    let limits = RecordLimits::default();
    let external = Arc::new(ExternalContext(42));
    let distinct: Vec<Arc<String>> = (0..16)
        .map(|index| Arc::new(format!("node-{index}")))
        .collect();
    let payload = ManyShared {
        context: Arc::clone(&external),
        items: distinct.clone(),
        repeated: distinct.iter().rev().map(Arc::clone).collect(),
    };

    let encoded = encode_beside(&payload, &external, limits).unwrap();
    let decoded: ManyShared = decode_beside(&encoded, Arc::clone(&external), limits).unwrap();
    assert!(Arc::ptr_eq(&decoded.context, &external));
    assert_eq!(decoded.items.len(), 16);
    assert_eq!(decoded.repeated.len(), 16);
    for index in 0..16 {
        assert_eq!(decoded.items[index].as_str(), format!("node-{index}"));
        assert!(Arc::ptr_eq(
            &decoded.items[index],
            &decoded.repeated[15 - index]
        ));
    }

    // A second distinct allocation of the external type must still fail closed after spilling.
    let rogue_external = ManyShared {
        context: Arc::new(ExternalContext(99)),
        items: distinct,
        repeated: Vec::new(),
    };
    assert!(encode_beside(&rogue_external, &external, limits).is_err());

    // Scratch reset reuses the writer cleanly across both inline and spilled states.
    let mut writer = RecordWriter::new(limits);
    for (index, item) in payload.items.iter().enumerate() {
        let (identity, is_first) = writer.shared_identity(Arc::as_ptr(item), 0).unwrap();
        assert_eq!(identity, (index as u64) + 1);
        assert!(is_first);
    }
    writer.reset_scratch_record();
    let (identity_after_reset, is_first_after_reset) = writer
        .shared_identity(Arc::as_ptr(&payload.items[0]), 0)
        .unwrap();
    assert_eq!(identity_after_reset, 1);
    assert!(is_first_after_reset);
}

#[test]
fn bulk_primitive_slices_and_arrays_roundtrip_and_reject_malformed() {
    #[derive(Debug, PartialEq, Record)]
    struct PrimitiveBundle {
        u32s: Vec<u32>,
        u64s: Vec<u64>,
        i8s: Vec<i8>,
        flags: Vec<bool>,
        fixed_u32: [u32; 4],
        fixed_u64: [u64; 3],
        fixed_flags: [bool; 5],
        fixed_i8: [i8; 4],
        floats: Vec<f64>,
    }

    let limits = RecordLimits::default();
    let bundle = PrimitiveBundle {
        u32s: vec![0, 1, 0x1234_5678, u32::MAX],
        u64s: vec![0, 42, 0x0123_4567_89ab_cdef, u64::MAX],
        i8s: vec![i8::MIN, -1, 0, 1, i8::MAX],
        flags: vec![true, false, true, true, false, false, true],
        fixed_u32: [10, 20, 30, 40],
        fixed_u64: [100, 200, 300],
        fixed_flags: [false, true, false, true, true],
        fixed_i8: [-128, -1, 0, 127],
        floats: vec![0.0, -1.5, 3.25],
    };

    let encoded = encode(&bundle, limits).unwrap();
    let restored: PrimitiveBundle = decode(&encoded, limits).unwrap();
    assert_eq!(restored, bundle);

    // Byte limit is enforced cleanly on bulk write_slice.
    let tight = RecordLimits { bytes: 8, ..limits };
    assert!(encode(&bundle.u64s, tight).is_err());

    // Truncated u32 vec & array fail cleanly.
    let encoded_u32s = encode(&bundle.u32s, limits).unwrap();
    for prefix_length in 0..encoded_u32s.len() {
        assert!(decode::<Vec<u32>>(&encoded_u32s[..prefix_length], limits).is_err());
    }
    let encoded_fixed = encode(&bundle.fixed_u32, limits).unwrap();
    for prefix_length in 0..encoded_fixed.len() {
        assert!(decode::<[u32; 4]>(&encoded_fixed[..prefix_length], limits).is_err());
    }

    // Invalid boolean byte inside Vec<bool> and [bool; 5] reports exact position.
    let mut bad_flags = encode(&bundle.flags, limits).unwrap();
    bad_flags[3] = 2;
    let decoding_error = decode::<Vec<bool>>(&bad_flags, limits).unwrap_err();
    assert_eq!(decoding_error.position, 4);
    let mut bad_fixed_flags = encode(&bundle.fixed_flags, limits).unwrap();
    bad_fixed_flags[4] = 9;
    let decoding_error = decode::<[bool; 5]>(&bad_fixed_flags, limits).unwrap_err();
    assert_eq!(decoding_error.position, 5);
}

#[test]
fn varint_1_byte_2_byte_and_multi_byte_boundaries_roundtrip_and_preserve_error_positions() {
    use crate::{RecordReader, RecordWriter};

    let limits = RecordLimits::default();
    let boundary_values = [
        0u64,
        1,
        127,
        128,
        300,
        16_383,
        16_384,
        2_097_151,
        u32::MAX as u64,
        (u32::MAX as u64) + 1,
        u64::MAX,
    ];
    let mut writer = RecordWriter::new(limits);
    for &value in &boundary_values {
        writer.write_var_u64(value).unwrap();
    }
    let encoded = writer.finish();
    let mut reader = RecordReader::<()>::new(&encoded, limits).unwrap();
    for &expected in &boundary_values {
        assert_eq!(reader.read_var_u64().unwrap(), expected);
    }
    reader.finish().unwrap();

    // 10-byte overflow reports position after the 10th byte; truncation reports EOF.
    let overflow_bytes = [0xffu8, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x02];
    let mut overflow_reader = RecordReader::<()>::new(&overflow_bytes, limits).unwrap();
    let decoding_error = overflow_reader.read_var_u64().unwrap_err();
    assert_eq!(decoding_error.position, 10);

    let mut truncated_reader = RecordReader::<()>::new(&overflow_bytes[..9], limits).unwrap();
    let truncated_error = truncated_reader.read_var_u64().unwrap_err();
    assert_eq!(truncated_error.position, 9);

    let mut u32_over = RecordWriter::new(limits);
    u32_over.write_var_u64((u32::MAX as u64) + 1).unwrap();
    let u32_over_bytes = u32_over.finish();
    let mut u32_reader = RecordReader::<()>::new(&u32_over_bytes, limits).unwrap();
    assert!(u32_reader.read_var_u32().is_err());
}

#[test]
fn direct_boxed_and_arc_primitive_slices_roundtrip_share_and_report_exact_bool_error_pos() {
    #[derive(Debug, PartialEq, Record)]
    struct PrimitiveSlices {
        signed_box: Box<[i8]>,
        signed_arc: Arc<[i8]>,
        words_box: Box<[u32]>,
        words_arc_a: Arc<[u32]>,
        words_arc_b: Arc<[u32]>,
        longs_box: Box<[u64]>,
        longs_arc: Arc<[u64]>,
        floats_arc: Arc<[f64]>,
        flags_box: Box<[bool]>,
        flags_arc: Arc<[bool]>,
    }

    let limits = RecordLimits::default();
    let shared_words: Arc<[u32]> = Arc::from([7u32, 0x1234_5678, u32::MAX]);
    let original = PrimitiveSlices {
        signed_box: Box::from([-128i8, -1, 0, 127]),
        signed_arc: Arc::from([-5i8, 42]),
        words_box: Box::from([1u32, 2, 3, 4]),
        words_arc_a: Arc::clone(&shared_words),
        words_arc_b: shared_words,
        longs_box: Box::from([0u64, 0x0102_0304_0506_0708, u64::MAX]),
        longs_arc: Arc::from([11u64, 22, 33]),
        floats_arc: Arc::from([1.5f64, -2.25, 0.0]),
        flags_box: Box::from([true, false, true, false]),
        flags_arc: Arc::from([false, true, true]),
    };

    let bytes = encode(&original, limits).unwrap();
    let restored: PrimitiveSlices = decode(&bytes, limits).unwrap();
    assert_eq!(restored, original);
    assert!(Arc::ptr_eq(&restored.words_arc_a, &restored.words_arc_b));

    let mut bad_box_bool = encode(&Box::<[bool]>::from([true, false, true, true]), limits).unwrap();
    bad_box_bool[3] = 2;
    let decoding_error = decode::<Box<[bool]>>(&bad_box_bool, limits).unwrap_err();
    assert_eq!(decoding_error.position, 4);

    let mut bad_arc_bool = encode(&Arc::<[bool]>::from([true, false, true]), limits).unwrap();
    // Arc<[bool]> wire prefix: 8-byte identity + 1-byte first flag + 1-byte varint len (3) = 10 bytes.
    bad_arc_bool[12] = 7;
    let decoding_error = decode::<Arc<[bool]>>(&bad_arc_bool, limits).unwrap_err();
    assert_eq!(decoding_error.position, 13);
}

#[test]
fn shared_values_flat_table_grows_across_rehashes_and_resets_cleanly() {
    use crate::RecordWriter;

    let limits = RecordLimits::default();
    let mut writer = RecordWriter::new(limits);
    let distinct: Vec<Arc<String>> = (0..128)
        .map(|index| Arc::new(format!("shared-entry-{index}")))
        .collect();

    // Crosses inline (8) -> 32 -> 64 -> 128 -> 256 table slots and verifies exact identity stability.
    for (index, item) in distinct.iter().enumerate() {
        let (id, is_new) = writer
            .shared_identity(Arc::as_ptr(item), 1)
            .expect("insert shared entry");
        assert!(is_new);
        assert_eq!(id, (index as u64) + 1);
    }
    for (index, item) in distinct.iter().enumerate().rev() {
        let (id, is_new) = writer
            .shared_identity(Arc::as_ptr(item), 1)
            .expect("lookup shared entry");
        assert!(!is_new);
        assert_eq!(id, (index as u64) + 1);
    }

    // Reuse the spilled writer via reset_scratch_record and confirm cleared slots yield fresh 1-based identities.
    let subset: Vec<Arc<String>> = distinct[..40].to_vec();
    let payload = (
        subset.clone(),
        subset.iter().rev().cloned().collect::<Vec<_>>(),
    );
    writer.reset_scratch_record();
    payload
        .write(&mut writer)
        .expect("reused writer encodes after clear");
    let (decoded_forward, decoded_reverse): (Vec<Arc<String>>, Vec<Arc<String>>) =
        decode(writer.encoded_record_bytes(), limits).expect("decode reused payload");
    assert_eq!(decoded_forward.len(), 40);
    for index in 0..40 {
        assert!(Arc::ptr_eq(
            &decoded_forward[index],
            &decoded_reverse[39 - index]
        ));
    }
}

#[test]
fn reused_bytes_start_with_fresh_limits_and_shared_identities() {
    let shared = Arc::new("same allocation".to_owned());
    let limits = RecordLimits::default();
    let expected = encode(&shared, limits).unwrap();
    let mut writer = crate::RecordWriter::with_buffer(limits, expected.clone());
    shared.write(&mut writer).unwrap();
    assert_eq!(writer.finish(), expected);
    let mut short = crate::RecordWriter::with_buffer(RecordLimits { bytes: 1, ..limits }, expected);
    short.push(7).unwrap();
    assert!(short.push(8).is_err());
    assert_eq!(short.finish(), [7]);
}

#[test]
fn insufficient_shared_slice_layout_budget_refuses_before_reading_elements() {
    use std::sync::atomic::{AtomicUsize, Ordering};
    static SLICE_ELEMENT_READS: AtomicUsize = AtomicUsize::new(0);

    #[repr(align(4096))]
    #[derive(Clone)]
    struct AlignedEmptySliceElement;
    impl Record for AlignedEmptySliceElement {
        fn write(&self, _: &mut crate::RecordWriter) -> Result<(), crate::RecordError> {
            Ok(())
        }
        fn read<Context>(
            _: &mut crate::RecordReader<'_, Context>,
        ) -> Result<Self, crate::RecordError> {
            SLICE_ELEMENT_READS.fetch_add(1, Ordering::Relaxed);
            Ok(Self)
        }
    }

    let value: Arc<[AlignedEmptySliceElement]> = Arc::from(vec![AlignedEmptySliceElement; 3]);
    let bytes = encode(&value, RecordLimits::default()).unwrap();
    let insufficient_allocation = std::mem::size_of::<Option<Box<dyn std::any::Any>>>()
        + crate::shared_allocation_bytes(
            std::alloc::Layout::array::<AlignedEmptySliceElement>(3).unwrap(),
        )
        .unwrap()
        - 1;
    assert!(
        decode::<Arc<[AlignedEmptySliceElement]>>(
            &bytes,
            RecordLimits {
                allocation: insufficient_allocation,
                ..RecordLimits::default()
            }
        )
        .is_err()
    );
    assert_eq!(SLICE_ELEMENT_READS.load(Ordering::Relaxed), 0);
}

#[test]
fn zero_sized_and_truncated_hashed_collections_reject_without_large_preallocation() {
    use std::collections::{HashMap, HashSet};

    // Varint encoding of 1_000_000 (`0xc0 0x84 0x3d`) with zero trailing payload bytes.
    let mut oversized_length = Vec::new();
    let mut writer = crate::RecordWriter::new(RecordLimits::default());
    writer.write_var_u64(1_000_000).unwrap();
    oversized_length.extend_from_slice(&writer.finish());

    let tight_limits = RecordLimits {
        allocation: 0,
        elements: 1_000_000,
        ..RecordLimits::default()
    };
    assert!(decode::<HashSet<()>>(&oversized_length, tight_limits).is_err());
    assert!(decode::<HashMap<(), ()>>(&oversized_length, tight_limits).is_err());

    let truncated_limits = RecordLimits::default();
    assert!(decode::<HashMap<u64, u64>>(&oversized_length, truncated_limits).is_err());
    assert!(decode::<HashSet<u64>>(&oversized_length, truncated_limits).is_err());
}

#[test]
fn truncated_and_layout_overflow_sequences_reject_without_large_preallocation_or_panic() {
    #[derive(Debug, PartialEq, Eq, Record)]
    struct LargeElement([u64; 16]);

    // 3-byte varint declaring 1_000_000 elements with zero trailing payload bytes.
    let mut writer = crate::RecordWriter::new(RecordLimits::default());
    writer.write_var_u64(1_000_000).unwrap();
    let truncated_sequence = writer.finish();

    // Must fail immediately on truncated payload without preallocating 128 MiB for Vec<LargeElement>.
    let default_limits = RecordLimits::default();
    let vec_error = decode::<Vec<LargeElement>>(&truncated_sequence, default_limits).unwrap_err();
    assert!(
        vec_error.to_string().contains("truncated value"),
        "{vec_error}"
    );
    let boxed_error = decode::<Box<[String]>>(&truncated_sequence, default_limits).unwrap_err();
    assert!(
        boxed_error.to_string().contains("truncated value"),
        "{boxed_error}"
    );

    // Zero-sized element sequences (no per-element wire bytes) continue to roundtrip cleanly.
    let unit_vec = vec![(); 128];
    let encoded_units = encode(&unit_vec, default_limits).unwrap();
    assert_eq!(
        decode::<Vec<()>>(&encoded_units, default_limits).unwrap(),
        unit_vec
    );

    // Sequence byte size exceeding `isize::MAX` (even under unbounded allocation limits)
    // must fail cleanly with layout overflow rather than panicking in `Vec::with_capacity`.
    let layout_overflow_count = (isize::MAX as usize / std::mem::size_of::<u64>()) + 1;
    let mut overflow_writer = crate::RecordWriter::new(default_limits);
    overflow_writer
        .write_var_u64(layout_overflow_count as u64)
        .unwrap();
    let overflow_bytes = overflow_writer.finish();
    let unbounded_limits = RecordLimits {
        elements: usize::MAX,
        allocation: usize::MAX,
        ..default_limits
    };
    let overflow_error = decode::<Vec<u64>>(&overflow_bytes, unbounded_limits).unwrap_err();
    assert!(
        overflow_error
            .to_string()
            .contains("sequence allocation overflow"),
        "{overflow_error}"
    );
}

#[test]
fn os_string_and_path_encode_and_decode_use_symmetric_depth() {
    let os_value = std::ffi::OsString::from("relative/module.omg");
    let path_value = std::path::PathBuf::from("relative/module.omg");

    let zero_depth = RecordLimits {
        depth: 0,
        ..RecordLimits::default()
    };
    assert!(encode(&os_value, zero_depth).is_err());
    assert!(encode(&path_value, zero_depth).is_err());

    let one_depth = RecordLimits {
        depth: 1,
        ..RecordLimits::default()
    };
    let encoded_os = encode(&os_value, one_depth).unwrap();
    let encoded_path = encode(&path_value, one_depth).unwrap();
    assert!(decode::<std::ffi::OsString>(&encoded_os, zero_depth).is_err());
    assert!(decode::<std::path::PathBuf>(&encoded_path, zero_depth).is_err());
    assert_eq!(
        decode::<std::ffi::OsString>(&encoded_os, one_depth).unwrap(),
        os_value
    );
    assert_eq!(
        decode::<std::path::PathBuf>(&encoded_path, one_depth).unwrap(),
        path_value
    );
}

#[test]
fn encode_beside_canonical_map_keys_preserve_external_identity_without_serializing_payload() {
    use crate::{decode_beside, encode_beside};
    use std::collections::HashMap;

    #[derive(Debug, PartialEq, Eq, Hash)]
    struct NeverSerializedExternal(u64);

    impl Record for NeverSerializedExternal {
        fn write(&self, _: &mut crate::RecordWriter) -> Result<(), crate::RecordError> {
            panic!("external value must never be serialized inline, even inside canonical map keys")
        }
        fn read<Context>(
            _: &mut crate::RecordReader<'_, Context>,
        ) -> Result<Self, crate::RecordError> {
            panic!("external value must never be decoded inline")
        }
    }

    let limits = RecordLimits::default();
    let external = Arc::new(NeverSerializedExternal(7));
    let map_a: HashMap<(Arc<NeverSerializedExternal>, u32), u32> = HashMap::from([
        ((Arc::clone(&external), 2), 20),
        ((Arc::clone(&external), 1), 10),
        ((Arc::clone(&external), 3), 30),
    ]);
    let map_b: HashMap<(Arc<NeverSerializedExternal>, u32), u32> = HashMap::from([
        ((Arc::clone(&external), 3), 30),
        ((Arc::clone(&external), 1), 10),
        ((Arc::clone(&external), 2), 20),
    ]);

    let encoded_a = encode_beside(&map_a, &external, limits).unwrap();
    let encoded_b = encode_beside(&map_b, &external, limits).unwrap();
    assert_eq!(encoded_a, encoded_b);

    let restored: HashMap<(Arc<NeverSerializedExternal>, u32), u32> =
        decode_beside(&encoded_a, Arc::clone(&external), limits).unwrap();
    assert_eq!(restored, map_a);
    for (shared, _) in restored.keys() {
        assert!(Arc::ptr_eq(shared, &external));
    }

    // A second distinct allocation of the external type inside a map key must fail closed.
    let rogue_map: HashMap<(Arc<NeverSerializedExternal>, u32), u32> = HashMap::from([
        ((Arc::clone(&external), 1), 10),
        ((Arc::new(NeverSerializedExternal(7)), 2), 20),
    ]);
    assert!(encode_beside(&rogue_map, &external, limits).is_err());
}

#[test]
fn non_canonical_overlong_varints_are_rejected_across_all_widths() {
    use crate::RecordReader;

    let limits = RecordLimits::default();
    let overlong_cases: &[(&[u8], usize)] = &[
        (&[0x80, 0x00], 2),
        (&[0x81, 0x00], 2),
        (&[0xff, 0x00], 2),
        (&[0x80, 0x80, 0x00], 3),
        (&[0x81, 0x80, 0x00], 3),
        (
            &[0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x00],
            10,
        ),
    ];
    for &(encoded, expected_position) in overlong_cases {
        let mut reader = RecordReader::<()>::new(encoded, limits).unwrap();
        let error = reader
            .read_var_u64()
            .expect_err("overlong varint must be rejected");
        assert_eq!(error.position, expected_position);
        assert!(
            error.to_string().contains("non-canonical varint"),
            "{error}"
        );
        assert!(decode::<usize>(encoded, limits).is_err());
    }

    // Minimal 10-byte encoding for 2^63 must still decode cleanly.
    let minimum_ten_byte = [0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x01];
    let mut reader = RecordReader::<()>::new(&minimum_ten_byte, limits).unwrap();
    assert_eq!(reader.read_var_u64().unwrap(), 1u64 << 63);
    reader.finish().unwrap();
}

#[test]
fn decode_beside_rejects_inline_definitions_of_the_external_type() {
    use crate::{decode_beside, encode_beside};

    #[derive(Debug, PartialEq, Eq, Record)]
    struct Holder {
        first: Arc<String>,
        second: Arc<String>,
    }

    let limits = RecordLimits::default();
    let external = Arc::new("external".to_owned());
    let valid_bytes = encode_beside(
        &Holder {
            first: Arc::clone(&external),
            second: Arc::clone(&external),
        },
        &external,
        limits,
    )
    .unwrap();
    let restored: Holder = decode_beside(&valid_bytes, Arc::clone(&external), limits).unwrap();
    assert!(Arc::ptr_eq(&restored.first, &external));
    assert!(Arc::ptr_eq(&restored.second, &external));

    // Forge a stream that references external identity 1 for `first`, then defines
    // a second inline `Arc<String>` at identity 2 for `second`.
    let mut forged = Vec::new();
    forged.extend_from_slice(&1u64.to_le_bytes());
    forged.push(0); // back-reference to external identity 1
    forged.extend_from_slice(&2u64.to_le_bytes());
    forged.push(1); // inline definition of identity 2
    forged.push(3); // string length 3
    forged.extend_from_slice(b"rog");
    let error = decode_beside::<Holder, String>(&forged, external, limits)
        .expect_err("decode_beside must reject inline definitions of the external type");
    assert!(
        error
            .to_string()
            .contains("a second value of the externally supplied type"),
        "{error}"
    );
}

#[test]
fn map_and_set_containers_enforce_symmetric_depth_and_scratch_budgets() {
    use crate::RecordWriter;
    use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

    let zero_depth = RecordLimits {
        depth: 0,
        ..RecordLimits::default()
    };
    let one_depth = RecordLimits {
        depth: 1,
        ..RecordLimits::default()
    };

    let bmap: BTreeMap<u32, u32> = BTreeMap::from([(1, 10), (2, 20)]);
    let bset: BTreeSet<u32> = BTreeSet::from([1, 2]);
    let hmap: HashMap<u32, u32> = HashMap::from([(1, 10), (2, 20)]);
    let hset: HashSet<u32> = HashSet::from([1, 2]);

    assert!(encode(&bmap, zero_depth).is_err());
    assert!(encode(&bset, zero_depth).is_err());
    assert!(encode(&hmap, zero_depth).is_err());
    assert!(encode(&hset, zero_depth).is_err());

    let encoded_bmap = encode(&bmap, one_depth).unwrap();
    let encoded_bset = encode(&bset, one_depth).unwrap();
    let encoded_hmap = encode(&hmap, one_depth).unwrap();
    let encoded_hset = encode(&hset, one_depth).unwrap();

    assert!(decode::<BTreeMap<u32, u32>>(&encoded_bmap, zero_depth).is_err());
    assert!(decode::<BTreeSet<u32>>(&encoded_bset, zero_depth).is_err());
    assert!(decode::<HashMap<u32, u32>>(&encoded_hmap, zero_depth).is_err());
    assert!(decode::<HashSet<u32>>(&encoded_hset, zero_depth).is_err());

    assert_eq!(
        decode::<BTreeMap<u32, u32>>(&encoded_bmap, one_depth).unwrap(),
        bmap
    );
    assert_eq!(
        decode::<BTreeSet<u32>>(&encoded_bset, one_depth).unwrap(),
        bset
    );
    assert_eq!(
        decode::<HashMap<u32, u32>>(&encoded_hmap, one_depth).unwrap(),
        hmap
    );
    assert_eq!(
        decode::<HashSet<u32>>(&encoded_hset, one_depth).unwrap(),
        hset
    );

    // Scratch writers inherit remaining byte and element budgets from their parent writer.
    let mut parent = RecordWriter::new(RecordLimits {
        bytes: 6,
        elements: 3,
        ..RecordLimits::default()
    });
    parent.extend(&[1, 2, 3, 4]).unwrap();
    parent.sequence(2).unwrap();
    let mut scratch = parent.scratch();
    assert!(scratch.extend(&[0, 0]).is_err());
    let mut scratch_elements = parent.scratch();
    assert!(scratch_elements.sequence(2).is_err());
    assert!(scratch_elements.sequence(1).is_ok());
}

#[test]
fn boxed_path_matches_pathbuf_wire_encoding() {
    use std::path::{Path, PathBuf};

    let limits = RecordLimits::default();
    let owned = PathBuf::from("packages/demo/src/main.omg");
    let boxed: Box<Path> = owned.clone().into_boxed_path();

    let owned_bytes = encode(&owned, limits).unwrap();
    let boxed_bytes = encode(&boxed, limits).unwrap();
    assert_eq!(owned_bytes, boxed_bytes);

    let decoded_boxed: Box<Path> = decode(&owned_bytes, limits).unwrap();
    let decoded_owned: PathBuf = decode(&boxed_bytes, limits).unwrap();
    assert_eq!(decoded_boxed, boxed);
    assert_eq!(decoded_owned, owned);
}
