// Unit tests for `TypePool` builtin seeding and deduplication, `DenseU32Table` bounds
// checks, sparse/dense index updates and rehashes, `record_storage` round-trips, and
// indexed writes after decoding.

use super::{
    CoercionEntry, CoercionKind, DenseU32Table, FieldApplicationEntry, FixedArrayExtent,
    REFERENCE_ACCESS_MUTABLE, REFERENCE_ACCESS_SHARED, TraitDefaultCall, TraitMethodId, TypeId,
    TypeKind, TypePool, TypeRefusal, TypeRefusalKind, TypedSideTable, TypedSideTableCounts,
};
use source_text::{SourceId, SourceSpan, Span};

#[test]
fn type_pool_preseeds_canonical_builtins_and_deduplicates_structured_types() {
    let mut pool = TypePool::new();
    assert_eq!(pool.len(), TypeId::UNTYPED_FLOAT.raw() as usize);
    assert_eq!(pool.kind(TypeId::UNIT), Some(TypeKind::Unit));
    assert_eq!(pool.kind(TypeId::BOOL), Some(TypeKind::Bool));
    assert_eq!(pool.kind(TypeId::NEVER), Some(TypeKind::Never));
    assert_eq!(pool.kind(TypeId::STR), Some(TypeKind::Str));
    assert_eq!(pool.kind(TypeId::U8), Some(TypeKind::Int));
    assert_eq!(pool.kind(TypeId::I64), Some(TypeKind::Int));
    assert_eq!(pool.kind(TypeId::ADDRESS), Some(TypeKind::Int));
    assert_ne!(TypeId::ADDRESS, TypeId::U64);
    assert_eq!(pool.kind(TypeId::F64), Some(TypeKind::Float));
    assert_eq!(pool.kind(TypeId::UNTYPED_INT), Some(TypeKind::UntypedInt));
    assert_eq!(
        pool.kind(TypeId::UNTYPED_FLOAT),
        Some(TypeKind::UntypedFloat)
    );

    assert!(pool.is_integer(TypeId::U32));
    assert!(pool.is_integer(TypeId::UNTYPED_INT));
    assert!(pool.is_float(TypeId::F64));
    assert!(pool.is_numeric(TypeId::UNTYPED_FLOAT));
    assert!(!pool.is_numeric(TypeId::BOOL));

    // Reference and slice deduplication.
    let shared_u32 = pool.intern_reference(TypeId::U32, REFERENCE_ACCESS_SHARED);
    let shared_u32_again = pool.intern_reference(TypeId::U32, REFERENCE_ACCESS_SHARED);
    let mutable_u32 = pool.intern_reference(TypeId::U32, REFERENCE_ACCESS_MUTABLE);
    assert_eq!(shared_u32, shared_u32_again);
    assert_ne!(shared_u32, mutable_u32);

    let nested_reference = pool.intern_reference(shared_u32, REFERENCE_ACCESS_SHARED);
    assert_eq!(pool.peel_references(nested_reference), TypeId::U32);

    let slice_u8 = pool.intern_slice(TypeId::U8);
    assert_eq!(pool.intern_slice(TypeId::U8), slice_u8);

    // Array extent interning and fail-closed Missing rejection.
    assert_eq!(
        pool.intern_array(TypeId::U8, FixedArrayExtent::Missing),
        None
    );
    let array_four = pool
        .intern_array(TypeId::U8, FixedArrayExtent::Literal(4))
        .expect("literal extent should intern");
    let array_four_again = pool
        .intern_array(TypeId::U8, FixedArrayExtent::Literal(4))
        .expect("duplicate literal extent should reuse id");
    assert_eq!(array_four, array_four_again);
    assert_eq!(pool.array_extent(array_four), FixedArrayExtent::Literal(4));
    assert_eq!(pool.array_extent(TypeId::U8), FixedArrayExtent::Missing);

    // Tuple, generic instance, and machine signature structural deduplication.
    let tuple_first = pool.intern_tuple(&[TypeId::U32, TypeId::BOOL]);
    let arguments_len_after_first = pool.arguments.len();
    let tuple_duplicate = pool.intern_tuple(&[TypeId::U32, TypeId::BOOL]);
    assert_eq!(tuple_first, tuple_duplicate);
    assert_eq!(pool.arguments.len(), arguments_len_after_first);

    let generic_first = pool.intern_generic_instance(42, &[TypeId::U64.raw(), TypeId::BOOL.raw()]);
    let arguments_len_after_generic = pool.arguments.len();
    let generic_duplicate =
        pool.intern_generic_instance(42, &[TypeId::U64.raw(), TypeId::BOOL.raw()]);
    assert_eq!(generic_first, generic_duplicate);
    assert_eq!(pool.arguments.len(), arguments_len_after_generic);

    let machine_first = pool.intern_machine(&[TypeId::U32, TypeId::BOOL], TypeId::I64);
    let arguments_len_after_machine = pool.arguments.len();
    let machine_duplicate = pool.intern_machine(&[TypeId::U32, TypeId::BOOL], TypeId::I64);
    assert_eq!(machine_first, machine_duplicate);
    assert_eq!(pool.arguments.len(), arguments_len_after_machine);

    // Const u64 static argument roundtrip.
    let const_value = 0x0123_4567_89ab_cdef_u64;
    let const_type = pool.intern_const_u64(const_value);
    assert_eq!(pool.const_u64_value(const_type), Some(const_value));
    assert_eq!(pool.const_u64_value(TypeId::U64), None);

    // Type compatibility and unification.
    assert!(pool.types_compatible(TypeId::U32, TypeId::UNTYPED_INT));
    assert!(pool.types_compatible(TypeId::F64, TypeId::UNTYPED_FLOAT));
    assert!(pool.types_compatible(TypeId::BOOL, TypeId::NEVER));
    assert!(!pool.types_compatible(TypeId::BOOL, TypeId::U32));
    assert_eq!(
        pool.unify_types(TypeId::UNTYPED_INT, TypeId::I32),
        Some(TypeId::I32)
    );
    assert_eq!(
        pool.unify_types(TypeId::NEVER, TypeId::STR),
        Some(TypeId::STR)
    );
    assert_eq!(pool.unify_types(TypeId::BOOL, TypeId::U32), None);
}

#[test]
fn explicit_boolean_widths_survive_type_pool_roundtrip() {
    let mut pool = TypePool::new();
    assert_eq!(pool.intern_boolean(0), None);
    assert_eq!(pool.row(TypeId::BOOL).unwrap().boolean_width(), None);
    assert_eq!(pool.scalar_name(TypeId::BOOL), None);
    assert_eq!(pool.row(TypeId::U8).unwrap().boolean_width(), None);
    let widths = [1, 8, 1 << 32, (1 << 32) + 8, u64::MAX];
    let ids = widths.map(|width| pool.intern_boolean(width).unwrap());
    assert_eq!(
        pool.len(),
        TypeId::UNTYPED_FLOAT.raw() as usize + widths.len()
    );
    let limits = record_storage::RecordLimits::default();
    let bytes = record_storage::encode(&pool, limits).unwrap();
    let mut decoded: TypePool = record_storage::decode(&bytes, limits).unwrap();
    for (width, id) in widths.into_iter().zip(ids) {
        assert_eq!(decoded.intern_boolean(width), Some(id));
        assert_eq!(decoded.row(id).unwrap().boolean_width(), Some(width));
        assert_eq!(decoded.scalar_name(id), Some(format!("bool{width}")));
        assert!(!decoded.is_numeric(id));
    }
}

#[test]
fn dense_slot_tables_presize_roundtrip_and_reject_out_of_bounds_slots() {
    let counts = TypedSideTableCounts {
        expression_count: 5,
        type_reference_count: 3,
        item_count: 2,
        statement_count: 4,
        symbol_count: 6,
    };
    let mut table = TypedSideTable::from_counts(counts);
    assert!(table.is_ok());
    assert_eq!(table.expr_types.len(), 5);
    assert_eq!(table.type_ref_types.len(), 3);
    assert_eq!(table.item_types.len(), 2);
    assert_eq!(table.local_types.len(), 4);
    assert_eq!(table.symbol_types.len(), 6);
    assert_eq!(table.sym_storage_usage.len(), 6);
    assert_eq!(table.expr_meaning_kinds.len(), 5);
    assert_eq!(table.expr_result_routes.len(), 5);

    // All slots start at 0 = NONE.
    assert_eq!(TypeId::new(TypeId::NONE), None);
    assert_eq!(DenseU32Table::NONE, 0);
    for slot in 0..5 {
        assert_eq!(table.expression_type(slot), None);
    }

    assert!(table.bind_expression_type(0, TypeId::U32));
    assert!(table.bind_expression_type(4, TypeId::BOOL));
    assert!(!table.bind_expression_type(5, TypeId::U32));
    assert_eq!(table.expression_type(0), Some(TypeId::U32));
    assert_eq!(table.expression_type(1), None);
    assert_eq!(table.expression_type(4), Some(TypeId::BOOL));
    assert_eq!(table.expression_type(5), None);

    assert!(table.bind_type_reference_type(2, TypeId::STR));
    assert!(!table.bind_type_reference_type(3, TypeId::STR));
    assert_eq!(table.type_reference_type(2), Some(TypeId::STR));

    assert!(table.bind_item_type(1, TypeId::UNIT));
    assert!(!table.bind_item_type(2, TypeId::UNIT));
    assert_eq!(table.item_type(1), Some(TypeId::UNIT));

    assert!(table.bind_local_type(3, TypeId::I64));
    assert!(!table.bind_local_type(4, TypeId::I64));
    assert_eq!(table.local_type(3), Some(TypeId::I64));

    assert!(table.bind_symbol_type(5, TypeId::F32));
    assert!(!table.bind_symbol_type(6, TypeId::F32));
    assert_eq!(table.symbol_type(5), Some(TypeId::F32));
}

#[test]
fn sparse_sorted_tables_support_out_of_order_inserts_updates_and_binary_search() {
    let mut table = TypedSideTable::default();
    let generic_receiver = table
        .type_pool
        .intern_generic_instance(10, &[TypeId::U32.raw()]);

    // Coercions inserted out of order and updated in place.
    let late_coercion = CoercionEntry {
        expression_slot: 12,
        kind: CoercionKind::ArrayToSlice,
        source_type: TypeId::U8,
        target_type: TypeId::STR,
    };
    let early_coercion = CoercionEntry {
        expression_slot: 2,
        kind: CoercionKind::UntypedIntMaterialize,
        source_type: TypeId::UNTYPED_INT,
        target_type: TypeId::U64,
    };
    let middle_coercion = CoercionEntry {
        expression_slot: 7,
        kind: CoercionKind::MutableToSharedReference,
        source_type: TypeId::U32,
        target_type: TypeId::U32,
    };
    let updated_middle = CoercionEntry {
        expression_slot: 7,
        kind: CoercionKind::NeverToExpected,
        source_type: TypeId::NEVER,
        target_type: TypeId::BOOL,
    };

    table.record_coercion(late_coercion);
    table.record_coercion(early_coercion);
    table.record_coercion(middle_coercion);
    table.record_coercion(updated_middle);

    assert_eq!(table.coercions.len(), 3);
    assert_eq!(table.coercion_for_expression(2), Some(early_coercion));
    assert_eq!(table.coercion_for_expression(7), Some(updated_middle));
    assert_eq!(table.coercion_for_expression(12), Some(late_coercion));
    assert_eq!(table.coercion_for_expression(9), None);

    // Member fields inserted out of order.
    table.record_member_field(9, 44);
    table.record_member_field(1, 21);
    table.record_member_field(9, 45);
    assert_eq!(table.member_fields.len(), 2);
    assert_eq!(table.member_field_for_expression(1), Some(21));
    assert_eq!(table.member_field_for_expression(9), Some(45));
    assert_eq!(table.member_field_for_expression(3), None);

    // Call targets inserted out of order.
    table.record_call_target(20, 100);
    table.record_call_target(4, 99);
    assert_eq!(table.call_target_for_expression(4), Some(99));
    assert_eq!(table.call_target_for_expression(20), Some(100));
    assert_eq!(table.call_target_for_expression(5), None);

    // Instantiated field applications keyed by (receiver_type, field_symbol).
    let second_field = FieldApplicationEntry {
        receiver_type: generic_receiver,
        field_symbol: 18,
        field_type: TypeId::BOOL,
    };
    let first_field = FieldApplicationEntry {
        receiver_type: generic_receiver,
        field_symbol: 5,
        field_type: TypeId::U32,
    };
    table.record_field_application(second_field);
    table.record_field_application(first_field);
    assert_eq!(
        table.applied_field_type(generic_receiver, 5),
        Some(TypeId::U32)
    );
    assert_eq!(
        table.applied_field_type(generic_receiver, 18),
        Some(TypeId::BOOL)
    );
    assert_eq!(table.applied_field_type(generic_receiver, 9), None);
}

#[test]
fn type_refusals_and_record_storage_roundtrip() {
    let mut table = TypedSideTable::from_counts(TypedSideTableCounts {
        expression_count: 2,
        type_reference_count: 1,
        item_count: 1,
        statement_count: 1,
        symbol_count: 2,
    });
    assert!(table.is_ok());
    assert!(table.refusals().is_empty());

    assert!(table.bind_expression_type(0, TypeId::U32));
    table.record_coercion(CoercionEntry {
        expression_slot: 0,
        kind: CoercionKind::UntypedIntMaterialize,
        source_type: TypeId::UNTYPED_INT,
        target_type: TypeId::U32,
    });

    let refusal = TypeRefusal {
        kind: TypeRefusalKind::TypeMismatch,
        span: SourceSpan::new(SourceId(12), Span::new(8, 24)),
        expected_type: Some(TypeId::BOOL),
        found_type: Some(TypeId::U32),
    };
    table.record_refusal(refusal);
    assert!(!table.is_ok());
    assert_eq!(table.refusals(), &[refusal]);

    table.record_decimal(1, &numeric_literals::FloatLiteral::parse("0.125").unwrap());
    let limits = record_storage::RecordLimits::default();
    let encoded = record_storage::encode(&table, limits).expect("side table should encode");
    let decoded: TypedSideTable =
        record_storage::decode(&encoded, limits).expect("side table should decode");
    assert_eq!(decoded, table);
    assert_eq!(
        decoded.coercion_for_expression(0),
        table.coercion_for_expression(0)
    );
}

#[test]
fn sparse_flat_indices_handle_rehashes_updates_decode_and_recording() {
    let mut table = TypedSideTable::default();
    let receiver_a = table
        .type_pool
        .intern_generic_instance(11, &[TypeId::U32.raw()]);
    let receiver_b = table
        .type_pool
        .intern_generic_instance(12, &[TypeId::U64.raw()]);

    // Insert out-of-order across multiple power-of-two rehashes for all four sparse tables.
    for step in (0..96u32).rev() {
        let slot = step * 7 + 3;
        table.record_coercion(CoercionEntry {
            expression_slot: slot,
            kind: CoercionKind::UntypedIntMaterialize,
            source_type: TypeId::UNTYPED_INT,
            target_type: if step % 2 == 0 {
                TypeId::U32
            } else {
                TypeId::I64
            },
        });
        table.record_member_field(slot, 100 + step);
        table.record_call_target(slot, 1000 + step);
        let receiver = if step % 2 == 0 {
            receiver_a
        } else {
            receiver_b
        };
        table.record_field_application(FieldApplicationEntry {
            receiver_type: receiver,
            field_symbol: 200 + step,
            field_type: if step % 3 == 0 {
                TypeId::BOOL
            } else {
                TypeId::U64
            },
        });
    }

    assert_eq!(table.coercions.len(), 96);
    assert_eq!(table.member_fields.len(), 96);
    assert_eq!(table.call_targets.len(), 96);
    assert_eq!(table.field_applications.len(), 96);

    // Update existing keys in place without growing entry counts.
    let updated_coercion = CoercionEntry {
        expression_slot: 42 * 7 + 3,
        kind: CoercionKind::NeverToExpected,
        source_type: TypeId::NEVER,
        target_type: TypeId::STR,
    };
    table.record_coercion(updated_coercion);
    table.record_member_field(42 * 7 + 3, 999);
    table.record_call_target(42 * 7 + 3, 8888);
    table.record_field_application(FieldApplicationEntry {
        receiver_type: receiver_a,
        field_symbol: 242,
        field_type: TypeId::STR,
    });
    assert_eq!(table.coercions.len(), 96);
    assert_eq!(table.member_fields.len(), 96);
    assert_eq!(table.call_targets.len(), 96);
    assert_eq!(table.field_applications.len(), 96);

    for step in 0..96u32 {
        let slot = step * 7 + 3;
        if step == 42 {
            assert_eq!(table.coercion_for_expression(slot), Some(updated_coercion));
            assert_eq!(table.member_field_for_expression(slot), Some(999));
            assert_eq!(table.call_target_for_expression(slot), Some(8888));
            assert_eq!(table.applied_field_type(receiver_a, 242), Some(TypeId::STR));
        } else {
            assert_eq!(
                table
                    .coercion_for_expression(slot)
                    .map(|coercion| coercion.target_type),
                Some(if step % 2 == 0 {
                    TypeId::U32
                } else {
                    TypeId::I64
                })
            );
            assert_eq!(table.member_field_for_expression(slot), Some(100 + step));
            assert_eq!(table.call_target_for_expression(slot), Some(1000 + step));
            let receiver = if step % 2 == 0 {
                receiver_a
            } else {
                receiver_b
            };
            assert_eq!(
                table.applied_field_type(receiver, 200 + step),
                Some(if step % 3 == 0 {
                    TypeId::BOOL
                } else {
                    TypeId::U64
                })
            );
        }
    }
    assert_eq!(table.coercion_for_expression(999_999), None);
    assert_eq!(table.member_field_for_expression(999_999), None);
    assert_eq!(table.call_target_for_expression(999_999), None);
    assert_eq!(table.applied_field_type(receiver_a, 999_999), None);

    let method = TraitMethodId {
        trait_symbol: 7,
        signature_index: 3,
    };
    let default_call = TraitDefaultCall {
        expression_slot: 17,
        conformance_symbol: 1,
        trait_application: receiver_a,
        signature_index: 3,
        member_index: 5,
    };
    table.record_trait_method(17, method);
    table.record_trait_default_call(default_call);
    table.record_applied_call_argument(17, 2, receiver_b);

    let limits = record_storage::RecordLimits::default();
    let encoded = record_storage::encode(&table, limits).expect("side table should encode");
    let mut decoded: TypedSideTable =
        record_storage::decode(&encoded, limits).expect("side table should decode");
    assert_eq!(decoded, table);
    assert_eq!(
        decoded.coercion_for_expression(42 * 7 + 3),
        Some(updated_coercion)
    );
    assert_eq!(record_storage::encode(&decoded, limits).unwrap(), encoded);
    assert_eq!(decoded.trait_method(17), Some(method));
    assert_eq!(decoded.trait_default_call(17), Some(&default_call));
    assert_eq!(decoded.applied_call_argument(17, 2), Some(receiver_b));
    assert_eq!(decoded.member_field_for_expression(42 * 7 + 3), Some(999));
    assert_eq!(decoded.call_target_for_expression(42 * 7 + 3), Some(8888));
    assert_eq!(
        decoded.applied_field_type(receiver_a, 242),
        Some(TypeId::STR)
    );

    decoded.record_field_application(FieldApplicationEntry {
        receiver_type: receiver_b,
        field_symbol: 777,
        field_type: TypeId::F64,
    });
    assert_eq!(
        decoded.applied_field_type(receiver_b, 777),
        Some(TypeId::F64)
    );
    decoded.record_field_application(FieldApplicationEntry {
        receiver_type: receiver_b,
        field_symbol: 778,
        field_type: TypeId::F32,
    });
    assert_eq!(
        decoded.applied_field_type(receiver_b, 777),
        Some(TypeId::F64)
    );
    assert_eq!(
        decoded.applied_field_type(receiver_b, 778),
        Some(TypeId::F32)
    );
    assert_eq!(
        decoded.applied_field_type(receiver_a, 242),
        Some(TypeId::STR)
    );
}
