// Support test module for `side_table`: exercises `PreparedSideTable` 1-based
// sentinel invariants, constant pools, specialization deduplication, dense
// per-spec slices, closed calls, provider bindings, and fail-closed refusals.

use numeric_literals::{EvaluatedConstant, FloatFormat};

use super::{
    ConstEvalState, ConstValueId, DenseSliceRange, NONE_SENTINEL, PrepareRefusal,
    PrepareRefusalKind, PreparedCallTarget, PreparedConstValue, PreparedSideTable,
    ProviderBindingEntry, ProviderBindingKind, SpecId, hash_specialization_key,
};

#[test]
fn ids_and_slice_ranges_preserve_one_based_sentinel_invariants() {
    assert_eq!(SpecId::NONE, NONE_SENTINEL);
    assert_eq!(SpecId::new(SpecId::NONE), None);
    let first_spec = SpecId::from_zero_based(0);
    assert_eq!(first_spec.raw(), 1);
    assert_eq!(first_spec.zero_based_index(), 0);
    assert_eq!(SpecId::new(5).map(SpecId::zero_based_index), Some(4));

    assert_eq!(ConstValueId::NONE, NONE_SENTINEL);
    assert_eq!(ConstValueId::new(ConstValueId::NONE), None);
    let first_const = ConstValueId::from_zero_based(0);
    assert_eq!(first_const.raw(), 1);
    assert_eq!(first_const.zero_based_index(), 0);

    let range = DenseSliceRange::new(10, 4);
    assert!(!range.is_empty());
    assert_eq!(range.as_usize_range(), 10..14);
    assert_eq!(range.backing_index(0), Some(10));
    assert_eq!(range.backing_index(3), Some(13));
    assert_eq!(range.backing_index(4), None);
    assert!(DenseSliceRange::EMPTY.is_empty());
}

#[test]
fn constant_tables_support_out_of_order_inserts_updates_and_evaluated_pool() {
    let mut table = PreparedSideTable::new();
    assert!(table.is_ok());

    let uint_id = table.push_const_value(PreparedConstValue::Uint(42));
    let int_id = table.push_const_value(PreparedConstValue::Int(-17));
    let bool_id = table.push_const_value(PreparedConstValue::Bool(true));
    let case_id = table.push_const_value(PreparedConstValue::NullaryCase { symbol_id: 99 });
    let encoded_id = table.push_evaluated_constant(EvaluatedConstant::from("u64:1024".to_owned()));
    let nan_id =
        table.push_evaluated_constant(EvaluatedConstant::UndeterminedNaN(FloatFormat::F64));

    assert_eq!(
        table.const_value(uint_id),
        Some(PreparedConstValue::Uint(42))
    );
    assert_eq!(
        table.const_value(int_id),
        Some(PreparedConstValue::Int(-17))
    );
    assert_eq!(
        table.const_value(bool_id),
        Some(PreparedConstValue::Bool(true))
    );
    assert_eq!(
        table.const_value(case_id),
        Some(PreparedConstValue::NullaryCase { symbol_id: 99 })
    );
    assert_eq!(
        table
            .evaluated_constant(encoded_id)
            .and_then(EvaluatedConstant::encoding),
        Some("u64:1024")
    );
    assert_eq!(
        table.evaluated_constant(nan_id),
        Some(&EvaluatedConstant::UndeterminedNaN(FloatFormat::F64))
    );
    assert_eq!(table.evaluated_constant(uint_id), None);

    // Reject NONE_SENTINEL symbol IDs.
    assert!(!table.record_symbol_const(NONE_SENTINEL, uint_id));
    assert_eq!(table.symbol_const_id(NONE_SENTINEL), None);

    // Out-of-order symbol constants stay sorted and support in-place updates.
    assert!(table.record_symbol_const(30, int_id));
    assert!(table.record_symbol_const(10, uint_id));
    assert!(table.record_symbol_const(20, bool_id));
    assert!(table.record_symbol_const(20, case_id));
    assert_eq!(table.symbol_consts.len(), 3);
    assert_eq!(table.symbol_const_id(10), Some(uint_id));
    assert_eq!(
        table.symbol_const_value(20),
        Some(PreparedConstValue::NullaryCase { symbol_id: 99 })
    );
    assert_eq!(table.symbol_const_id(30), Some(int_id));
    assert_eq!(table.symbol_const_id(15), None);

    // Out-of-order expression constants stay sorted.
    table.record_expression_const(500, bool_id);
    table.record_expression_const(12, uint_id);
    table.record_expression_const(250, encoded_id);
    table.record_expression_const(12, int_id);
    assert_eq!(table.expression_consts.len(), 3);
    assert_eq!(
        table.expression_const_value(12),
        Some(PreparedConstValue::Int(-17))
    );
    assert_eq!(table.expression_const_id(250), Some(encoded_id));
    assert_eq!(table.expression_const_id(500), Some(bool_id));
    assert_eq!(table.expression_const_id(99), None);

    // Constant evaluation cycle tracking states.
    assert!(!table.set_const_eval_state(NONE_SENTINEL, ConstEvalState::InProgress));
    assert_eq!(
        table.const_eval_state(NONE_SENTINEL),
        ConstEvalState::Unvisited
    );
    assert_eq!(table.const_eval_state(10), ConstEvalState::Unvisited);
    assert!(table.set_const_eval_state(30, ConstEvalState::Evaluated));
    assert!(table.set_const_eval_state(10, ConstEvalState::InProgress));
    assert_eq!(table.const_eval_state(10), ConstEvalState::InProgress);
    assert!(table.set_const_eval_state(10, ConstEvalState::Evaluated));
    assert_eq!(table.const_eval_state(10), ConstEvalState::Evaluated);
    assert_eq!(table.const_eval_state(30), ConstEvalState::Evaluated);
}

#[test]
fn specializations_deduplicate_and_allocate_contiguous_per_spec_dense_slices() {
    let mut table = PreparedSideTable::with_capacity(4, 8, 16);

    // Reject NONE_SENTINEL declaration symbol ID.
    assert_eq!(
        table.register_specialization(NONE_SENTINEL, 0, false, &[7], 100, 4),
        None
    );

    // Register two generic specializations of the same template declaration `decl = 42`
    // sharing frozen body expression slots [100..104), plus one monomorphic declaration.
    let spec_u32 = table
        .register_specialization(42, 3, false, &[7], 100, 4)
        .expect("valid specialization");
    let spec_u64 = table
        .register_specialization(42, 3, false, &[8], 100, 4)
        .expect("valid specialization");
    let spec_mono = table
        .register_monomorphic_specialization(55, 4, true, 200, 2)
        .expect("valid monomorphic specialization");

    assert_ne!(spec_u32, spec_u64);
    assert_eq!(table.specialization_count(), 3);
    assert_eq!(table.metrics.generic_specializations_count, 2);

    // Deduplicating an identical (DeclId, TypeArgs) returns the existing SpecId
    // without growing backing slices or double-counting metrics.
    let duplicate = table
        .register_specialization(42, 3, false, &[7], 100, 4)
        .expect("deduplicated specialization");
    assert_eq!(duplicate, spec_u32);
    assert_eq!(table.specialization_count(), 3);
    assert_eq!(table.metrics.generic_specializations_count, 2);

    assert_eq!(table.find_specialization(42, &[7]), Some(spec_u32));
    assert_eq!(table.find_specialization(42, &[8]), Some(spec_u64));
    assert_eq!(table.find_specialization(42, &[7, 8]), None);
    assert_eq!(table.find_monomorphic_specialization(55), Some(spec_mono));
    assert_eq!(table.specialization_type_args(spec_u32), &[7]);
    assert_eq!(table.specialization_type_args(spec_u64), &[8]);
    assert_eq!(table.specialization_type_args(spec_mono), &[]);
    assert_eq!(
        table.specialization(spec_u32).unwrap().key_hash,
        hash_specialization_key(42, &[7])
    );

    // Backing buffers are flat contiguous allocations of total length 4 + 4 + 2 = 10.
    assert_eq!(table.spec_expr_types.len(), 10);
    assert_eq!(table.spec_expr_symbols.len(), 10);
    assert_eq!(table.spec_expr_coercions.len(), 10);
    assert_eq!(table.spec_expr_consts.len(), 10);

    // Global-to-local expression slot translation for shared template body [100..104).
    assert_eq!(table.local_expression_index(spec_u32, 99), None);
    assert_eq!(table.local_expression_index(spec_u32, 100), Some(0));
    assert_eq!(table.local_expression_index(spec_u32, 103), Some(3));
    assert_eq!(table.local_expression_index(spec_u32, 104), None);

    // Populate independent per-specialization facts for the exact same local_expression_index.
    let const_u32 = table.push_const_value(PreparedConstValue::Uint(4));
    let const_u64 = table.push_const_value(PreparedConstValue::Uint(8));

    assert!(table.set_specialized_type(spec_u32, 1, 7));
    assert!(table.set_specialized_type(spec_u64, 1, 8));
    assert!(table.set_specialized_symbol(spec_u32, 2, 301));
    assert!(table.set_specialized_symbol(spec_u64, 2, 302));
    assert!(table.set_specialized_coercion(spec_u32, 0, 11));
    assert!(table.set_specialized_const(spec_u32, 3, const_u32));
    assert!(table.set_specialized_const(spec_u64, 3, const_u64));

    // Out-of-bounds local expression indices and invalid SpecIds fail closed.
    assert!(!table.set_specialized_type(spec_u32, 4, 9));
    assert!(!table.set_specialized_symbol(SpecId::from_zero_based(99), 0, 1));
    assert_eq!(table.specialized_type(spec_u32, 0), None);
    assert_eq!(table.specialized_type(spec_u32, 1), Some(7));
    assert_eq!(table.specialized_type(spec_u64, 1), Some(8));
    assert_eq!(table.specialized_symbol(spec_u32, 2), Some(301));
    assert_eq!(table.specialized_symbol(spec_u64, 2), Some(302));
    assert_eq!(table.specialized_coercion(spec_u32, 0), Some(11));
    assert_eq!(table.specialized_coercion(spec_u64, 0), None);
    assert_eq!(
        table.specialized_const_value(spec_u32, 3),
        Some(PreparedConstValue::Uint(4))
    );
    assert_eq!(
        table.specialized_const_value(spec_u64, 3),
        Some(PreparedConstValue::Uint(8))
    );

    assert_eq!(table.specialized_types_slice(spec_u32), &[0, 7, 0, 0]);
    assert_eq!(table.specialized_types_slice(spec_u64), &[0, 8, 0, 0]);
    assert_eq!(table.specialized_symbols_slice(spec_u32), &[0, 0, 301, 0]);
    assert_eq!(table.specialized_coercions_slice(spec_u32), &[11, 0, 0, 0]);
    assert_eq!(
        table.specialized_consts_slice(spec_u32),
        &[0, 0, 0, const_u32.raw()]
    );
}

#[test]
fn closed_calls_and_provider_bindings_support_sorted_binary_search() {
    let mut table = PreparedSideTable::new();
    let spec_first = table
        .register_monomorphic_specialization(10, 0, false, 0, 6)
        .unwrap();
    let spec_second = table
        .register_specialization(20, 1, false, &[7], 6, 4)
        .unwrap();

    let target_machine = PreparedCallTarget::Machine {
        spec_id: spec_second,
    };
    let target_boundary = PreparedCallTarget::Boundary { application_id: 3 };
    let target_provider = PreparedCallTarget::Provider { binding_index: 1 };

    // Out-of-order closed calls stay sorted by (caller_spec, local_expression_index).
    assert!(table.record_closed_call(spec_second, 2, target_boundary));
    assert!(table.record_closed_call(spec_first, 5, target_machine));
    assert!(table.record_closed_call(spec_first, 1, target_provider));
    // Updating an existing slot does not double-count call_sites_bound_count.
    let updated_target = PreparedCallTarget::Selection { request_id: 9 };
    assert!(table.record_closed_call(spec_first, 1, updated_target));
    assert_eq!(table.closed_calls.len(), 3);
    assert_eq!(table.metrics.call_sites_bound_count, 3);

    // Out-of-range local expression index or unknown SpecId is rejected.
    assert!(!table.record_closed_call(spec_second, 4, target_boundary));
    assert!(!table.record_closed_call(SpecId::from_zero_based(99), 0, target_boundary));

    assert_eq!(
        table.closed_call_target(spec_first, 1),
        Some(updated_target)
    );
    assert_eq!(
        table.closed_call_target(spec_first, 5),
        Some(target_machine)
    );
    assert_eq!(
        table.closed_call_target(spec_second, 2),
        Some(target_boundary)
    );
    assert_eq!(table.closed_call_target(spec_first, 3), None);

    // Provider bindings stay sorted by (requirement_symbol_id, specialization).
    let binding_spec = ProviderBindingEntry {
        requirement_symbol_id: 70,
        specialization: Some(spec_second),
        provider_symbol_id: 702,
        kind: ProviderBindingKind::ExternMachine,
        binding_slot: 2,
    };
    let binding_global = ProviderBindingEntry {
        requirement_symbol_id: 70,
        specialization: None,
        provider_symbol_id: 701,
        kind: ProviderBindingKind::Capability,
        binding_slot: 1,
    };
    let binding_other = ProviderBindingEntry {
        requirement_symbol_id: 40,
        specialization: None,
        provider_symbol_id: 401,
        kind: ProviderBindingKind::HostService,
        binding_slot: 0,
    };

    assert!(!table.record_provider_binding(ProviderBindingEntry {
        requirement_symbol_id: NONE_SENTINEL,
        ..binding_global
    }));
    assert!(table.record_provider_binding(binding_spec));
    assert!(table.record_provider_binding(binding_other));
    assert!(table.record_provider_binding(binding_global));
    assert_eq!(table.provider_bindings.len(), 3);
    assert_eq!(table.metrics.provider_bindings_count, 3);

    assert_eq!(table.provider_binding(40, None), Some(binding_other));
    assert_eq!(table.provider_binding(70, None), Some(binding_global));
    assert_eq!(
        table.provider_binding(70, Some(spec_second)),
        Some(binding_spec)
    );
    assert_eq!(table.provider_binding(70, Some(spec_first)), None);
    assert_eq!(
        table.provider_bindings_for_requirement(70),
        &[binding_global, binding_spec]
    );
    assert!(table.provider_bindings_for_requirement(999).is_empty());
}

#[test]
fn prepare_refusals_transition_side_table_out_of_ok_state() {
    let mut table = PreparedSideTable::new();
    assert!(table.is_ok());
    assert!(table.refusals().is_empty());

    let refusal = PrepareRefusal {
        kind: PrepareRefusalKind::ConstCycle,
        span_start: 120,
        span_end: 138,
        related_symbol_id: 42,
        specialization: Some(SpecId::from_zero_based(0)),
    };
    table.record_refusal(refusal);
    assert!(!table.is_ok());
    assert_eq!(table.refusals(), &[refusal]);
}

#[test]
#[should_panic(expected = "missing evaluated constant ID")]
fn missing_reverse_id_cannot_alias_the_first_constant() {
    let mut table = PreparedSideTable::new();
    table.push_const_value(PreparedConstValue::Uint(42));
    let receipt = EvaluatedConstant::from("string:rich".to_owned());
    table.push_evaluated_constant(receipt.clone());
    table.evaluated_constants_index.const_ids.clear();
    table.push_evaluated_constant(receipt);
}

#[test]
fn specialization_lookup_survives_body_release() {
    let mut table = PreparedSideTable::new();
    let id = table
        .register_specialization(7, 1, false, &[3], 0, 0)
        .unwrap();
    table.release_body_tables();
    assert_eq!(table.find_specialization(7, &[3]), Some(id));
}

#[test]
fn missing_indexes_do_not_expose_unindexed_rows() {
    let mut table = PreparedSideTable::new();
    let id = table.push_const_value(PreparedConstValue::Uint(42));
    assert!(table.record_symbol_const(7, id));
    let spec = table
        .register_monomorphic_specialization(7, 1, false, 0, 1)
        .unwrap();
    assert!(table.record_closed_call(spec, 0, PreparedCallTarget::Machine { spec_id: spec }));
    table.symbol_consts_index = Default::default();
    table.spec_lookup_index = Default::default();
    table.closed_call_index = Default::default();
    assert_eq!(table.symbol_const_id(7), None);
    assert_eq!(table.find_monomorphic_specialization(7), None);
    assert_eq!(table.closed_call_target(spec, 0), None);
}
