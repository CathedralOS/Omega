// Unit tests verifying that physical-model, constraint-catalog, and
// target-environment identities are deterministic and sensitive to every field.

use super::{
    CatalogMutation, ModelMutation, instruction_key, miniature_catalog, miniature_model,
    validated_miniature_model,
};
use crate::identities;
use crate::{
    RegisterClassId, RegisterConstraintFamily, RegisterConstraintId, RegisterConstraintKey,
    RegisterOperandAccess, RegisterReservationProfile, RegisterUnitId, RegisterUnitKind,
    RegisterViewId, RegisterWriteSemantics, ReservationReason,
    TargetRegisterEnvironmentConstraintKeys, target_register_environment_identity,
    validate_physical_register_model, validate_register_constraint_catalog,
    validate_register_reservation_profile,
};
use target::Architecture;

#[test]
fn physical_identity_is_deterministic_and_binds_every_declaration_family() {
    let baseline = validated_miniature_model().identity();
    assert_eq!(baseline, validated_miniature_model().identity());

    let mutations: Vec<ModelMutation> = vec![
        Box::new(|model| model.architecture = Architecture::Aarch64),
        Box::new(|model| model.units.swap(0, 1)),
        Box::new(|model| model.units[0].id = RegisterUnitId(9)),
        Box::new(|model| model.units[0].name = format!("{}.changed", model.units[0].name).into()),
        Box::new(|model| model.units[0].bits = 128),
        Box::new(|model| model.units[0].kind = RegisterUnitKind::Flags),
        Box::new(|model| model.views.swap(0, 1)),
        Box::new(|model| model.views[0].id = RegisterViewId(9)),
        Box::new(|model| model.views[0].name = format!("{}.changed", model.views[0].name).into()),
        Box::new(|model| model.views[0].class = RegisterClassId(1)),
        Box::new(|model| model.views[0].units.push(RegisterUnitId(1))),
        Box::new(|model| model.views[0].write_units.push(RegisterUnitId(1))),
        Box::new(|model| model.views[0].bits = 32),
        Box::new(|model| {
            model.views[0].write_semantics = RegisterWriteSemantics::InstructionDefined
        }),
        Box::new(|model| model.views[0].allocatable = false),
        Box::new(|model| model.classes.swap(0, 1)),
        Box::new(|model| model.classes[0].id = RegisterClassId(9)),
        Box::new(|model| {
            model.classes[0].name = format!("{}.changed", model.classes[0].name).into()
        }),
        Box::new(|model| model.classes[0].views.push(RegisterViewId(1))),
        Box::new(|model| {
            model.conventions[0].name = format!("{}.changed", model.conventions[0].name).into()
        }),
        Box::new(|model| model.conventions[0].argument_views.push(RegisterViewId(1))),
        Box::new(|model| model.conventions[0].result_views.push(RegisterViewId(1))),
        Box::new(|model| model.conventions[0].caller_saved.clear()),
        Box::new(|model| model.conventions[0].callee_saved.clear()),
        Box::new(|model| model.conventions[0].fixed.push(RegisterUnitId(0))),
        Box::new(|model| model.conventions[0].stack_alignment = 32),
        Box::new(|model| model.conventions[0].red_zone_bytes = 64),
        Box::new(|model| model.reservations.swap(0, 1)),
        Box::new(|model| {
            model.reservations[0].name = format!("{}.changed", model.reservations[0].name).into()
        }),
        Box::new(|model| model.reservations[0].reason = ReservationReason::FramePointer),
        Box::new(|model| model.reservations[0].units.push(RegisterUnitId(1))),
    ];
    for mutate in mutations {
        let mut model = miniature_model();
        mutate(&mut model);
        let identity = identities::physical_register_model_identity(&model);
        assert_ne!(identity, baseline);
    }
}

#[test]
fn catalog_identity_binds_physical_identity_and_every_constraint_family() {
    let model = validated_miniature_model();
    let baseline = validate_register_constraint_catalog(miniature_catalog(), &model)
        .unwrap()
        .identity();
    assert_eq!(
        baseline,
        validate_register_constraint_catalog(miniature_catalog(), &model)
            .unwrap()
            .identity()
    );

    let mut changed_physical = miniature_model();
    changed_physical.units[0].name = format!("{}.changed", changed_physical.units[0].name).into();
    let changed_physical = validate_physical_register_model(changed_physical).unwrap();
    assert_ne!(
        baseline,
        validate_register_constraint_catalog(miniature_catalog(), &changed_physical)
            .unwrap()
            .identity()
    );

    let mutations: Vec<CatalogMutation> = vec![
        Box::new(|catalog| catalog.architecture = Architecture::Aarch64),
        Box::new(|catalog| catalog.required[0].family = RegisterConstraintFamily::Return),
        Box::new(|catalog| {
            catalog.required[0].variant += 1;
            catalog.constraints[0].key.variant += 1;
        }),
        Box::new(|catalog| catalog.constraints[0].id = RegisterConstraintId(9)),
        Box::new(|catalog| catalog.constraints[0].key.family = RegisterConstraintFamily::Return),
        Box::new(|catalog| catalog.constraints[0].key.variant += 1),
        Box::new(|catalog| catalog.constraints[0].operands.swap(0, 1)),
        Box::new(|catalog| catalog.constraints[0].operands[0].operand = 9),
        Box::new(|catalog| {
            catalog.constraints[0].operands[0].access = RegisterOperandAccess::UseDef
        }),
        Box::new(|catalog| catalog.constraints[0].operands[0].class = RegisterClassId(1)),
        Box::new(|catalog| catalog.constraints[0].operands[0].fixed_view = Some(RegisterViewId(0))),
        Box::new(|catalog| catalog.constraints[0].operands[1].fixed_view = None),
        Box::new(|catalog| catalog.constraints[0].operands[1].tied_to = None),
        Box::new(|catalog| catalog.constraints[0].operands[1].early_clobber = false),
        Box::new(|catalog| catalog.constraints[0].implicit_uses.clear()),
        Box::new(|catalog| catalog.constraints[0].implicit_defs.push(RegisterUnitId(0))),
        Box::new(|catalog| catalog.constraints[0].clobbers.clear()),
    ];
    for mutate in mutations {
        let mut catalog = miniature_catalog();
        mutate(&mut catalog);
        let identity = identities::register_constraint_catalog_identity(model.identity(), &catalog);
        assert_ne!(identity, baseline);
    }
}

#[test]
fn environment_identity_binds_target_components_and_named_selected_keys() {
    let target = target::NativeTarget::linux_x64();
    let physical = validated_miniature_model();
    let constraints = validate_register_constraint_catalog(miniature_catalog(), &physical).unwrap();
    let reservations = validate_register_reservation_profile(
        RegisterReservationProfile {
            name: "test.policy".into(),
            active_overlays: vec!["test.reserve-r0".into()],
        },
        target,
        &physical,
    )
    .unwrap();
    let keys = TargetRegisterEnvironmentConstraintKeys {
        port_write: None,
        system_register_read: None,
        system_register_write: None,
        global_descriptor_table: None,
        fx_state_save: None,
        fx_state_restore: None,
        privilege_interrupt_return: None,
        privilege_interrupt_return_full_context: None,
        privilege_system_return: None,
        privilege_system_return_full_context: None,
        task_register_activate: None,
        task_register_read: None,
        installed_interrupt_cpu_check: None,
        installed_interrupt_task_commit: None,
        installed_interrupt_table_publication: None,
        code_segment_reload: None,
        data_segment_reload: None,
        segment_selector_read: None,
        control_register_read: None,
        control_register_write: None,
        port_register_read: None,
        port_register_write: None,
        model_specific_read: None,
        model_specific_write: None,
        processor_halt: None,
        swap_gs_base: None,
        cpu_feature_probe: None,
        time_stamp_counter_read: None,
        software_interrupt: None,
        interrupt_control: None,
        prefetch_read: None,
        cpu_pause: None,
        cpu_nop: None,
        memory_fence: None,
        atomic_fence: None,
        access_read: None,
        access_write: None,
        atomic_load: None,
        atomic_store: None,
        atomic_update: None,
        atomic_compare_exchange: None,
        atomic_compare_exchange_once: None,
        atomic_compare_exchange_wide: None,
        atomic_bitwise_update: None,
        crash: instruction_key(780),
        privileged_crash: None,
        call_aggregate: Vec::new(),
        return_aggregate: Vec::new(),
        load64: Some(instruction_key(30)),
        load_packed: Some(instruction_key(36)),
        store_packed: Some(instruction_key(37)),
        load8: None,
        load16: None,
        load32: None,
        load8_indexed: None,
        scaled_indexed_load: None,
        packed_add_i16x8: None,
        packed_sub_i16x8: None,
        packed_shuffle_i16x8: None,
        packed_shuffle_general_i16x8: None,
        packed_shift_right_i16x8: None,
        packed_widen_u8x8_to_i16x8: None,
        packed_narrow_i16x8_to_u8x8_saturating: None,
        packed_load_i16x4_zero_extend: None,
        packed_widen_u8x4_to_i16x8: None,
        packed_narrow_i16x8_to_u8x4_saturating: None,
        packed_load_128: None,
        packed_store_128: None,
        packed_load_64_zero_extend: None,
        packed_store_64: None,
        packed_load_32_zero_extend: None,
        packed_store_32: None,
        packed_materialize_zero: None,
        packed_from_gpr64_zero_extend: None,
        packed_broadcast_gpr: None,
        packed_to_gpr64: None,
        packed_high_to_gpr64: None,
        packed_movemask_u8x16_reg: None,
        packed_movemask_u8x32_reg: None,
        count_ones_u64: None,
        count_ones_u32: None,
        packed_movemask_u32x4_reg: None,
        packed_movemask_u64x2_reg: None,
        float64_to_vector128: None,
        vector128_to_float64: None,
        materialize_scalar_float_immediate: None,
        packed_from_gpr64_pair: None,
        packed_add_i16x8_reg: None,
        packed_sub_i16x8_reg: None,
        packed_shift_right_i16x8_reg: None,
        packed_shuffle_i16x8_reg: None,
        packed_widen_u8x8_to_i16x8_reg: None,
        packed_widen_high_u8x16_to_i16x8_reg: None,
        packed_narrow_i16x8_to_u8x8_saturating_reg: None,
        packed_add_u8x16: None,
        packed_min_i16x8: None,
        packed_cmpgt_i16x8: None,
        packed_bit_and_i16x8: None,
        packed_bit_andnot_i16x8: None,
        packed_abs_i16x8: None,
        packed_sqrt_f32x4: None,
        packed_sqrt_f64x2: None,
        packed_convert_i32x4_to_f32x4: None,
        packed_convert_f32x4_to_i32x4_saturating: None,
        packed_shift_left_i16x8: None,
        packed_shift_right_logical_i16x8: None,
        packed_shift_left_u64x2: None,
        packed_shift_right_logical_u64x2: None,
        packed_add_u8x16_reg: None,
        packed_min_i16x8_reg: None,
        packed_cmpgt_i16x8_reg: None,
        packed_bit_and_i16x8_reg: None,
        packed_bit_andnot_i16x8_reg: None,
        packed_abs_i16x8_reg: None,
        packed_sqrt_f32x4_reg: None,
        packed_sqrt_f64x2_reg: None,
        packed_convert_i32x4_to_f32x4_reg: None,
        packed_convert_f16x4_f32x4_reg: None,
        packed_convert_f32x4_to_i32x4_saturating_reg: None,
        packed_shift_left_i16x8_reg: None,
        packed_shift_right_logical_i16x8_reg: None,
        packed_shift_left_u64x2_reg: None,
        packed_shift_right_logical_u64x2_reg: None,
        packed_add_u32x4: None,
        packed_udot_u8x16_to_u32x4: None,
        packed_bit_xor_u64x2: None,
        packed_clmul_step_u64x2: None,
        packed_aes_encrypt_round: None,
        packed_aes_encrypt_last_round: None,
        packed_aes_decrypt_round: None,
        packed_aes_decrypt_last_round: None,
        packed_sha256_message1: None,
        packed_sha256_message2: None,
        packed_sha256_rounds2: None,
        packed_add_f32x4: None,
        packed_add_f32x16: None,
        packed_sub_f32x4: None,
        packed_mul_f32x4: None,
        packed_mul_f32x16: None,
        packed_fma_f32x4: None,
        packed_usdot_add_u8_i8x64_to_i32x16: None,
        packed_fma_f32x16: None,
        packed_abs_diff_i16x8: None,
        packed_mul_i16x8: None,
        packed_tbl_u8x16: None,
        packed_align_right_bytes_u8x16: None,
        packed_shuffle_u32x4: None,
        packed_bit_or_u8x16: None,
        packed_mul_i32x4: None,
        packed_shift_right_i32x4: None,
        packed_widen_i16x4_to_i32x4: None,
        packed_narrow_i32x4_to_i16x4_saturating: None,
        packed_sub_i32x4: None,
        packed_pack_i32x4_pair_to_i16x8_saturating: None,
        packed_deinterleave3_u8x16: None,
        packed_interleave3_u8x16: None,
        packed_concat_u8x8: None,
        packed_deinterleave4_u8x16: None,
        packed_narrow_pair_i16x8_to_u8x16_saturating: None,
        packed_interleave4_u8x16: None,
        packed_interleave4_u8x8: None,
        packed_widen_dup_u8x4_to_i16x8: None,
        packed_rounding_shift_right_i32x4: None,
        packed_widen_low_i16x8_to_i32x4: None,
        packed_widen_high_i16x8_to_i32x4: None,
        packed_cmpeq_u8x16: None,
        packed_cmpgt_i8x16: None,
        packed_bit_and_u8x16: None,
        packed_movemask_u8x16: None,
        packed_movemask_u32x4: None,
        packed_movemask_u64x2: None,
        packed_shift_left_u32x4: None,
        packed_shift_right_logical_u32x4: None,
        packed_bit_and_u32x4: None,
        packed_bit_andnot_u32x4: None,
        packed_bit_xor_u32x4: None,
        packed_bit_or_u32x4: None,
        packed_sub_u8x16: None,
        packed_min_u8x16: None,
        packed_max_u8x16: None,
        packed_cmpeq_u32x4: None,
        packed_cmpgt_i32x4: None,
        packed_div_f32x4: None,
        packed_add_f64x2: None,
        packed_sub_f64x2: None,
        packed_mul_f64x2: None,
        packed_div_f64x2: None,
        packed_min_f32x4: None,
        packed_max_f32x4: None,
        packed_min_f64x2: None,
        packed_max_f64x2: None,
        packed_neg_f32x4: None,
        packed_bit_select_f32x4: None,
        packed_cmpeq_f32x4: None,
        packed_cmplt_f32x4: None,
        packed_cmple_f32x4: None,
        packed_cmpeq_f64x2: None,
        packed_cmplt_f64x2: None,
        packed_cmple_f64x2: None,
        packed_fma_f64x2: None,
        packed_table_lookup_2_u8x16: None,
        packed_abs_i8x16: None,
        packed_abs_i32x4: None,
        packed_shift_left_bytes_u8x16: None,
        packed_shift_right_bytes_u8x16: None,
        packed_mul_high_i16x8: None,
        packed_mul_high_round_scale_i16x8: None,
        packed_add_u64x2: None,
        packed_sub_u64x2: None,
        packed_max_i16x8: None,
        packed_cmpeq_i16x8: None,
        packed_saturating_add_u8x16: None,
        packed_saturating_sub_u8x16: None,
        packed_saturating_add_i8x16: None,
        packed_saturating_sub_i8x16: None,
        packed_saturating_add_i16x8: None,
        packed_saturating_sub_i16x8: None,
        packed_saturating_add_u16x8: None,
        packed_saturating_sub_u16x8: None,
        packed_min_i8x16: None,
        packed_max_i8x16: None,
        packed_min_u16x8: None,
        packed_max_u16x8: None,
        packed_min_i32x4: None,
        packed_max_i32x4: None,
        packed_min_u32x4: None,
        packed_max_u32x4: None,
        packed_avg_u8x16: None,
        packed_avg_u16x8: None,
        packed_mul_high_u16x8: None,
        packed_mul_add_words_to_i32x4: None,
        packed_cmpeq_u64x2: None,
        packed_cmpgt_i64x2: None,
        packed_add_u32x4_reg: None,
        packed_udot_u8x16_to_u32x4_reg: None,
        packed_bit_xor_u64x2_reg: None,
        packed_clmul_step_u64x2_reg: None,
        packed_clmul_product_u64x2_reg: None,
        packed_unary_round_reg: None,
        packed_binary_round_reg: None,
        packed_ternary_round_reg: None,
        packed_clmul_xor_u64x2_reg: None,
        packed_add_f32x4_reg: None,
        scalar_float_binary_reg: None,
        scalar_float_unary_reg: None,
        scalar_float_compare_reg: None,
        scalar_float_compare_flags: None,
        select_i64: None,
        conditional_compare_i64: None,
        conditional_compare_i64_immediate: None,
        branch_if_zero: None,
        load8_frame: None,
        load16_frame: None,
        load32_frame: None,
        load64_frame: None,
        store8_frame: None,
        store16_frame: None,
        store32_frame: None,
        packed_load_256_frame: None,
        packed_load_512_frame: None,
        packed_load_128_frame: None,
        packed_store_256_frame: None,
        packed_store_512_frame: None,
        packed_store_128_frame: None,
        packed_load_128_frame_pair: None,
        packed_store_128_frame_pair: None,
        packed_dot_add_u8x16_to_u32x4: None,
        packed_dot_add_u8x16_to_u32x4_reg: None,
        packed_usdot_add_u8_i8x16_to_i32x4: None,
        packed_usdot_add_u8_i8x16_to_i32x4_reg: None,
        load_float64_frame: None,
        store_float64_frame: None,
        packed_load32_indexed: None,
        packed_load64_zero_extend_indexed: None,
        packed_store32_indexed: None,
        packed_store64_indexed: None,
        load64_pair: None,
        store64_pair: None,
        packed_load128_pair: None,
        packed_store128_pair: None,
        packed_store_128_streaming: None,
        multiply_i64_immediate: None,
        multiply_add_i64: None,
        vzeroupper: None,
        packed_load_512: None,
        packed_load_256: None,
        packed_store_512: None,
        packed_store_256: None,
        packed_load_256_indexed: None,
        packed_store_256_indexed: None,
        packed_materialize_zero_256: None,
        packed_materialize_zero_512: None,
        packed_copy_512_reg: None,
        packed_insert_high_256_of_512_reg: None,
        packed_extract_256_of_512_reg: None,
        packed_widen_u8x32_to_i16x32_reg: None,
        packed_copy_256_reg: None,
        packed_splat_f32x8_reg: None,
        packed_add_f32x8_reg: None,
        packed_sub_f32x8_reg: None,
        packed_mul_f32x8_reg: None,
        packed_fma_f32x8_reg: None,
        packed_sdot_add_i8x32_to_i32x8_reg: None,
        packed_usdot_add_u8_i8x32_to_i32x8_reg: None,
        packed_avx_vnni_dot_add_u8_i8x32_reg: None,
        packed_convert_f16x8_to_f32x8_reg: None,
        packed_convert_f32x8_to_f16x8_reg: None,
        packed_hsum_f32x8_to_f32_reg: None,
        packed_binary_256_clobber_ymm0_3_reg: None,
        packed_unary_256_clobber_ymm0_3_reg: None,
        packed_insert_high_128_of_256_reg: None,
        packed_sub_f32x4_reg: None,
        packed_mul_f32x4_reg: None,
        packed_fma_f32x4_reg: None,
        packed_mul_add_i16x8_reg: None,
        packed_widen_mul_add_i16x4_to_i32x4_reg: None,
        packed_widen_mul_add_high_u8x16_to_u16x8_reg: None,
        packed_abs_diff_i16x8_reg: None,
        packed_difference_reg: None,
        packed_widen_mul_i16x4_to_i32x4_reg: None,
        packed_widen_mul_high_u8x16_to_u16x8_reg: None,
        packed_bit_select_i16x8_reg: None,
        packed_mul_i16x8_reg: None,
        packed_tbl_u8x16_reg: None,
        packed_sanitize_tbl_indices_u8x16_reg: None,
        packed_tbl_u8x16_raw_reg: None,
        packed_align_right_bytes_u8x16_reg: None,
        packed_shuffle_u32x4_reg: None,
        packed_bit_or_u8x16_reg: None,
        packed_mul_i32x4_reg: None,
        packed_shift_right_i32x4_reg: None,
        packed_widen_i16x4_to_i32x4_reg: None,
        packed_narrow_i32x4_to_i16x4_saturating_reg: None,
        packed_narrow_i32x4_to_i16x4_wrapping_reg: None,
        packed_sub_i32x4_reg: None,
        packed_pack_i32x4_pair_to_i16x8_saturating_reg: None,
        packed_rounding_shift_right_narrow_i32x4_pair_to_i16x8_reg: None,
        packed_narrow_pair_i16x8_to_u8x16_saturating_reg: None,
        packed_widen_dup_u8x4_to_i16x8_reg: None,
        packed_rounding_shift_right_i32x4_reg: None,
        packed_widen_low_i16x8_to_i32x4_reg: None,
        packed_widen_high_i16x8_to_i32x4_reg: None,
        packed_cmpeq_u8x16_reg: None,
        packed_cmpgt_i8x16_reg: None,
        packed_bit_and_u8x16_reg: None,
        packed_shift_left_u32x4_reg: None,
        packed_shift_right_logical_u32x4_reg: None,
        packed_bit_and_u32x4_reg: None,
        packed_bit_andnot_u32x4_reg: None,
        packed_bit_xor_u32x4_reg: None,
        packed_bit_or_u32x4_reg: None,
        packed_sub_u8x16_reg: None,
        packed_min_u8x16_reg: None,
        packed_max_u8x16_reg: None,
        packed_cmpeq_u32x4_reg: None,
        packed_cmpgt_i32x4_reg: None,
        packed_div_f32x4_reg: None,
        packed_add_f64x2_reg: None,
        packed_sub_f64x2_reg: None,
        packed_mul_f64x2_reg: None,
        packed_div_f64x2_reg: None,
        packed_min_f32x4_reg: None,
        packed_max_f32x4_reg: None,
        packed_min_f64x2_reg: None,
        packed_max_f64x2_reg: None,
        packed_neg_f32x4_reg: None,
        packed_bit_select_f32x4_reg: None,
        packed_cmpeq_f32x4_reg: None,
        packed_cmplt_f32x4_reg: None,
        packed_cmple_f32x4_reg: None,
        packed_cmpeq_f64x2_reg: None,
        packed_cmplt_f64x2_reg: None,
        packed_cmple_f64x2_reg: None,
        packed_fma_f64x2_reg: None,
        packed_table_lookup_2_u8x16_reg: None,
        packed_abs_i8x16_reg: None,
        packed_abs_i32x4_reg: None,
        packed_shift_left_bytes_u8x16_reg: None,
        packed_shift_right_bytes_u8x16_reg: None,
        packed_mul_high_i16x8_reg: None,
        packed_mul_high_round_scale_i16x8_reg: None,
        packed_mul_high_round_scale_i16x16_reg: None,
        packed_add_u64x2_reg: None,
        packed_sub_u64x2_reg: None,
        packed_max_i16x8_reg: None,
        packed_cmpeq_i16x8_reg: None,
        packed_saturating_add_u8x16_reg: None,
        packed_saturating_sub_u8x16_reg: None,
        packed_saturating_add_i8x16_reg: None,
        packed_saturating_sub_i8x16_reg: None,
        packed_saturating_add_i16x8_reg: None,
        packed_saturating_sub_i16x8_reg: None,
        packed_saturating_add_u16x8_reg: None,
        packed_saturating_sub_u16x8_reg: None,
        packed_min_i8x16_reg: None,
        packed_max_i8x16_reg: None,
        packed_min_u16x8_reg: None,
        packed_max_u16x8_reg: None,
        packed_min_i32x4_reg: None,
        packed_max_i32x4_reg: None,
        packed_min_u32x4_reg: None,
        packed_max_u32x4_reg: None,
        packed_avg_u8x16_reg: None,
        packed_avg_u16x8_reg: None,
        packed_mul_high_u16x8_reg: None,
        packed_mul_add_words_to_i32x4_reg: None,
        packed_cmpeq_u64x2_reg: None,
        packed_cmpgt_i64x2_reg: None,
        packed_copy_128_reg: None,
        packed_reduce_int_reg: None,
        packed_shift_lanes_i16x8_reg: None,
        packed_binary_128_tied_left_reg: None,
        packed_extract_128_of_256_reg: None,
        packed_concat_u8x8_reg: None,
        packed_shuffle_general_i16x8_reg: None,
        packed_deinterleave3_u8x16_mem_to_regs: None,
        packed_interleave3_u8x16_regs_to_mem: None,
        packed_deinterleave4_u8x16_mem_to_regs: None,
        packed_interleave4_u8x16_regs_to_mem: None,
        packed_interleave4_u8x8_regs_to_mem: None,
        streaming_copy: None,
        copy_bytes: None,
        vector_copy_bytes: None,
        scan_byte_sequence: None,
        load_encoded_scalar: None,
        store_encoded_scalar: None,
        compare_byte_sequences: None,
        zero_bytes: None,
        vector_zero_bytes: None,
        store: Some(instruction_key(34)),
        load_indexed: None,
        store_indexed: None,
        compare_mem_i64: None,
        compare_mem_i64_immediate: None,
        add_mem_i64: None,
        address_offset: Some(instruction_key(35)),
        store64: Some(instruction_key(31)),
        frame_address: Some(instruction_key(32)),
        byte_literal_image_address: None,
        hosted_write_byte_i32: None,
        save_floating_control: None,
        restore_floating_control: None,
        hosted_exit_process_i32: None,
        call_unit: vec![RegisterConstraintKey::call(2)],
        call_unit_mixed: Vec::new(),
        call_scalar: vec![RegisterConstraintKey::call(3)],
        call_normalized_foreign: vec![RegisterConstraintKey::call(3000)],
        materialize_i64: instruction_key(1),
        materialize_boolean: instruction_key(732),
        copy_i64: instruction_key(5),
        copy_float64: None,
        extend_integer_word: instruction_key(848),
        float32_to_bits: None,
        float64_to_bits: None,
        bits_to_float32: None,
        bits_to_float64: None,
        ieee_float_arithmetic: None,
        ieee_float_directed_binary: None,
        ieee_float_directed_ternary: None,
        ieee_float_directed_unary: None,
        ieee_float_unary: None,
        ieee_float_conversion_control: None,
        ieee_float_ternary: None,
        add_i64: instruction_key(6),
        add_i64_immediate: instruction_key(7),
        subtract_i64: instruction_key(8),
        multiply_i64: instruction_key(46),
        saturating_subtract_unsigned: instruction_key(8),
        saturating_add_u64: instruction_key(8),
        divide_u64: instruction_key(8),
        remainder_u64: instruction_key(48),
        remainder_i64: instruction_key(38),
        divide_i64: instruction_key(49),
        shift_i64: instruction_key(50),
        saturating_add_clamped: instruction_key(40),
        saturating_subtract_clamped: instruction_key(41),
        saturating_divide_signed: instruction_key(42),
        saturating_multiply_clamped: instruction_key(53),
        saturating_multiply_u64: instruction_key(54),
        trapping_binary: instruction_key(57),
        trapping_fixed_pair: instruction_key(58),
        trapping_shift: instruction_key(59),
        trapping_convert: instruction_key(60),
        float_result_trapping: None,
        float_result_saturating: None,
        subtract_i64_immediate: instruction_key(9),
        compare_i64_zero: instruction_key(2),
        compare_i64: instruction_key(20),
        compare_i64_immediate: instruction_key(24),
        conditional_branch: instruction_key(3),
        jump: instruction_key(22),
        return_float: Vec::new(),
        return_i64: instruction_key(4),
        return_unit: instruction_key(5),
    };
    let identity =
        target_register_environment_identity(target, &physical, &constraints, &reservations, &keys);
    assert_eq!(
        identity,
        target_register_environment_identity(target, &physical, &constraints, &reservations, &keys,)
    );

    let identity_with = |mutate: &dyn Fn(&mut TargetRegisterEnvironmentConstraintKeys)| {
        let mut changed = keys.clone();
        mutate(&mut changed);
        target_register_environment_identity(
            target,
            &physical,
            &constraints,
            &reservations,
            &changed,
        )
    };

    let policy_identities: Vec<_> = [None, Some(instruction_key(65)), Some(instruction_key(66))]
        .into_iter()
        .flat_map(|trapping| {
            [None, Some(instruction_key(65)), Some(instruction_key(66))]
                .into_iter()
                .map(move |saturating| (trapping, saturating))
        })
        .map(|(trapping, saturating)| {
            identity_with(&|row| {
                row.float_result_trapping = trapping;
                row.float_result_saturating = saturating;
            })
        })
        .collect();
    for (position, identity) in policy_identities.iter().enumerate() {
        assert!(!policy_identities[..position].contains(identity));
    }

    let mut directed_identities = Vec::with_capacity(27);
    let choices = [None, Some(instruction_key(785)), Some(instruction_key(792))];
    for unary in choices {
        for binary in choices {
            for ternary in choices {
                let identity = identity_with(&|row| {
                    row.ieee_float_directed_unary = unary;
                    row.ieee_float_directed_binary = binary;
                    row.ieee_float_directed_ternary = ternary;
                });
                assert!(!directed_identities.contains(&identity));
                directed_identities.push(identity);
            }
        }
    }

    for descriptor in [false, true] {
        let identities =
            [None, Some(instruction_key(810)), Some(instruction_key(906))].map(|key| {
                identity_with(&|row| {
                    if descriptor {
                        row.global_descriptor_table = key;
                    } else {
                        row.atomic_compare_exchange_once = key;
                    }
                })
            });
        for (position, identity) in identities.iter().enumerate() {
            assert!(!identities[..position].contains(identity));
        }
    }

    for changed_target in [
        target::NativeTarget {
            architecture: Architecture::Aarch64,
            ..target
        },
        target::NativeTarget {
            object_format: target::ObjectFormat::Coff,
            ..target
        },
        target::NativeTarget {
            pointer_size: 4,
            ..target
        },
        target::NativeTarget {
            pointer_alignment: 4,
            ..target
        },
    ] {
        assert_ne!(
            identity,
            target_register_environment_identity(
                changed_target,
                &physical,
                &constraints,
                &reservations,
                &keys,
            )
        );
    }

    for changed in [
        identity_with(&|row| row.atomic_load = Some(instruction_key(781))),
        identity_with(&|row| row.atomic_store = Some(instruction_key(782))),
        identity_with(&|row| row.atomic_update = Some(instruction_key(783))),
        identity_with(&|row| row.atomic_compare_exchange = Some(instruction_key(784))),
        identity_with(&|row| row.atomic_bitwise_update = Some(instruction_key(785))),
        identity_with(&|row| row.crash = instruction_key(781)),
        identity_with(&|row| row.load_packed = None),
        identity_with(&|row| row.store_packed = None),
        identity_with(&|row| row.load_packed = Some(instruction_key(38))),
        identity_with(&|row| row.store_packed = Some(instruction_key(38))),
        identity_with(&|row| {
            row.load_packed = keys.store_packed;
            row.store_packed = keys.load_packed;
        }),
        identity_with(&|row| row.store = None),
        identity_with(&|row| row.address_offset = None),
        identity_with(&|row| row.call_unit = Vec::new()),
        identity_with(&|row| row.load64 = None),
        identity_with(&|row| row.store64 = None),
        identity_with(&|row| row.frame_address = None),
        identity_with(&|row| {
            row.load64 = keys.store64;
            row.store64 = keys.load64;
        }),
        identity_with(&|row| row.call_scalar = Vec::new()),
        identity_with(&|row| row.call_aggregate = vec![instruction_key(30)]),
        identity_with(&|row| row.call_normalized_foreign = Vec::new()),
        identity_with(&|row| row.call_normalized_foreign = vec![instruction_key(30)]),
        identity_with(&|row| row.return_aggregate = vec![instruction_key(31)]),
        identity_with(&|row| row.materialize_i64 = instruction_key(11)),
        identity_with(&|row| {
            row.copy_i64 = instruction_key(15);
            row.ieee_float_conversion_control = Some(instruction_key(788));
        }),
        identity_with(&|row| row.add_i64 = instruction_key(16)),
        identity_with(&|row| row.extend_integer_word = keys.copy_i64),
        identity_with(&|row| row.add_i64_immediate = instruction_key(17)),
        identity_with(&|row| row.subtract_i64 = instruction_key(18)),
        identity_with(&|row| row.multiply_i64 = instruction_key(47)),
        identity_with(&|row| row.saturating_subtract_unsigned = instruction_key(18)),
        identity_with(&|row| row.saturating_add_u64 = instruction_key(18)),
        identity_with(&|row| row.divide_u64 = instruction_key(18)),
        identity_with(&|row| row.remainder_u64 = instruction_key(50)),
        identity_with(&|row| row.remainder_i64 = instruction_key(39)),
        identity_with(&|row| row.divide_i64 = instruction_key(51)),
        identity_with(&|row| row.shift_i64 = instruction_key(52)),
        identity_with(&|row| row.saturating_add_clamped = instruction_key(43)),
        identity_with(&|row| row.saturating_subtract_clamped = instruction_key(44)),
        identity_with(&|row| row.saturating_divide_signed = instruction_key(45)),
        identity_with(&|row| row.saturating_multiply_clamped = instruction_key(55)),
        identity_with(&|row| row.saturating_multiply_u64 = instruction_key(56)),
        identity_with(&|row| row.trapping_binary = instruction_key(61)),
        identity_with(&|row| row.trapping_fixed_pair = instruction_key(62)),
        identity_with(&|row| row.trapping_shift = instruction_key(63)),
        identity_with(&|row| row.trapping_convert = instruction_key(64)),
        identity_with(&|row| row.float_result_trapping = Some(instruction_key(65))),
        identity_with(&|row| row.float_result_saturating = Some(instruction_key(65))),
        identity_with(&|row| row.float_result_trapping = Some(instruction_key(66))),
        identity_with(&|row| row.float_result_saturating = Some(instruction_key(66))),
        identity_with(&|row| row.subtract_i64_immediate = instruction_key(19)),
        identity_with(&|row| row.compare_i64_zero = instruction_key(12)),
        identity_with(&|row| row.compare_i64 = instruction_key(21)),
        identity_with(&|row| {
            row.conditional_branch = instruction_key(13);
            row.jump = instruction_key(23);
        }),
        identity_with(&|row| row.return_i64 = instruction_key(14)),
        identity_with(&|row| row.return_unit = instruction_key(15)),
    ] {
        assert_ne!(identity, changed);
    }
}
