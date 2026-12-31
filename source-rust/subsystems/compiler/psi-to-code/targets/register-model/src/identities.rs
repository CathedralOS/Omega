// Domain-separated 32-byte SHA-256 identity digests over validated physical register
// models, constraint catalogs, reservation profiles, and complete target environments.

use target::{Architecture, NativeTarget, ObjectFormat};

use crate::{
    PhysicalRegisterModel, PreparedRegisterConstraintCatalog, PreservationConvention,
    RegisterConstraintCatalog, RegisterInstructionConstraint, RegisterReservationProfile,
    RegisterUnitId, RegisterUnitKind, RegisterWriteSemantics, ValidatedPhysicalRegisterModel,
    ValidatedRegisterReservationProfile, encode_constraint_key,
};

pub(crate) const IDENTITY_WIDTH: usize = 32;

pub(crate) fn domain_digest(domain: &[u8], canonical: &[u8]) -> [u8; IDENTITY_WIDTH] {
    let mut digest = crate::digest_encoder::DomainDigestEncoder::new(domain);
    digest.raw(
        &u64::try_from(canonical.len())
            .expect("canonical register identity input length fits u64")
            .to_le_bytes(),
    );
    digest.raw(canonical);
    digest.finish()
}

macro_rules! identity {
    ($name:ident, $domain:literal) => {
        #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub struct $name([u8; $crate::identities::IDENTITY_WIDTH]);

        impl $name {
            pub(crate) fn from_canonical_bytes(canonical: &[u8]) -> Self {
                Self($crate::identities::domain_digest($domain, canonical))
            }

            pub const fn from_bytes(bytes: [u8; $crate::identities::IDENTITY_WIDTH]) -> Self {
                Self(bytes)
            }

            pub const fn bytes(self) -> [u8; $crate::identities::IDENTITY_WIDTH] {
                self.0
            }
        }
    };
}

pub(crate) use identity;

// @Volatile: domain tags and canonical byte layouts below must stay in sync with any
// stored or compared identities; changing field order or adding fields to
// `target_register_environment_identity` requires bumping the domain version tag.
identity!(
    PhysicalRegisterModelIdentity,
    b"omega.physical-register-model-identity.v1\0"
);
identity!(
    RegisterConstraintCatalogIdentity,
    b"omega.register-constraint-catalog-identity.v1\0"
);
identity!(
    RegisterReservationProfileIdentity,
    b"omega.register-reservation-profile-identity.v1\0"
);
identity!(
    TargetRegisterEnvironmentIdentity,
    b"omega.target-register-environment-identity.v32\0"
);

pub(crate) fn physical_register_model_identity(
    model: &PhysicalRegisterModel,
) -> PhysicalRegisterModelIdentity {
    let estimated = 64
        + model.units.len() * 24
        + model.views.len() * 48
        + model.classes.len() * 32
        + model.conventions.len() * 96
        + model.reservations.len() * 32;
    let mut bytes = Vec::with_capacity(estimated);
    architecture(&mut bytes, model.architecture);
    length(&mut bytes, model.units.len());
    for unit in &model.units {
        u16_value(&mut bytes, unit.id.0);
        string(&mut bytes, &unit.name);
        u16_value(&mut bytes, unit.bits);
        byte(&mut bytes, unit_kind(unit.kind));
    }
    length(&mut bytes, model.views.len());
    for view in &model.views {
        u16_value(&mut bytes, view.id.0);
        string(&mut bytes, &view.name);
        u16_value(&mut bytes, view.class.0);
        unit_ids(&mut bytes, &view.units);
        unit_ids(&mut bytes, &view.write_units);
        u16_value(&mut bytes, view.bits);
        byte(&mut bytes, write_semantics_tag(view.write_semantics));
        boolean(&mut bytes, view.allocatable);
    }
    length(&mut bytes, model.classes.len());
    for class in &model.classes {
        u16_value(&mut bytes, class.id.0);
        string(&mut bytes, &class.name);
        length(&mut bytes, class.views.len());
        for view in &class.views {
            u16_value(&mut bytes, view.0);
        }
    }
    length(&mut bytes, model.conventions.len());
    for convention in &model.conventions {
        preservation_convention(&mut bytes, convention);
    }
    length(&mut bytes, model.reservations.len());
    for reservation in &model.reservations {
        string(&mut bytes, &reservation.name);
        byte(&mut bytes, reservation_reason(reservation.reason));
        unit_ids(&mut bytes, &reservation.units);
    }
    PhysicalRegisterModelIdentity::from_canonical_bytes(&bytes)
}

pub(crate) fn register_constraint_catalog_identity(
    physical: PhysicalRegisterModelIdentity,
    catalog: &RegisterConstraintCatalog,
) -> RegisterConstraintCatalogIdentity {
    let estimated = 64 + catalog.required.len() * 5 + catalog.constraints.len() * 64;
    let mut bytes = Vec::with_capacity(estimated);
    bytes.extend_from_slice(&physical.bytes());
    architecture(&mut bytes, catalog.architecture);
    length(&mut bytes, catalog.required.len());
    for key in &catalog.required {
        encode_constraint_key(&mut bytes, *key);
    }
    length(&mut bytes, catalog.constraints.len());
    for constraint in &catalog.constraints {
        instruction_constraint(&mut bytes, constraint);
    }
    RegisterConstraintCatalogIdentity::from_canonical_bytes(&bytes)
}

pub(crate) fn register_reservation_profile_identity(
    target: NativeTarget,
    physical: PhysicalRegisterModelIdentity,
    profile: &RegisterReservationProfile,
    reserved_units: &[RegisterUnitId],
) -> RegisterReservationProfileIdentity {
    let estimated =
        64 + profile.name.len() + profile.active_overlays.len() * 24 + reserved_units.len() * 2;
    let mut bytes = Vec::with_capacity(estimated);
    native_target(&mut bytes, target);
    bytes.extend_from_slice(&physical.bytes());
    string(&mut bytes, &profile.name);
    length(&mut bytes, profile.active_overlays.len());
    for overlay in &profile.active_overlays {
        string(&mut bytes, overlay);
    }
    unit_ids(&mut bytes, reserved_units);
    RegisterReservationProfileIdentity::from_canonical_bytes(&bytes)
}

pub fn infrastructure_environment_agrees(
    target: NativeTarget,
    physical: &ValidatedPhysicalRegisterModel,
    constraints: &PreparedRegisterConstraintCatalog,
    reservations: &ValidatedRegisterReservationProfile,
    selected_keys: &crate::TargetRegisterEnvironmentConstraintKeys,
    register_environment: TargetRegisterEnvironmentIdentity,
) -> bool {
    constraints.physical_identity() == physical.identity()
        && reservations.physical_identity() == physical.identity()
        && reservations.target() == target
        && target_register_environment_identity(
            target,
            physical,
            constraints,
            reservations,
            selected_keys,
        ) == register_environment
}

pub fn target_register_environment_identity(
    target: NativeTarget,
    physical: &ValidatedPhysicalRegisterModel,
    constraints: &PreparedRegisterConstraintCatalog,
    reservations: &ValidatedRegisterReservationProfile,
    selected_keys: &crate::TargetRegisterEnvironmentConstraintKeys,
) -> TargetRegisterEnvironmentIdentity {
    let mut bytes = Vec::with_capacity(4096);
    native_target(&mut bytes, target);
    bytes.extend_from_slice(&physical.identity().bytes());
    bytes.extend_from_slice(&constraints.identity().bytes());
    bytes.extend_from_slice(&reservations.identity().bytes());
    for key in [
        selected_keys.port_write,
        selected_keys.system_register_read,
        selected_keys.system_register_write,
        selected_keys.global_descriptor_table,
        selected_keys.fx_state_save,
        selected_keys.fx_state_restore,
        selected_keys.privilege_interrupt_return,
        selected_keys.privilege_interrupt_return_full_context,
        selected_keys.privilege_system_return,
        selected_keys.privilege_system_return_full_context,
        selected_keys.task_register_activate,
        selected_keys.task_register_read,
        selected_keys.installed_interrupt_cpu_check,
        selected_keys.installed_interrupt_task_commit,
        selected_keys.installed_interrupt_table_publication,
        selected_keys.code_segment_reload,
        selected_keys.data_segment_reload,
        selected_keys.segment_selector_read,
        selected_keys.control_register_read,
        selected_keys.control_register_write,
        selected_keys.port_register_read,
        selected_keys.port_register_write,
        selected_keys.model_specific_read,
        selected_keys.model_specific_write,
        selected_keys.processor_halt,
        selected_keys.swap_gs_base,
        selected_keys.cpu_feature_probe,
        selected_keys.time_stamp_counter_read,
        selected_keys.software_interrupt,
        selected_keys.privileged_crash,
        selected_keys.interrupt_control,
        selected_keys.memory_fence,
        selected_keys.atomic_fence,
        selected_keys.atomic_load,
        selected_keys.access_read,
        selected_keys.access_write,
        selected_keys.atomic_store,
        selected_keys.atomic_update,
        selected_keys.atomic_compare_exchange,
        selected_keys.atomic_compare_exchange_once,
        selected_keys.atomic_compare_exchange_wide,
        selected_keys.atomic_bitwise_update,
        selected_keys.load64,
        selected_keys.load_packed,
        selected_keys.store_packed,
        selected_keys.load8,
        selected_keys.load16,
        selected_keys.load32,
        selected_keys.load8_indexed,
        selected_keys.scaled_indexed_load,
        selected_keys.packed_add_i16x8,
        selected_keys.packed_sub_i16x8,
        selected_keys.packed_shuffle_i16x8,
        selected_keys.packed_shuffle_general_i16x8,
        selected_keys.packed_shift_right_i16x8,
        selected_keys.packed_widen_u8x8_to_i16x8,
        selected_keys.packed_narrow_i16x8_to_u8x8_saturating,
        selected_keys.packed_load_i16x4_zero_extend,
        selected_keys.packed_widen_u8x4_to_i16x8,
        selected_keys.packed_narrow_i16x8_to_u8x4_saturating,
        selected_keys.packed_load_128,
        selected_keys.packed_store_128,
        selected_keys.packed_load_64_zero_extend,
        selected_keys.packed_store_64,
        selected_keys.packed_load_32_zero_extend,
        selected_keys.packed_store_32,
        selected_keys.packed_materialize_zero,
        selected_keys.packed_from_gpr64_zero_extend,
        selected_keys.packed_broadcast_gpr,
        selected_keys.packed_to_gpr64,
        selected_keys.packed_high_to_gpr64,
        selected_keys.packed_movemask_u8x16_reg,
        selected_keys.packed_movemask_u8x32_reg,
        selected_keys.count_ones_u64,
        selected_keys.count_ones_u32,
        selected_keys.packed_movemask_u32x4_reg,
        selected_keys.packed_movemask_u64x2_reg,
        selected_keys.float64_to_vector128,
        selected_keys.vector128_to_float64,
        selected_keys.materialize_scalar_float_immediate,
        selected_keys.packed_from_gpr64_pair,
        selected_keys.packed_add_i16x8_reg,
        selected_keys.packed_sub_i16x8_reg,
        selected_keys.packed_shift_right_i16x8_reg,
        selected_keys.packed_shuffle_i16x8_reg,
        selected_keys.packed_widen_u8x8_to_i16x8_reg,
        selected_keys.packed_widen_high_u8x16_to_i16x8_reg,
        selected_keys.packed_narrow_i16x8_to_u8x8_saturating_reg,
        selected_keys.packed_add_u8x16,
        selected_keys.packed_min_i16x8,
        selected_keys.packed_cmpgt_i16x8,
        selected_keys.packed_bit_and_i16x8,
        selected_keys.packed_bit_andnot_i16x8,
        selected_keys.packed_abs_i16x8,
        selected_keys.packed_sqrt_f32x4,
        selected_keys.packed_sqrt_f64x2,
        selected_keys.packed_convert_i32x4_to_f32x4,
        selected_keys.packed_convert_f32x4_to_i32x4_saturating,
        selected_keys.packed_shift_left_i16x8,
        selected_keys.packed_shift_right_logical_i16x8,
        selected_keys.packed_shift_left_u64x2,
        selected_keys.packed_shift_right_logical_u64x2,
        selected_keys.packed_add_u32x4,
        selected_keys.packed_udot_u8x16_to_u32x4,
        selected_keys.packed_bit_xor_u64x2,
        selected_keys.packed_clmul_step_u64x2,
        selected_keys.packed_aes_encrypt_round,
        selected_keys.packed_aes_encrypt_last_round,
        selected_keys.packed_aes_decrypt_round,
        selected_keys.packed_aes_decrypt_last_round,
        selected_keys.packed_sha256_message1,
        selected_keys.packed_sha256_message2,
        selected_keys.packed_sha256_rounds2,
        selected_keys.packed_add_f32x4,
        selected_keys.packed_add_f32x16,
        selected_keys.packed_sub_f32x4,
        selected_keys.packed_mul_f32x4,
        selected_keys.packed_mul_f32x16,
        selected_keys.packed_fma_f32x4,
        selected_keys.packed_usdot_add_u8_i8x64_to_i32x16,
        selected_keys.packed_fma_f32x16,
        selected_keys.packed_abs_diff_i16x8,
        selected_keys.packed_mul_i16x8,
        selected_keys.packed_tbl_u8x16,
        selected_keys.packed_align_right_bytes_u8x16,
        selected_keys.packed_shuffle_u32x4,
        selected_keys.packed_bit_or_u8x16,
        selected_keys.packed_mul_i32x4,
        selected_keys.packed_shift_right_i32x4,
        selected_keys.packed_widen_i16x4_to_i32x4,
        selected_keys.packed_narrow_i32x4_to_i16x4_saturating,
        selected_keys.packed_sub_i32x4,
        selected_keys.packed_pack_i32x4_pair_to_i16x8_saturating,
        selected_keys.packed_deinterleave3_u8x16,
        selected_keys.packed_interleave3_u8x16,
        selected_keys.packed_concat_u8x8,
        selected_keys.packed_deinterleave4_u8x16,
        selected_keys.packed_narrow_pair_i16x8_to_u8x16_saturating,
        selected_keys.packed_interleave4_u8x16,
        selected_keys.packed_interleave4_u8x8,
        selected_keys.packed_widen_dup_u8x4_to_i16x8,
        selected_keys.packed_rounding_shift_right_i32x4,
        selected_keys.packed_widen_low_i16x8_to_i32x4,
        selected_keys.packed_widen_high_i16x8_to_i32x4,
        selected_keys.packed_cmpeq_u8x16,
        selected_keys.packed_cmpgt_i8x16,
        selected_keys.packed_bit_and_u8x16,
        selected_keys.packed_movemask_u8x16,
        selected_keys.packed_movemask_u32x4,
        selected_keys.packed_movemask_u64x2,
        selected_keys.packed_shift_left_u32x4,
        selected_keys.packed_shift_right_logical_u32x4,
        selected_keys.packed_bit_and_u32x4,
        selected_keys.packed_bit_andnot_u32x4,
        selected_keys.packed_bit_xor_u32x4,
        selected_keys.packed_bit_or_u32x4,
        selected_keys.packed_sub_u8x16,
        selected_keys.packed_min_u8x16,
        selected_keys.packed_max_u8x16,
        selected_keys.packed_cmpeq_u32x4,
        selected_keys.packed_cmpgt_i32x4,
        selected_keys.packed_div_f32x4,
        selected_keys.packed_add_f64x2,
        selected_keys.packed_sub_f64x2,
        selected_keys.packed_mul_f64x2,
        selected_keys.packed_div_f64x2,
        selected_keys.packed_min_f32x4,
        selected_keys.packed_max_f32x4,
        selected_keys.packed_min_f64x2,
        selected_keys.packed_max_f64x2,
        selected_keys.packed_neg_f32x4,
        selected_keys.packed_bit_select_f32x4,
        selected_keys.packed_cmpeq_f32x4,
        selected_keys.packed_cmplt_f32x4,
        selected_keys.packed_cmple_f32x4,
        selected_keys.packed_cmpeq_f64x2,
        selected_keys.packed_cmplt_f64x2,
        selected_keys.packed_cmple_f64x2,
        selected_keys.packed_fma_f64x2,
        selected_keys.packed_table_lookup_2_u8x16,
        selected_keys.packed_abs_i8x16,
        selected_keys.packed_abs_i32x4,
        selected_keys.packed_shift_left_bytes_u8x16,
        selected_keys.packed_shift_right_bytes_u8x16,
        selected_keys.packed_mul_high_i16x8,
        selected_keys.packed_mul_high_round_scale_i16x8,
        selected_keys.packed_add_u64x2,
        selected_keys.packed_sub_u64x2,
        selected_keys.packed_max_i16x8,
        selected_keys.packed_cmpeq_i16x8,
        selected_keys.packed_saturating_add_u8x16,
        selected_keys.packed_saturating_sub_u8x16,
        selected_keys.packed_saturating_add_i8x16,
        selected_keys.packed_saturating_sub_i8x16,
        selected_keys.packed_saturating_add_i16x8,
        selected_keys.packed_saturating_sub_i16x8,
        selected_keys.packed_saturating_add_u16x8,
        selected_keys.packed_saturating_sub_u16x8,
        selected_keys.packed_min_i8x16,
        selected_keys.packed_max_i8x16,
        selected_keys.packed_min_u16x8,
        selected_keys.packed_max_u16x8,
        selected_keys.packed_min_i32x4,
        selected_keys.packed_max_i32x4,
        selected_keys.packed_min_u32x4,
        selected_keys.packed_max_u32x4,
        selected_keys.packed_avg_u8x16,
        selected_keys.packed_avg_u16x8,
        selected_keys.packed_mul_high_u16x8,
        selected_keys.packed_mul_add_words_to_i32x4,
        selected_keys.packed_cmpeq_u64x2,
        selected_keys.packed_cmpgt_i64x2,
        selected_keys.packed_add_u8x16_reg,
        selected_keys.packed_min_i16x8_reg,
        selected_keys.packed_cmpgt_i16x8_reg,
        selected_keys.packed_bit_and_i16x8_reg,
        selected_keys.packed_bit_andnot_i16x8_reg,
        selected_keys.packed_abs_i16x8_reg,
        selected_keys.packed_sqrt_f32x4_reg,
        selected_keys.packed_sqrt_f64x2_reg,
        selected_keys.packed_convert_i32x4_to_f32x4_reg,
        selected_keys.packed_convert_f16x4_f32x4_reg,
        selected_keys.packed_convert_f32x4_to_i32x4_saturating_reg,
        selected_keys.packed_shift_left_i16x8_reg,
        selected_keys.packed_shift_right_logical_i16x8_reg,
        selected_keys.packed_shift_left_u64x2_reg,
        selected_keys.packed_shift_right_logical_u64x2_reg,
        selected_keys.packed_add_u32x4_reg,
        selected_keys.packed_udot_u8x16_to_u32x4_reg,
        selected_keys.packed_bit_xor_u64x2_reg,
        selected_keys.packed_clmul_step_u64x2_reg,
        selected_keys.packed_clmul_product_u64x2_reg,
        selected_keys.packed_unary_round_reg,
        selected_keys.packed_binary_round_reg,
        selected_keys.packed_ternary_round_reg,
        selected_keys.packed_clmul_xor_u64x2_reg,
        selected_keys.packed_add_f32x4_reg,
        selected_keys.scalar_float_binary_reg,
        selected_keys.scalar_float_unary_reg,
        selected_keys.scalar_float_compare_reg,
        selected_keys.scalar_float_compare_flags,
        selected_keys.select_i64,
        selected_keys.conditional_compare_i64,
        selected_keys.conditional_compare_i64_immediate,
        selected_keys.branch_if_zero,
        selected_keys.load8_frame,
        selected_keys.load16_frame,
        selected_keys.load32_frame,
        selected_keys.load64_frame,
        selected_keys.store8_frame,
        selected_keys.store16_frame,
        selected_keys.store32_frame,
        selected_keys.packed_load_256_frame,
        selected_keys.packed_load_512_frame,
        selected_keys.packed_load_128_frame,
        selected_keys.packed_store_256_frame,
        selected_keys.packed_store_512_frame,
        selected_keys.packed_store_128_frame,
        selected_keys.packed_load_128_frame_pair,
        selected_keys.packed_store_128_frame_pair,
        selected_keys.packed_dot_add_u8x16_to_u32x4,
        selected_keys.packed_dot_add_u8x16_to_u32x4_reg,
        selected_keys.packed_usdot_add_u8_i8x16_to_i32x4,
        selected_keys.packed_usdot_add_u8_i8x16_to_i32x4_reg,
        selected_keys.load_float64_frame,
        selected_keys.store_float64_frame,
        selected_keys.packed_load32_indexed,
        selected_keys.packed_load64_zero_extend_indexed,
        selected_keys.packed_store32_indexed,
        selected_keys.packed_store64_indexed,
        selected_keys.load64_pair,
        selected_keys.store64_pair,
        selected_keys.packed_load128_pair,
        selected_keys.packed_store128_pair,
        selected_keys.packed_store_128_streaming,
        selected_keys.multiply_i64_immediate,
        selected_keys.multiply_add_i64,
        selected_keys.vzeroupper,
        selected_keys.packed_load_512,
        selected_keys.packed_load_256,
        selected_keys.packed_store_512,
        selected_keys.packed_store_256,
        selected_keys.packed_load_256_indexed,
        selected_keys.packed_store_256_indexed,
        selected_keys.packed_materialize_zero_256,
        selected_keys.packed_materialize_zero_512,
        selected_keys.packed_copy_512_reg,
        selected_keys.packed_insert_high_256_of_512_reg,
        selected_keys.packed_extract_256_of_512_reg,
        selected_keys.packed_widen_u8x32_to_i16x32_reg,
        selected_keys.packed_copy_256_reg,
        selected_keys.packed_splat_f32x8_reg,
        selected_keys.packed_add_f32x8_reg,
        selected_keys.packed_sub_f32x8_reg,
        selected_keys.packed_mul_f32x8_reg,
        selected_keys.packed_fma_f32x8_reg,
        selected_keys.packed_sdot_add_i8x32_to_i32x8_reg,
        selected_keys.packed_usdot_add_u8_i8x32_to_i32x8_reg,
        selected_keys.packed_avx_vnni_dot_add_u8_i8x32_reg,
        selected_keys.packed_convert_f16x8_to_f32x8_reg,
        selected_keys.packed_convert_f32x8_to_f16x8_reg,
        selected_keys.packed_hsum_f32x8_to_f32_reg,
        selected_keys.packed_binary_256_clobber_ymm0_3_reg,
        selected_keys.packed_unary_256_clobber_ymm0_3_reg,
        selected_keys.packed_insert_high_128_of_256_reg,
        selected_keys.packed_sub_f32x4_reg,
        selected_keys.packed_mul_f32x4_reg,
        selected_keys.packed_fma_f32x4_reg,
        selected_keys.packed_mul_add_i16x8_reg,
        selected_keys.packed_widen_mul_add_i16x4_to_i32x4_reg,
        selected_keys.packed_widen_mul_add_high_u8x16_to_u16x8_reg,
        selected_keys.packed_abs_diff_i16x8_reg,
        selected_keys.packed_difference_reg,
        selected_keys.packed_widen_mul_i16x4_to_i32x4_reg,
        selected_keys.packed_widen_mul_high_u8x16_to_u16x8_reg,
        selected_keys.packed_bit_select_i16x8_reg,
        selected_keys.packed_mul_i16x8_reg,
        selected_keys.packed_tbl_u8x16_reg,
        selected_keys.packed_sanitize_tbl_indices_u8x16_reg,
        selected_keys.packed_tbl_u8x16_raw_reg,
        selected_keys.packed_align_right_bytes_u8x16_reg,
        selected_keys.packed_shuffle_u32x4_reg,
        selected_keys.packed_bit_or_u8x16_reg,
        selected_keys.packed_mul_i32x4_reg,
        selected_keys.packed_shift_right_i32x4_reg,
        selected_keys.packed_widen_i16x4_to_i32x4_reg,
        selected_keys.packed_narrow_i32x4_to_i16x4_saturating_reg,
        selected_keys.packed_narrow_i32x4_to_i16x4_wrapping_reg,
        selected_keys.packed_sub_i32x4_reg,
        selected_keys.packed_pack_i32x4_pair_to_i16x8_saturating_reg,
        selected_keys.packed_rounding_shift_right_narrow_i32x4_pair_to_i16x8_reg,
        selected_keys.packed_narrow_pair_i16x8_to_u8x16_saturating_reg,
        selected_keys.packed_widen_dup_u8x4_to_i16x8_reg,
        selected_keys.packed_rounding_shift_right_i32x4_reg,
        selected_keys.packed_widen_low_i16x8_to_i32x4_reg,
        selected_keys.packed_widen_high_i16x8_to_i32x4_reg,
        selected_keys.packed_cmpeq_u8x16_reg,
        selected_keys.packed_cmpgt_i8x16_reg,
        selected_keys.packed_bit_and_u8x16_reg,
        selected_keys.packed_shift_left_u32x4_reg,
        selected_keys.packed_shift_right_logical_u32x4_reg,
        selected_keys.packed_bit_and_u32x4_reg,
        selected_keys.packed_bit_andnot_u32x4_reg,
        selected_keys.packed_bit_xor_u32x4_reg,
        selected_keys.packed_bit_or_u32x4_reg,
        selected_keys.packed_sub_u8x16_reg,
        selected_keys.packed_min_u8x16_reg,
        selected_keys.packed_max_u8x16_reg,
        selected_keys.packed_cmpeq_u32x4_reg,
        selected_keys.packed_cmpgt_i32x4_reg,
        selected_keys.packed_div_f32x4_reg,
        selected_keys.packed_add_f64x2_reg,
        selected_keys.packed_sub_f64x2_reg,
        selected_keys.packed_mul_f64x2_reg,
        selected_keys.packed_div_f64x2_reg,
        selected_keys.packed_min_f32x4_reg,
        selected_keys.packed_max_f32x4_reg,
        selected_keys.packed_min_f64x2_reg,
        selected_keys.packed_max_f64x2_reg,
        selected_keys.packed_neg_f32x4_reg,
        selected_keys.packed_bit_select_f32x4_reg,
        selected_keys.packed_cmpeq_f32x4_reg,
        selected_keys.packed_cmplt_f32x4_reg,
        selected_keys.packed_cmple_f32x4_reg,
        selected_keys.packed_cmpeq_f64x2_reg,
        selected_keys.packed_cmplt_f64x2_reg,
        selected_keys.packed_cmple_f64x2_reg,
        selected_keys.packed_fma_f64x2_reg,
        selected_keys.packed_table_lookup_2_u8x16_reg,
        selected_keys.packed_abs_i8x16_reg,
        selected_keys.packed_abs_i32x4_reg,
        selected_keys.packed_shift_left_bytes_u8x16_reg,
        selected_keys.packed_shift_right_bytes_u8x16_reg,
        selected_keys.packed_mul_high_i16x8_reg,
        selected_keys.packed_mul_high_round_scale_i16x8_reg,
        selected_keys.packed_mul_high_round_scale_i16x16_reg,
        selected_keys.packed_add_u64x2_reg,
        selected_keys.packed_sub_u64x2_reg,
        selected_keys.packed_max_i16x8_reg,
        selected_keys.packed_cmpeq_i16x8_reg,
        selected_keys.packed_saturating_add_u8x16_reg,
        selected_keys.packed_saturating_sub_u8x16_reg,
        selected_keys.packed_saturating_add_i8x16_reg,
        selected_keys.packed_saturating_sub_i8x16_reg,
        selected_keys.packed_saturating_add_i16x8_reg,
        selected_keys.packed_saturating_sub_i16x8_reg,
        selected_keys.packed_saturating_add_u16x8_reg,
        selected_keys.packed_saturating_sub_u16x8_reg,
        selected_keys.packed_min_i8x16_reg,
        selected_keys.packed_max_i8x16_reg,
        selected_keys.packed_min_u16x8_reg,
        selected_keys.packed_max_u16x8_reg,
        selected_keys.packed_min_i32x4_reg,
        selected_keys.packed_max_i32x4_reg,
        selected_keys.packed_min_u32x4_reg,
        selected_keys.packed_max_u32x4_reg,
        selected_keys.packed_avg_u8x16_reg,
        selected_keys.packed_avg_u16x8_reg,
        selected_keys.packed_mul_high_u16x8_reg,
        selected_keys.packed_mul_add_words_to_i32x4_reg,
        selected_keys.packed_cmpeq_u64x2_reg,
        selected_keys.packed_cmpgt_i64x2_reg,
        selected_keys.packed_copy_128_reg,
        selected_keys.packed_reduce_int_reg,
        selected_keys.packed_shift_lanes_i16x8_reg,
        selected_keys.packed_binary_128_tied_left_reg,
        selected_keys.packed_extract_128_of_256_reg,
        selected_keys.packed_concat_u8x8_reg,
        selected_keys.packed_shuffle_general_i16x8_reg,
        selected_keys.packed_deinterleave3_u8x16_mem_to_regs,
        selected_keys.packed_interleave3_u8x16_regs_to_mem,
        selected_keys.packed_deinterleave4_u8x16_mem_to_regs,
        selected_keys.packed_interleave4_u8x16_regs_to_mem,
        selected_keys.packed_interleave4_u8x8_regs_to_mem,
        selected_keys.copy_bytes,
        selected_keys.vector_copy_bytes,
        selected_keys.scan_byte_sequence,
        selected_keys.load_encoded_scalar,
        selected_keys.store_encoded_scalar,
        selected_keys.compare_byte_sequences,
        selected_keys.zero_bytes,
        selected_keys.vector_zero_bytes,
        selected_keys.store,
        selected_keys.load_indexed,
        selected_keys.store_indexed,
        selected_keys.compare_mem_i64,
        selected_keys.compare_mem_i64_immediate,
        selected_keys.add_mem_i64,
        selected_keys.address_offset,
        selected_keys.store64,
        selected_keys.frame_address,
        selected_keys.byte_literal_image_address,
        selected_keys.hosted_write_byte_i32,
        selected_keys.save_floating_control,
        selected_keys.restore_floating_control,
        selected_keys.hosted_exit_process_i32,
        selected_keys.copy_float64,
        selected_keys.float32_to_bits,
        selected_keys.float64_to_bits,
        selected_keys.bits_to_float32,
        selected_keys.bits_to_float64,
        selected_keys.ieee_float_arithmetic,
        selected_keys.ieee_float_unary,
        selected_keys.ieee_float_conversion_control,
        selected_keys.ieee_float_ternary,
        selected_keys.float_result_trapping,
        selected_keys.float_result_saturating,
        selected_keys.ieee_float_directed_binary,
        selected_keys.ieee_float_directed_unary,
        selected_keys.ieee_float_directed_ternary,
    ] {
        optional_constraint_key(&mut bytes, key);
    }
    u64_value(&mut bytes, selected_keys.call_unit.len() as u64);
    for key in &selected_keys.call_unit {
        encode_constraint_key(&mut bytes, *key);
    }
    u64_value(&mut bytes, selected_keys.call_scalar.len() as u64);
    u64_value(&mut bytes, selected_keys.call_unit_mixed.len() as u64);
    for key in &selected_keys.call_unit_mixed {
        encode_constraint_key(&mut bytes, *key);
    }
    for key in &selected_keys.call_scalar {
        encode_constraint_key(&mut bytes, *key);
    }
    for keys in [
        &selected_keys.call_aggregate,
        &selected_keys.call_normalized_foreign,
        &selected_keys.return_aggregate,
    ] {
        u64_value(&mut bytes, keys.len() as u64);
        for key in keys {
            encode_constraint_key(&mut bytes, *key);
        }
    }
    for key in [
        selected_keys.crash,
        selected_keys.materialize_i64,
        selected_keys.materialize_boolean,
        selected_keys.copy_i64,
        selected_keys.extend_integer_word,
        selected_keys.add_i64,
        selected_keys.add_i64_immediate,
        selected_keys.subtract_i64,
        selected_keys.subtract_i64_immediate,
        selected_keys.compare_i64_zero,
        selected_keys.conditional_branch,
        selected_keys.return_i64,
        selected_keys.return_unit,
        selected_keys.compare_i64,
        selected_keys.jump,
        selected_keys.compare_i64_immediate,
        selected_keys.saturating_subtract_unsigned,
        selected_keys.saturating_add_u64,
        selected_keys.divide_u64,
        selected_keys.remainder_u64,
        selected_keys.remainder_i64,
        selected_keys.divide_i64,
        selected_keys.shift_i64,
        selected_keys.saturating_add_clamped,
        selected_keys.saturating_subtract_clamped,
        selected_keys.saturating_divide_signed,
        selected_keys.multiply_i64,
        selected_keys.saturating_multiply_clamped,
        selected_keys.saturating_multiply_u64,
        selected_keys.trapping_binary,
        selected_keys.trapping_fixed_pair,
        selected_keys.trapping_shift,
        selected_keys.trapping_convert,
    ] {
        encode_constraint_key(&mut bytes, key);
    }
    if !selected_keys.return_float.is_empty() {
        u64_value(&mut bytes, selected_keys.return_float.len() as u64);
        for key in &selected_keys.return_float {
            encode_constraint_key(&mut bytes, *key);
        }
    }
    TargetRegisterEnvironmentIdentity::from_canonical_bytes(&bytes)
}

fn native_target(bytes: &mut Vec<u8>, target: NativeTarget) {
    architecture(bytes, target.architecture);
    object_format(bytes, target.object_format);
    u64_value(
        bytes,
        u64::try_from(target.pointer_size).expect("target pointer size fits u64"),
    );
    u64_value(
        bytes,
        u64::try_from(target.pointer_alignment).expect("target pointer alignment fits u64"),
    );
}

fn preservation_convention(bytes: &mut Vec<u8>, convention: &PreservationConvention) {
    string(bytes, &convention.name);
    length(bytes, convention.argument_views.len());
    for view in &convention.argument_views {
        u16_value(bytes, view.0);
    }
    length(bytes, convention.result_views.len());
    for view in &convention.result_views {
        u16_value(bytes, view.0);
    }
    unit_ids(bytes, &convention.caller_saved);
    unit_ids(bytes, &convention.callee_saved);
    unit_ids(bytes, &convention.fixed);
    u16_value(bytes, convention.stack_alignment);
    u16_value(bytes, convention.red_zone_bytes);
}

fn instruction_constraint(bytes: &mut Vec<u8>, constraint: &RegisterInstructionConstraint) {
    u16_value(bytes, constraint.id.0);
    encode_constraint_key(bytes, constraint.key);
    length(bytes, constraint.operands.len());
    for operand in &constraint.operands {
        u16_value(bytes, operand.operand);
        byte(bytes, operand.access.access_tag());
        u16_value(bytes, operand.class.0);
        optional_u16(bytes, operand.fixed_view.map(|view| view.0));
        optional_u16(bytes, operand.tied_to);
        boolean(bytes, operand.early_clobber);
    }
    unit_ids(bytes, &constraint.implicit_uses);
    unit_ids(bytes, &constraint.implicit_defs);
    unit_ids(bytes, &constraint.clobbers);
}

fn optional_constraint_key(bytes: &mut Vec<u8>, key: Option<crate::RegisterConstraintKey>) {
    match key {
        None => byte(bytes, 0),
        Some(key) => {
            byte(bytes, 1);
            encode_constraint_key(bytes, key);
        }
    }
}

pub(crate) fn unit_ids(bytes: &mut Vec<u8>, values: &[RegisterUnitId]) {
    length(bytes, values.len());
    for value in values {
        u16_value(bytes, value.0);
    }
}

fn optional_u16(bytes: &mut Vec<u8>, value: Option<u16>) {
    match value {
        None => byte(bytes, 0),
        Some(value) => {
            byte(bytes, 1);
            u16_value(bytes, value);
        }
    }
}

pub(crate) fn string(bytes: &mut Vec<u8>, value: &str) {
    length(bytes, value.len());
    bytes.extend_from_slice(value.as_bytes());
}

pub(crate) fn length(bytes: &mut Vec<u8>, value: usize) {
    u64_value(
        bytes,
        u64::try_from(value).expect("canonical register identity length fits u64"),
    );
}

pub(crate) fn u64_value(bytes: &mut Vec<u8>, value: u64) {
    crate::codec_bytes::push_encoded(bytes, value.to_le_bytes());
}

pub(crate) fn u16_value(bytes: &mut Vec<u8>, value: u16) {
    crate::codec_bytes::push_encoded(bytes, value.to_le_bytes());
}

fn boolean(bytes: &mut Vec<u8>, value: bool) {
    byte(bytes, u8::from(value));
}

fn byte(bytes: &mut Vec<u8>, value: u8) {
    bytes.push(value);
}

const fn architecture_value(value: Architecture) -> u8 {
    match value {
        Architecture::Aarch64 => 0,
        Architecture::X86_64 => 1,
        Architecture::Wasm32 => 2,
        Architecture::Wasm64 => 3,
        Architecture::Alpha => 4,
        Architecture::Riscv64 => 5,
    }
}

fn architecture(bytes: &mut Vec<u8>, value: Architecture) {
    byte(bytes, architecture_value(value));
}

fn object_format(bytes: &mut Vec<u8>, value: ObjectFormat) {
    byte(
        bytes,
        match value {
            ObjectFormat::Elf => 0,
            ObjectFormat::MachO => 1,
            ObjectFormat::Coff => 2,
            ObjectFormat::WasmModule => 3,
            ObjectFormat::WasmComponent => 4,
            ObjectFormat::AlphaTape => 5,
        },
    );
}

const fn unit_kind(value: RegisterUnitKind) -> u8 {
    match value {
        RegisterUnitKind::IntegerLane => 0,
        RegisterUnitKind::VectorLane => 1,
        RegisterUnitKind::Flags => 2,
        RegisterUnitKind::StackPointer => 3,
        RegisterUnitKind::InstructionPointer => 4,
        RegisterUnitKind::Zero => 5,
        RegisterUnitKind::FloatingControl => 6,
    }
}

pub const fn write_semantics_tag(value: RegisterWriteSemantics) -> u8 {
    match value {
        RegisterWriteSemantics::ExactView => 0,
        RegisterWriteSemantics::PreservesUnwritten => 1,
        RegisterWriteSemantics::ZeroExtendsParent => 2,
        RegisterWriteSemantics::ZeroExtendsWithinUnit => 3,
        RegisterWriteSemantics::Discards => 4,
        RegisterWriteSemantics::InstructionDefined => 5,
    }
}

const fn reservation_reason(value: crate::ReservationReason) -> u8 {
    match value {
        crate::ReservationReason::Architectural => 0,
        crate::ReservationReason::StackPointer => 1,
        crate::ReservationReason::FramePointer => 2,
        crate::ReservationReason::Platform => 3,
        crate::ReservationReason::Dispatch => 4,
        crate::ReservationReason::Metering => 5,
        crate::ReservationReason::Syscall => 6,
        crate::ReservationReason::InlineAssembly => 7,
        crate::ReservationReason::Backend => 8,
    }
}
