// Deterministic IEEE-754 floating-point torture suite covering f32 and f64
// across signed zeros, infinities, NaNs, subnormals, gradual underflow,
// f64->f32 round-to-nearest-even ties, and exact float<->integer boundary
// conversions. Every case runs under Psi, native disable_all --every-validator,
// and native full-opt --every-validator, asserting bit-exact to_bits()
// agreement between Native and Psi as well as independent IEEE-754 expectations.

#[path = "../../../support/build_manifest.rs"]
mod build_manifest;
#[path = "../../../support/project.rs"]
mod project;

fn build_manifest_source(product_name: &str, enable_full_optimizations: bool) -> String {
    let x86_features = if cfg!(target_arch = "x86_64") {
        "    builder.x86_deployment_features = X86DeploymentFeatures::AvxFma3;\n"
    } else {
        ""
    };
    let enabled_optimizations: &[&str] = if !enable_full_optimizations {
        &[]
    } else if cfg!(target_arch = "x86_64") {
        &[
            "X86ScaledIndexedLoad",
            "X86RelaxConditionalBranchesToRel8",
            "UnsignedPowerOfTwoRemainderMask",
            "SelectedAcyclicCallInlining",
            "SelectedPackedVectorPromotion",
        ]
    } else {
        &[
            "UnsignedPowerOfTwoRemainderMask",
            "SelectedAcyclicCallInlining",
            "SelectedPackedVectorPromotion",
        ]
    };
    let extra_statements = if enable_full_optimizations {
        x86_features.to_owned()
    } else {
        format!("{x86_features}    Optimizations::disable_all(@mutable builder.optimizations);\n")
    };
    build_manifest::system_services_application_manifest(
        product_name,
        "|app|::entry_start",
        build_manifest::ALL_HOSTED_TARGETS,
        &[],
        enabled_optimizations,
        &[],
        &extra_statements,
    )
}

const HEX_EMITTER_HELPERS: &str = r#"
machine emit_hex_nibble(nibble: u64) reaches |process_authority|::StandardOutput {
    let masked: u64 = nibble & 15u64;
    transition masked < 10u64 {
        true -> emit_digit(masked),
        _ -> emit_letter(masked)
    }
    machine emit_digit(value: u64) requires value < 10u64 reaches |process_authority|::StandardOutput {
        |console|::Console::write_byte(48i32 + (value as i32));
    }
    machine emit_letter(value: u64) requires value >= 10u64 && value < 16u64 reaches |process_authority|::StandardOutput {
        |console|::Console::write_byte(55i32 + (value as i32));
    }
}

machine emit_hex_digits(tag: @[u8], value: u64, nibble_count: u64)
requires nibble_count <= 16u64
reaches |process_authority|::StandardOutput {
    |console|::Console::write(tag);
    |console|::Console::write_byte(61i32);
    emit_loop(value, nibble_count);
    |console|::Console::write_byte(10i32);
    machine emit_loop(bits: u64, remaining: u64)
    requires remaining <= 16u64
    terminates by remaining
    reaches |process_authority|::StandardOutput {
        transition remaining == 0u64 {
            true -> {},
            false -> step(bits, remaining)
        }
        machine step(bits: u64, remaining: u64)
        requires remaining >= 1u64 && remaining <= 16u64
        terminates by remaining
        reaches |process_authority|::StandardOutput {
            emit_hex_nibble((bits >> ((remaining - 1u64) * 4u64)) & 15u64);
            emit_loop(bits, remaining - 1u64)
        }
    }
}

machine emit_u32_hex(tag: @[u8], value: u32) reaches |process_authority|::StandardOutput { emit_hex_digits(tag, value as u64, 8u64); }
machine emit_u64_hex(tag: @[u8], value: u64) reaches |process_authority|::StandardOutput { emit_hex_digits(tag, value, 16u64); }
machine emit_i32_hex(tag: @[u8], value: i32) reaches |process_authority|::StandardOutput { emit_u32_hex(tag, $(@value as @u32)); }
machine emit_i64_hex(tag: @[u8], value: i64) reaches |process_authority|::StandardOutput { emit_u64_hex(tag, $(@value as @u64)); }
machine emit_f32(tag: @[u8], value: f32) reaches |process_authority|::StandardOutput { emit_u32_hex(tag, |float|::to_bits(value)); }
machine emit_f64(tag: @[u8], value: f64) reaches |process_authority|::StandardOutput { emit_u64_hex(tag, |float|::to_bits(value)); }
machine emit_f32_canon_nan(tag: @[u8], value: f32) reaches |process_authority|::StandardOutput { emit_u32_hex(tag, |float|::to_bits(|float|::canonicalize_nan::<f32>(value))); }
machine emit_f64_canon_nan(tag: @[u8], value: f64) reaches |process_authority|::StandardOutput { emit_u64_hex(tag, |float|::to_bits(|float|::canonicalize_nan::<f64>(value))); }

machine emit_bool(tag: @[u8], value: bool8) reaches |process_authority|::StandardOutput {
    |console|::Console::write(tag);
    |console|::Console::write_byte(61i32);
    transition value {
        true -> emit_digit(49i32),
        _ -> emit_digit(48i32)
    }
    machine emit_digit(byte: i32) reaches |process_authority|::StandardOutput {
        |console|::Console::write_byte(byte);
        |console|::Console::write_byte(10i32);
    }
}
"#;

fn run_torture_case(case_label: &str, main_source: &str, expected_lines: &[(&str, &str)]) {
    let expected_stdout = expected_lines
        .iter()
        .map(|(tag, expected_value)| format!("{tag}={expected_value}\n"))
        .collect::<String>();
    project::assert_psi_and_dual_opt_native_agree(
        case_label,
        &build_manifest_source(case_label, true),
        &build_manifest_source(case_label, false),
        main_source,
        Some(&expected_stdout),
        false,
        &[],
    );
}

#[test]
fn signed_zero_and_special_arithmetic_bit_exact_native_equals_psi() {
    let main_omg = format!(
        r#"use {{omega}}/language/core/authority/process_authority.omg;
use {{omega}}/language/core/float/float.omg;
use {{omega}}/language/core/float/float_operations.omg;
use {{omega}}/language/core/float/float_order.omg;
use {{omega}}/language/core/process/process_exit.omg;
use {{system}}/console/console.omg;
{HEX_EMITTER_HELPERS}

machine abs_f32_bits(value: f32) -> f32 {{
    |float|::from_bits(|float|::to_bits(value) & 0x7FFFFFFFu32)
}}

machine abs_f64_bits(value: f64) -> f64 {{
    |float|::from_bits(|float|::to_bits(value) & 0x7FFFFFFFFFFFFFFFu64)
}}

machine run_signed_zero_f32(pz: f32, nz: f32, one: f32, neg_one: f32) reaches |process_authority|::StandardOutput {{
    emit_f32("dyn_f32_pz", pz);
    emit_f32("dyn_f32_nz", nz);
    emit_bool("dyn_f32_eq", pz == nz);
    emit_bool("dyn_f32_ne", pz != nz);
    emit_bool("dyn_f32_lt", nz < pz);
    emit_bool("dyn_f32_le", nz <= pz);
    emit_bool("dyn_f32_gt", pz > nz);
    emit_bool("dyn_f32_ge", pz >= nz);
    emit_f32("dyn_f32_div_pz", one / pz);
    emit_f32("dyn_f32_div_nz", one / nz);
    emit_f32("dyn_f32_ndiv_pz", neg_one / pz);
    emit_f32("dyn_f32_ndiv_nz", neg_one / nz);
    emit_f32("dyn_f32_pz_add_pz", pz + pz);
    emit_f32("dyn_f32_nz_add_nz", nz + nz);
    emit_f32("dyn_f32_pz_add_nz", pz + nz);
    emit_f32("dyn_f32_nz_add_pz", nz + pz);
    emit_f32("dyn_f32_pz_sub_pz", pz - pz);
    emit_f32("dyn_f32_pz_sub_nz", pz - nz);
    emit_f32("dyn_f32_nz_sub_pz", nz - pz);
    emit_f32("dyn_f32_nz_sub_nz", nz - nz);
    emit_f32("dyn_f32_pz_mul_n1", pz * neg_one);
    emit_f32("dyn_f32_nz_mul_n1", nz * neg_one);
    emit_f32("dyn_f32_nz_mul_p1", nz * one);
    emit_f32("dyn_f32_nz_mul_nz", nz * nz);
    emit_f32("dyn_f32_pz_mul_nz", pz * nz);
    emit_f32("dyn_f32_neg_pz", |float_operations|::F32::negate(pz));
    emit_f32("dyn_f32_neg_nz", |float_operations|::F32::negate(nz));
    emit_f32("dyn_f32_uneg_pz", -pz);
    emit_f32("dyn_f32_uneg_nz", -nz);
    emit_f32("dyn_f32_abs_nz", abs_f32_bits(nz));
    emit_f32("dyn_f32_abs_n1", abs_f32_bits(neg_one));
    emit_f32("dyn_f32_sqrt_pz", |float_operations|::F32::square_root(pz));
    emit_f32("dyn_f32_sqrt_nz", |float_operations|::F32::square_root(nz));
    emit_f32("dyn_f32_min_nz_pz", |float_operations|::F32::minimum(nz, pz));
    emit_f32("dyn_f32_min_pz_nz", |float_operations|::F32::minimum(pz, nz));
    emit_f32("dyn_f32_max_nz_pz", |float_operations|::F32::maximum(nz, pz));
    emit_f32("dyn_f32_max_pz_nz", |float_operations|::F32::maximum(pz, nz));
    emit_bool("dyn_f32_tot_nz_pz", |float_order|::F32::TotalOrder(nz, pz));
    emit_bool("dyn_f32_tot_pz_nz", |float_order|::F32::TotalOrder(pz, nz));
}}

machine run_signed_zero_f64(pz: f64, nz: f64, one: f64, neg_one: f64) reaches |process_authority|::StandardOutput {{
    emit_f64("dyn_f64_pz", pz);
    emit_f64("dyn_f64_nz", nz);
    emit_bool("dyn_f64_eq", pz == nz);
    emit_bool("dyn_f64_ne", pz != nz);
    emit_f64("dyn_f64_div_pz", one / pz);
    emit_f64("dyn_f64_div_nz", one / nz);
    emit_f64("dyn_f64_ndiv_pz", neg_one / pz);
    emit_f64("dyn_f64_ndiv_nz", neg_one / nz);
    emit_f64("dyn_f64_nz_add_nz", nz + nz);
    emit_f64("dyn_f64_pz_add_nz", pz + nz);
    emit_f64("dyn_f64_nz_add_pz", nz + pz);
    emit_f64("dyn_f64_nz_sub_pz", nz - pz);
    emit_f64("dyn_f64_nz_sub_nz", nz - nz);
    emit_f64("dyn_f64_pz_mul_n1", pz * neg_one);
    emit_f64("dyn_f64_nz_mul_n1", nz * neg_one);
    emit_f64("dyn_f64_neg_pz", |float_operations|::F64::negate(pz));
    emit_f64("dyn_f64_neg_nz", |float_operations|::F64::negate(nz));
    emit_f64("dyn_f64_uneg_pz", -pz);
    emit_f64("dyn_f64_uneg_nz", -nz);
    emit_f64("dyn_f64_abs_nz", abs_f64_bits(nz));
    emit_f64("dyn_f64_sqrt_pz", |float_operations|::F64::square_root(pz));
    emit_f64("dyn_f64_sqrt_nz", |float_operations|::F64::square_root(nz));
    emit_f64("dyn_f64_min_nz_pz", |float_operations|::F64::minimum(nz, pz));
    emit_f64("dyn_f64_min_pz_nz", |float_operations|::F64::minimum(pz, nz));
    emit_f64("dyn_f64_max_nz_pz", |float_operations|::F64::maximum(nz, pz));
    emit_f64("dyn_f64_max_pz_nz", |float_operations|::F64::maximum(pz, nz));
    emit_bool("dyn_f64_tot_nz_pz", |float_order|::F64::TotalOrder(nz, pz));
    emit_bool("dyn_f64_tot_pz_nz", |float_order|::F64::TotalOrder(pz, nz));
}}

machine entry_start() reaches |process_exit|::ProcessExit + |process_authority|::StandardOutput {{
    // Constant-foldable cases
    emit_f32("cst_f32_pz", 0.0f32);
    emit_f32("cst_f32_nz", -0.0f32);
    emit_f32("cst_f32_div_pz", 1.0f32 / 0.0f32);
    emit_f32("cst_f32_div_nz", 1.0f32 / -0.0f32);
    emit_f32("cst_f32_nz_add_pz", (-0.0f32) + 0.0f32);
    emit_f32("cst_f32_nz_add_nz", (-0.0f32) + (-0.0f32));
    emit_f32("cst_f32_min_pz_nz", |float_operations|::F32::minimum(0.0f32, -0.0f32));
    emit_f32("cst_f32_max_nz_pz", |float_operations|::F32::maximum(-0.0f32, 0.0f32));
    emit_f64("cst_f64_pz", 0.0f64);
    emit_f64("cst_f64_nz", -0.0f64);
    emit_f64("cst_f64_div_pz", 1.0f64 / 0.0f64);
    emit_f64("cst_f64_div_nz", 1.0f64 / -0.0f64);
    emit_f64("cst_f64_nz_add_pz", (-0.0f64) + 0.0f64);
    emit_f64("cst_f64_nz_add_nz", (-0.0f64) + (-0.0f64));
    emit_f64("cst_f64_min_pz_nz", |float_operations|::F64::minimum(0.0f64, -0.0f64));
    emit_f64("cst_f64_max_nz_pz", |float_operations|::F64::maximum(-0.0f64, 0.0f64));

    // Runtime cases via non-constant bit construction
    let pz32: f32 = |float|::from_bits(0x00000000u32);
    let nz32: f32 = |float|::from_bits(0x80000000u32);
    let one32: f32 = |float|::from_bits(0x3F800000u32);
    let neg_one32: f32 = |float|::from_bits(0xBF800000u32);
    run_signed_zero_f32(pz32, nz32, one32, neg_one32);

    let pz64: f64 = |float|::from_bits(0x0000000000000000u64);
    let nz64: f64 = |float|::from_bits(0x8000000000000000u64);
    let one64: f64 = |float|::from_bits(0x3FF0000000000000u64);
    let neg_one64: f64 = |float|::from_bits(0xBFF0000000000000u64);
    run_signed_zero_f64(pz64, nz64, one64, neg_one64);

    |process_exit|::ProcessExit::exit_process(0);
}}
"#
    );

    run_torture_case(
        "ieee754_signed_zero",
        &main_omg,
        &[
            ("cst_f32_pz", "00000000"),
            ("cst_f32_nz", "80000000"),
            ("cst_f32_div_pz", "7F800000"),
            ("cst_f32_div_nz", "FF800000"),
            ("cst_f32_nz_add_pz", "00000000"),
            ("cst_f32_nz_add_nz", "80000000"),
            ("cst_f32_min_pz_nz", "80000000"),
            ("cst_f32_max_nz_pz", "00000000"),
            ("cst_f64_pz", "0000000000000000"),
            ("cst_f64_nz", "8000000000000000"),
            ("cst_f64_div_pz", "7FF0000000000000"),
            ("cst_f64_div_nz", "FFF0000000000000"),
            ("cst_f64_nz_add_pz", "0000000000000000"),
            ("cst_f64_nz_add_nz", "8000000000000000"),
            ("cst_f64_min_pz_nz", "8000000000000000"),
            ("cst_f64_max_nz_pz", "0000000000000000"),
            ("dyn_f32_pz", "00000000"),
            ("dyn_f32_nz", "80000000"),
            ("dyn_f32_eq", "1"),
            ("dyn_f32_ne", "0"),
            ("dyn_f32_lt", "0"),
            ("dyn_f32_le", "1"),
            ("dyn_f32_gt", "0"),
            ("dyn_f32_ge", "1"),
            ("dyn_f32_div_pz", "7F800000"),
            ("dyn_f32_div_nz", "FF800000"),
            ("dyn_f32_ndiv_pz", "FF800000"),
            ("dyn_f32_ndiv_nz", "7F800000"),
            ("dyn_f32_pz_add_pz", "00000000"),
            ("dyn_f32_nz_add_nz", "80000000"),
            ("dyn_f32_pz_add_nz", "00000000"),
            ("dyn_f32_nz_add_pz", "00000000"),
            ("dyn_f32_pz_sub_pz", "00000000"),
            ("dyn_f32_pz_sub_nz", "00000000"),
            ("dyn_f32_nz_sub_pz", "80000000"),
            ("dyn_f32_nz_sub_nz", "00000000"),
            ("dyn_f32_pz_mul_n1", "80000000"),
            ("dyn_f32_nz_mul_n1", "00000000"),
            ("dyn_f32_nz_mul_p1", "80000000"),
            ("dyn_f32_nz_mul_nz", "00000000"),
            ("dyn_f32_pz_mul_nz", "80000000"),
            ("dyn_f32_neg_pz", "80000000"),
            ("dyn_f32_neg_nz", "00000000"),
            ("dyn_f32_uneg_pz", "80000000"),
            ("dyn_f32_uneg_nz", "00000000"),
            ("dyn_f32_abs_nz", "00000000"),
            ("dyn_f32_abs_n1", "3F800000"),
            ("dyn_f32_sqrt_pz", "00000000"),
            ("dyn_f32_sqrt_nz", "80000000"),
            ("dyn_f32_min_nz_pz", "00000000"),
            ("dyn_f32_min_pz_nz", "80000000"),
            ("dyn_f32_max_nz_pz", "00000000"),
            ("dyn_f32_max_pz_nz", "80000000"),
            ("dyn_f32_tot_nz_pz", "1"),
            ("dyn_f32_tot_pz_nz", "0"),
            ("dyn_f64_pz", "0000000000000000"),
            ("dyn_f64_nz", "8000000000000000"),
            ("dyn_f64_eq", "1"),
            ("dyn_f64_ne", "0"),
            ("dyn_f64_div_pz", "7FF0000000000000"),
            ("dyn_f64_div_nz", "FFF0000000000000"),
            ("dyn_f64_ndiv_pz", "FFF0000000000000"),
            ("dyn_f64_ndiv_nz", "7FF0000000000000"),
            ("dyn_f64_nz_add_nz", "8000000000000000"),
            ("dyn_f64_pz_add_nz", "0000000000000000"),
            ("dyn_f64_nz_add_pz", "0000000000000000"),
            ("dyn_f64_nz_sub_pz", "8000000000000000"),
            ("dyn_f64_nz_sub_nz", "0000000000000000"),
            ("dyn_f64_pz_mul_n1", "8000000000000000"),
            ("dyn_f64_nz_mul_n1", "0000000000000000"),
            ("dyn_f64_neg_pz", "8000000000000000"),
            ("dyn_f64_neg_nz", "0000000000000000"),
            ("dyn_f64_uneg_pz", "8000000000000000"),
            ("dyn_f64_uneg_nz", "0000000000000000"),
            ("dyn_f64_abs_nz", "0000000000000000"),
            ("dyn_f64_sqrt_pz", "0000000000000000"),
            ("dyn_f64_sqrt_nz", "8000000000000000"),
            ("dyn_f64_min_nz_pz", "0000000000000000"),
            ("dyn_f64_min_pz_nz", "8000000000000000"),
            ("dyn_f64_max_nz_pz", "0000000000000000"),
            ("dyn_f64_max_pz_nz", "8000000000000000"),
            ("dyn_f64_tot_nz_pz", "1"),
            ("dyn_f64_tot_pz_nz", "0"),
        ],
    );
}

#[test]
fn infinity_and_nan_propagation_and_comparisons_native_equals_psi() {
    let branch_machines: String = ["f32", "f64"]
        .into_iter()
        .flat_map(|float_type| {
            [
                ("lt", "<"),
                ("le", "<="),
                ("gt", ">"),
                ("ge", ">="),
                ("eq", "=="),
                ("ne", "!="),
            ]
            .into_iter()
            .map(move |(name, operator)| {
                format!(
                    "machine branch_{name}_{float_type}(a: {float_type}, b: {float_type}) -> bool8 {{ transition a {operator} b {{ true -> (true), _ -> (false) }} }}\n"
                )
            })
        })
        .collect();
    let main_omg = format!(
        r#"use {{omega}}/language/core/authority/process_authority.omg;
use {{omega}}/language/core/float/float.omg;
use {{omega}}/language/core/float/float_operations.omg;
use {{omega}}/language/core/process/process_exit.omg;
use {{system}}/console/console.omg;
{HEX_EMITTER_HELPERS}
{branch_machines}

machine run_inf_nan_f32(pinf: f32, ninf: f32, nan: f32, zero: f32, one: f32) reaches |process_authority|::StandardOutput {{
    emit_f32("f32_pinf_add_pinf", pinf + pinf);
    emit_f32("f32_ninf_add_ninf", ninf + ninf);
    emit_f32_canon_nan("f32_inf_sub_inf", pinf - pinf);
    emit_f32_canon_nan("f32_ninf_sub_ninf", ninf - ninf);
    emit_f32_canon_nan("f32_inf_add_ninf", pinf + ninf);
    emit_f32_canon_nan("f32_zero_mul_inf", zero * pinf);
    emit_f32_canon_nan("f32_zero_mul_ninf", zero * ninf);
    emit_f32_canon_nan("f32_zero_div_zero", zero / zero);
    emit_f32_canon_nan("f32_inf_div_inf", pinf / pinf);
    emit_f32("f32_one_div_pinf", one / pinf);
    emit_f32("f32_one_div_ninf", one / ninf);
    emit_f32("f32_none_div_pinf", (-one) / pinf);
    emit_f32("f32_none_div_ninf", (-one) / ninf);
    emit_f32_canon_nan("f32_sqrt_neg1", |float_operations|::F32::square_root(-one));
    emit_f32_canon_nan("f32_sqrt_ninf", |float_operations|::F32::square_root(ninf));
    emit_f32("f32_sqrt_pinf", |float_operations|::F32::square_root(pinf));
    emit_f32_canon_nan("f32_nan_add_1", nan + one);
    emit_f32_canon_nan("f32_1_add_nan", one + nan);
    emit_f32_canon_nan("f32_nan_mul_0", nan * zero);
    emit_f32_canon_nan("f32_nan_div_1", nan / one);
    emit_f32_canon_nan("f32_1_div_nan", one / nan);
    emit_f32_canon_nan("f32_min_nan_1", |float_operations|::F32::minimum(nan, one));
    emit_f32_canon_nan("f32_min_1_nan", |float_operations|::F32::minimum(one, nan));
    emit_f32_canon_nan("f32_max_nan_1", |float_operations|::F32::maximum(nan, one));
    emit_f32_canon_nan("f32_max_1_nan", |float_operations|::F32::maximum(one, nan));

    emit_bool("f32_nan_eq_nan", nan == nan);
    emit_bool("f32_nan_ne_nan", nan != nan);
    emit_bool("f32_nan_eq_1", nan == one);
    emit_bool("f32_nan_ne_1", nan != one);
    emit_bool("f32_nan_lt_1", nan < one);
    emit_bool("f32_nan_le_1", nan <= one);
    emit_bool("f32_nan_gt_1", nan > one);
    emit_bool("f32_nan_ge_1", nan >= one);
    emit_bool("f32_1_lt_nan", one < nan);
    emit_bool("f32_1_le_nan", one <= nan);
    emit_bool("f32_1_gt_nan", one > nan);
    emit_bool("f32_1_ge_nan", one >= nan);
    emit_bool("f32_not_nan_lt_1", !(nan < one));
    emit_bool("f32_not_nan_le_1", !(nan <= one));
    emit_bool("f32_not_nan_gt_1", !(nan > one));
    emit_bool("f32_not_nan_ge_1", !(nan >= one));
    emit_bool("f32_br_eq", branch_eq_f32(nan, nan));
    emit_bool("f32_br_ne", branch_ne_f32(nan, nan));
    emit_bool("f32_br_lt", branch_lt_f32(nan, one));
    emit_bool("f32_br_le", branch_le_f32(nan, one));
    emit_bool("f32_br_gt", branch_gt_f32(nan, one));
    emit_bool("f32_br_ge", branch_ge_f32(nan, one));
    emit_bool("f32_is_nan", |float_operations|::F32::is_nan(nan));
    emit_bool("f32_is_inf_pinf", |float_operations|::F32::is_infinite(pinf));
    emit_bool("f32_is_fin_pinf", |float_operations|::F32::is_finite(pinf));
    emit_bool("f32_is_fin_nan", |float_operations|::F32::is_finite(nan));
}}

machine run_inf_nan_f64(pinf: f64, ninf: f64, nan: f64, zero: f64, one: f64) reaches |process_authority|::StandardOutput {{
    emit_f64("f64_pinf_add_pinf", pinf + pinf);
    emit_f64("f64_ninf_add_ninf", ninf + ninf);
    emit_f64_canon_nan("f64_inf_sub_inf", pinf - pinf);
    emit_f64_canon_nan("f64_inf_add_ninf", pinf + ninf);
    emit_f64_canon_nan("f64_zero_mul_inf", zero * pinf);
    emit_f64_canon_nan("f64_zero_div_zero", zero / zero);
    emit_f64_canon_nan("f64_inf_div_inf", pinf / pinf);
    emit_f64("f64_one_div_pinf", one / pinf);
    emit_f64("f64_one_div_ninf", one / ninf);
    emit_f64_canon_nan("f64_sqrt_neg1", |float_operations|::F64::square_root(-one));
    emit_f64("f64_sqrt_pinf", |float_operations|::F64::square_root(pinf));
    emit_f64_canon_nan("f64_nan_add_1", nan + one);
    emit_f64_canon_nan("f64_min_nan_1", |float_operations|::F64::minimum(nan, one));
    emit_f64_canon_nan("f64_min_1_nan", |float_operations|::F64::minimum(one, nan));
    emit_f64_canon_nan("f64_max_nan_1", |float_operations|::F64::maximum(nan, one));
    emit_f64_canon_nan("f64_max_1_nan", |float_operations|::F64::maximum(one, nan));

    emit_bool("f64_nan_eq_nan", nan == nan);
    emit_bool("f64_nan_ne_nan", nan != nan);
    emit_bool("f64_nan_lt_1", nan < one);
    emit_bool("f64_nan_le_1", nan <= one);
    emit_bool("f64_nan_gt_1", nan > one);
    emit_bool("f64_nan_ge_1", nan >= one);
    emit_bool("f64_1_lt_nan", one < nan);
    emit_bool("f64_1_le_nan", one <= nan);
    emit_bool("f64_1_gt_nan", one > nan);
    emit_bool("f64_1_ge_nan", one >= nan);
    emit_bool("f64_not_nan_lt_1", !(nan < one));
    emit_bool("f64_not_nan_ge_1", !(nan >= one));
    emit_bool("f64_br_eq", branch_eq_f64(nan, nan));
    emit_bool("f64_br_ne", branch_ne_f64(nan, nan));
    emit_bool("f64_br_lt", branch_lt_f64(nan, one));
    emit_bool("f64_br_le", branch_le_f64(nan, one));
    emit_bool("f64_br_gt", branch_gt_f64(nan, one));
    emit_bool("f64_br_ge", branch_ge_f64(nan, one));
    emit_bool("f64_is_nan", |float_operations|::F64::is_nan(nan));
    emit_bool("f64_is_inf_ninf", |float_operations|::F64::is_infinite(ninf));
}}

machine entry_start() reaches |process_exit|::ProcessExit + |process_authority|::StandardOutput {{
    // Custom quiet NaN bit-pattern roundtrip (no arithmetic)
    let custom_nan32: f32 = |float|::from_bits(0x7FC01234u32);
    let custom_nan64: f64 = |float|::from_bits(0x7FF8000012345678u64);
    emit_f32("f32_custom_nan_bits", custom_nan32);
    emit_f64("f64_custom_nan_bits", custom_nan64);

    // Constant-folded NaN comparison checks
    let cnan32: f32 = 0.0f32 / 0.0f32;
    let cnan64: f64 = 0.0f64 / 0.0f64;
    emit_bool("cst_f32_nan_eq", cnan32 == cnan32);
    emit_bool("cst_f32_nan_ne", cnan32 != cnan32);
    emit_bool("cst_f64_nan_eq", cnan64 == cnan64);
    emit_bool("cst_f64_nan_ne", cnan64 != cnan64);

    run_inf_nan_f32(
        |float|::infinity::<f32>(),
        |float|::negative_infinity::<f32>(),
        |float|::quiet_nan::<f32>(),
        0.0f32,
        1.0f32
    );
    run_inf_nan_f64(
        |float|::infinity::<f64>(),
        |float|::negative_infinity::<f64>(),
        |float|::quiet_nan::<f64>(),
        0.0f64,
        1.0f64
    );

    |process_exit|::ProcessExit::exit_process(0);
}}
"#
    );

    run_torture_case(
        "ieee754_inf_nan",
        &main_omg,
        &[
            ("f32_custom_nan_bits", "7FC01234"),
            ("f64_custom_nan_bits", "7FF8000012345678"),
            ("cst_f32_nan_eq", "0"),
            ("cst_f32_nan_ne", "1"),
            ("cst_f64_nan_eq", "0"),
            ("cst_f64_nan_ne", "1"),
            ("f32_pinf_add_pinf", "7F800000"),
            ("f32_ninf_add_ninf", "FF800000"),
            ("f32_inf_sub_inf", "7FC00000"),
            ("f32_ninf_sub_ninf", "7FC00000"),
            ("f32_inf_add_ninf", "7FC00000"),
            ("f32_zero_mul_inf", "7FC00000"),
            ("f32_zero_mul_ninf", "7FC00000"),
            ("f32_zero_div_zero", "7FC00000"),
            ("f32_inf_div_inf", "7FC00000"),
            ("f32_one_div_pinf", "00000000"),
            ("f32_one_div_ninf", "80000000"),
            ("f32_none_div_pinf", "80000000"),
            ("f32_none_div_ninf", "00000000"),
            ("f32_sqrt_neg1", "7FC00000"),
            ("f32_sqrt_ninf", "7FC00000"),
            ("f32_sqrt_pinf", "7F800000"),
            ("f32_nan_add_1", "7FC00000"),
            ("f32_1_add_nan", "7FC00000"),
            ("f32_nan_mul_0", "7FC00000"),
            ("f32_nan_div_1", "7FC00000"),
            ("f32_1_div_nan", "7FC00000"),
            ("f32_min_nan_1", "3F800000"),
            ("f32_min_1_nan", "7FC00000"),
            ("f32_max_nan_1", "3F800000"),
            ("f32_max_1_nan", "7FC00000"),
            ("f32_nan_eq_nan", "0"),
            ("f32_nan_ne_nan", "1"),
            ("f32_nan_eq_1", "0"),
            ("f32_nan_ne_1", "1"),
            ("f32_nan_lt_1", "0"),
            ("f32_nan_le_1", "0"),
            ("f32_nan_gt_1", "0"),
            ("f32_nan_ge_1", "0"),
            ("f32_1_lt_nan", "0"),
            ("f32_1_le_nan", "0"),
            ("f32_1_gt_nan", "0"),
            ("f32_1_ge_nan", "0"),
            ("f32_not_nan_lt_1", "1"),
            ("f32_not_nan_le_1", "1"),
            ("f32_not_nan_gt_1", "1"),
            ("f32_not_nan_ge_1", "1"),
            ("f32_br_eq", "0"),
            ("f32_br_ne", "1"),
            ("f32_br_lt", "0"),
            ("f32_br_le", "0"),
            ("f32_br_gt", "0"),
            ("f32_br_ge", "0"),
            ("f32_is_nan", "1"),
            ("f32_is_inf_pinf", "1"),
            ("f32_is_fin_pinf", "0"),
            ("f32_is_fin_nan", "0"),
            ("f64_pinf_add_pinf", "7FF0000000000000"),
            ("f64_ninf_add_ninf", "FFF0000000000000"),
            ("f64_inf_sub_inf", "7FF8000000000000"),
            ("f64_inf_add_ninf", "7FF8000000000000"),
            ("f64_zero_mul_inf", "7FF8000000000000"),
            ("f64_zero_div_zero", "7FF8000000000000"),
            ("f64_inf_div_inf", "7FF8000000000000"),
            ("f64_one_div_pinf", "0000000000000000"),
            ("f64_one_div_ninf", "8000000000000000"),
            ("f64_sqrt_neg1", "7FF8000000000000"),
            ("f64_sqrt_pinf", "7FF0000000000000"),
            ("f64_nan_add_1", "7FF8000000000000"),
            ("f64_min_nan_1", "3FF0000000000000"),
            ("f64_min_1_nan", "7FF8000000000000"),
            ("f64_max_nan_1", "3FF0000000000000"),
            ("f64_max_1_nan", "7FF8000000000000"),
            ("f64_nan_eq_nan", "0"),
            ("f64_nan_ne_nan", "1"),
            ("f64_nan_lt_1", "0"),
            ("f64_nan_le_1", "0"),
            ("f64_nan_gt_1", "0"),
            ("f64_nan_ge_1", "0"),
            ("f64_1_lt_nan", "0"),
            ("f64_1_le_nan", "0"),
            ("f64_1_gt_nan", "0"),
            ("f64_1_ge_nan", "0"),
            ("f64_not_nan_lt_1", "1"),
            ("f64_not_nan_ge_1", "1"),
            ("f64_br_eq", "0"),
            ("f64_br_ne", "1"),
            ("f64_br_lt", "0"),
            ("f64_br_le", "0"),
            ("f64_br_gt", "0"),
            ("f64_br_ge", "0"),
            ("f64_is_nan", "1"),
            ("f64_is_inf_ninf", "1"),
        ],
    );
}

#[test]
fn subnormals_underflow_and_narrowing_ties_bit_exact_native_equals_psi() {
    let main_omg = format!(
        r#"use {{omega}}/language/core/authority/process_authority.omg;
use {{omega}}/language/core/float/float.omg;
use {{omega}}/language/core/float/float_operations.omg;
use {{omega}}/language/core/process/process_exit.omg;
use {{system}}/console/console.omg;
{HEX_EMITTER_HELPERS}

machine run_subnormals_f32(min_sub: f32, max_sub: f32, min_norm: f32, half: f32, two: f32) reaches |process_authority|::StandardOutput {{
    emit_f32("f32_min_sub", min_sub);
    emit_bool("f32_is_sub_min", |float_operations|::F32::is_subnormal(min_sub));
    emit_bool("f32_is_norm_min", |float_operations|::F32::is_normal(min_norm));
    emit_f32("f32_sub_add_sub", min_sub + min_sub);
    emit_f32("f32_sub_underflow_pos", min_sub * half);
    emit_f32("f32_sub_underflow_neg", (-min_sub) * half);
    emit_f32("f32_sub_mul_2", min_sub * two);
    emit_f32("f32_norm_sub_maxsub", min_norm - max_sub);
    emit_f32("f32_norm_grad_underflow", min_norm * half);
    emit_f32("f32_norm_div_2", min_norm / two);
    emit_f32("f32_maxsub_add_minsub", max_sub + min_sub);
    // Tie-to-even in subnormal range
    let sub3: f32 = |float|::from_bits(0x00000003u32);
    let sub5: f32 = |float|::from_bits(0x00000005u32);
    let sub7: f32 = |float|::from_bits(0x00000007u32);
    emit_f32("f32_sub3_half_tie_even", sub3 * half);
    emit_f32("f32_sub5_half_tie_even", sub5 * half);
    emit_f32("f32_sub7_half_tie_even", sub7 * half);
    // Widening subnormal f32 -> f64
    emit_f64("f64_from_f32_min_sub", |float_operations|::F64::from_f32(min_sub));
    emit_f64("f64_from_f32_neg_zero", |float_operations|::F64::from_f32(-0.0f32));
}}

machine run_subnormals_f64(min_sub: f64, max_sub: f64, min_norm: f64, half: f64, two: f64) reaches |process_authority|::StandardOutput {{
    emit_f64("f64_min_sub", min_sub);
    emit_bool("f64_is_sub_min", |float_operations|::F64::is_subnormal(min_sub));
    emit_bool("f64_is_norm_min", |float_operations|::F64::is_normal(min_norm));
    emit_f64("f64_sub_add_sub", min_sub + min_sub);
    emit_f64("f64_sub_underflow_pos", min_sub * half);
    emit_f64("f64_sub_underflow_neg", (-min_sub) * half);
    emit_f64("f64_norm_sub_maxsub", min_norm - max_sub);
    emit_f64("f64_norm_grad_underflow", min_norm * half);
    emit_f64("f64_maxsub_add_minsub", max_sub + min_sub);
    let sub3: f64 = |float|::from_bits(0x0000000000000003u64);
    let sub5: f64 = |float|::from_bits(0x0000000000000005u64);
    let sub7: f64 = |float|::from_bits(0x0000000000000007u64);
    emit_f64("f64_sub3_half_tie_even", sub3 * half);
    emit_f64("f64_sub5_half_tie_even", sub5 * half);
    emit_f64("f64_sub7_half_tie_even", sub7 * half);
}}

machine narrow_tie(tag: @[u8], bits: u64) reaches |process_authority|::StandardOutput {{
    let value: f64 = |float|::from_bits(bits);
    emit_f32(tag, |float_operations|::F32::from_f64(value));
}}

machine entry_start() reaches |process_exit|::ProcessExit + |process_authority|::StandardOutput {{
    run_subnormals_f32(
        |float|::min_positive_subnormal::<f32>(),
        |float|::max_subnormal::<f32>(),
        |float|::min_positive_normal::<f32>(),
        0.5f32,
        2.0f32
    );
    run_subnormals_f64(
        |float|::min_positive_subnormal::<f64>(),
        |float|::max_subnormal::<f64>(),
        |float|::min_positive_normal::<f64>(),
        0.5f64,
        2.0f64
    );

    // f64 -> f32 round-to-nearest-even ties (normal, subnormal, overflow, signed zero)
    narrow_tie("n_1_tie_even", 0x3FF0000010000000u64);
    narrow_tie("n_1_above_tie", 0x3FF0000010000001u64);
    narrow_tie("n_1_odd_tie", 0x3FF0000030000000u64);
    narrow_tie("n_1_even2_tie", 0x3FF0000050000000u64);
    narrow_tie("n_1_odd3_tie", 0x3FF0000070000000u64);
    narrow_tie("n_sub_half_tie_zero", 0x3690000000000000u64);
    narrow_tie("n_sub_half_above", 0x3690000000000001u64);
    narrow_tie("n_sub_1p5_tie_even", 0x36A8000000000000u64);
    narrow_tie("n_sub_2p5_tie_even", 0x36B4000000000000u64);
    narrow_tie("n_sub_neg_half_nz", 0xB690000000000000u64);
    narrow_tie("n_max_exact", 0x47EFFFFFE0000000u64);
    narrow_tie("n_max_below_tie", 0x47EFFFFFEFFFFFFFu64);
    narrow_tie("n_max_tie_inf", 0x47EFFFFFF0000000u64);
    narrow_tie("n_neg_zero", 0x8000000000000000u64);
    narrow_tie("n_pinf", 0x7FF0000000000000u64);
    narrow_tie("n_ninf", 0xFFF0000000000000u64);

    |process_exit|::ProcessExit::exit_process(0);
}}
"#
    );

    run_torture_case(
        "ieee754_subnormals_ties",
        &main_omg,
        &[
            ("f32_min_sub", "00000001"),
            ("f32_is_sub_min", "1"),
            ("f32_is_norm_min", "1"),
            ("f32_sub_add_sub", "00000002"),
            ("f32_sub_underflow_pos", "00000000"),
            ("f32_sub_underflow_neg", "80000000"),
            ("f32_sub_mul_2", "00000002"),
            ("f32_norm_sub_maxsub", "00000001"),
            ("f32_norm_grad_underflow", "00400000"),
            ("f32_norm_div_2", "00400000"),
            ("f32_maxsub_add_minsub", "00800000"),
            ("f32_sub3_half_tie_even", "00000002"),
            ("f32_sub5_half_tie_even", "00000002"),
            ("f32_sub7_half_tie_even", "00000004"),
            ("f64_from_f32_min_sub", "36A0000000000000"),
            ("f64_from_f32_neg_zero", "8000000000000000"),
            ("f64_min_sub", "0000000000000001"),
            ("f64_is_sub_min", "1"),
            ("f64_is_norm_min", "1"),
            ("f64_sub_add_sub", "0000000000000002"),
            ("f64_sub_underflow_pos", "0000000000000000"),
            ("f64_sub_underflow_neg", "8000000000000000"),
            ("f64_norm_sub_maxsub", "0000000000000001"),
            ("f64_norm_grad_underflow", "0008000000000000"),
            ("f64_maxsub_add_minsub", "0010000000000000"),
            ("f64_sub3_half_tie_even", "0000000000000002"),
            ("f64_sub5_half_tie_even", "0000000000000002"),
            ("f64_sub7_half_tie_even", "0000000000000004"),
            ("n_1_tie_even", "3F800000"),
            ("n_1_above_tie", "3F800001"),
            ("n_1_odd_tie", "3F800002"),
            ("n_1_even2_tie", "3F800002"),
            ("n_1_odd3_tie", "3F800004"),
            ("n_sub_half_tie_zero", "00000000"),
            ("n_sub_half_above", "00000001"),
            ("n_sub_1p5_tie_even", "00000002"),
            ("n_sub_2p5_tie_even", "00000002"),
            ("n_sub_neg_half_nz", "80000000"),
            ("n_max_exact", "7F7FFFFF"),
            ("n_max_below_tie", "7F7FFFFF"),
            ("n_max_tie_inf", "7F800000"),
            ("n_neg_zero", "80000000"),
            ("n_pinf", "7F800000"),
            ("n_ninf", "FF800000"),
        ],
    );
}

#[test]
fn float_integer_boundary_conversions_bit_exact_native_equals_psi() {
    let saturating_machines: String = [
        ("i8", "I8", "f32"),
        ("i8", "I8", "f64"),
        ("u8", "U8", "f32"),
        ("u8", "U8", "f64"),
        ("i16", "I16", "f32"),
        ("u16", "U16", "f64"),
        ("i32", "I32", "f32"),
        ("i32", "I32", "f64"),
        ("u32", "U32", "f32"),
        ("u32", "U32", "f64"),
        ("i64", "I64", "f32"),
        ("i64", "I64", "f64"),
        ("u64", "U64", "f32"),
        ("u64", "U64", "f64"),
    ]
    .into_iter()
    .map(|(integer_type, module_name, float_type)| {
        format!(
            "machine sat_{integer_type}_{float_type}(v: {float_type}) -> {integer_type} {{\n\
                 let r: {integer_type} in |numeric_policy|::Saturating = |float_operations|::{module_name}::from_{float_type}(v);\n\
                 r as - |numeric_policy|::Saturating\n\
             }}\n"
        )
    })
    .collect();
    let main_omg = format!(
        r#"use {{omega}}/language/core/authority/process_authority.omg;
use {{omega}}/language/core/float/float.omg;
use {{omega}}/language/core/float/float_operations.omg;
use {{omega}}/language/core/numeric/numeric_policy.omg;
use {{omega}}/language/core/process/process_exit.omg;
use {{system}}/console/console.omg;
{HEX_EMITTER_HELPERS}
{saturating_machines}

machine test_int_to_float_runtime(
    v_i8_min: i8, v_i8_max: i8, v_u8_max: u8,
    v_i16_min: i16, v_u16_max: u16,
    v_i32_2p24p1: i32, v_i32_2p24p3: i32, v_i32_min: i32, v_i32_max: i32,
    v_u32_max: u32,
    v_i64_min: i64, v_i64_2p53p1: i64, v_i64_2p53p3: i64, v_i64_max: i64,
    v_u64_2p63: u64, v_u64_2p63_tie: u64, v_u64_2p63_above: u64, v_u64_2p63_odd_tie: u64, v_u64_max: u64
) reaches |process_authority|::StandardOutput {{
    emit_f32("f32_i8_min", |float_operations|::F32::from_i8(v_i8_min));
    emit_f32("f32_i8_max", |float_operations|::F32::from_i8(v_i8_max));
    emit_f32("f32_u8_max", |float_operations|::F32::from_u8(v_u8_max));
    emit_f64("f64_i8_min", |float_operations|::F64::from_i8(v_i8_min));
    emit_f64("f64_u8_max", |float_operations|::F64::from_u8(v_u8_max));
    emit_f32("f32_i16_min", |float_operations|::F32::from_i16(v_i16_min));
    emit_f64("f64_u16_max", |float_operations|::F64::from_u16(v_u16_max));
    emit_f32("f32_i32_2p24p1", |float_operations|::F32::from_i32(v_i32_2p24p1));
    emit_f32("f32_i32_2p24p3", |float_operations|::F32::from_i32(v_i32_2p24p3));
    emit_f32("f32_i32_min", |float_operations|::F32::from_i32(v_i32_min));
    emit_f32("f32_i32_max", |float_operations|::F32::from_i32(v_i32_max));
    emit_f64("f64_i32_max", |float_operations|::F64::from_i32(v_i32_max));
    emit_f32("f32_u32_max", |float_operations|::F32::from_u32(v_u32_max));
    emit_f64("f64_u32_max", |float_operations|::F64::from_u32(v_u32_max));
    emit_f32("f32_i64_min", |float_operations|::F32::from_i64(v_i64_min));
    emit_f64("f64_i64_min", |float_operations|::F64::from_i64(v_i64_min));
    emit_f64("f64_i64_2p53p1", |float_operations|::F64::from_i64(v_i64_2p53p1));
    emit_f64("f64_i64_2p53p3", |float_operations|::F64::from_i64(v_i64_2p53p3));
    emit_f32("f32_i64_max", |float_operations|::F32::from_i64(v_i64_max));
    emit_f64("f64_i64_max", |float_operations|::F64::from_i64(v_i64_max));
    emit_f32("f32_u64_2p63", |float_operations|::F32::from_u64(v_u64_2p63));
    emit_f64("f64_u64_2p63", |float_operations|::F64::from_u64(v_u64_2p63));
    emit_f64("f64_u64_2p63_tie", |float_operations|::F64::from_u64(v_u64_2p63_tie));
    emit_f64("f64_u64_2p63_above", |float_operations|::F64::from_u64(v_u64_2p63_above));
    emit_f64("f64_u64_2p63_odd_tie", |float_operations|::F64::from_u64(v_u64_2p63_odd_tie));
    emit_f32("f32_u64_max", |float_operations|::F32::from_u64(v_u64_max));
    emit_f64("f64_u64_max", |float_operations|::F64::from_u64(v_u64_max));
}}

machine test_float_to_int_runtime(nan32: f32, pinf32: f32, ninf32: f32, nan64: f64, pinf64: f64, ninf64: f64) reaches |process_authority|::StandardOutput {{
    emit_i32_hex("si8_f32_m128", sat_i8_f32(-128.0f32) as i32);
    emit_i32_hex("si8_f32_127", sat_i8_f32(127.0f32) as i32);
    emit_i32_hex("si8_f32_128", sat_i8_f32(128.0f32) as i32);
    emit_i32_hex("si8_f32_m129", sat_i8_f32(-129.0f32) as i32);
    emit_i32_hex("si8_f32_nan", sat_i8_f32(nan32) as i32);
    emit_i32_hex("si8_f64_ninf", sat_i8_f64(ninf64) as i32);
    emit_i32_hex("si8_f64_pinf", sat_i8_f64(pinf64) as i32);

    emit_u32_hex("su8_f32_nz", sat_u8_f32(-0.0f32) as u32);
    emit_u32_hex("su8_f32_255", sat_u8_f32(255.0f32) as u32);
    emit_u32_hex("su8_f32_256", sat_u8_f32(256.0f32) as u32);
    emit_u32_hex("su8_f32_m1", sat_u8_f32(-1.0f32) as u32);
    emit_u32_hex("su8_f64_nan", sat_u8_f64(nan64) as u32);
    emit_u32_hex("su8_f64_pinf", sat_u8_f64(pinf64) as u32);

    emit_i32_hex("si16_f32_m32768", sat_i16_f32(-32768.0f32) as i32);
    emit_u32_hex("su16_f64_65535", sat_u16_f64(65535.0f64) as u32);
    emit_u32_hex("su16_f64_65536", sat_u16_f64(65536.0f64) as u32);

    emit_i32_hex("si32_f32_min", sat_i32_f32(-2147483648.0f32));
    emit_i32_hex("si32_f32_2p31", sat_i32_f32(2147483648.0f32));
    emit_i32_hex("si32_f64_max", sat_i32_f64(2147483647.0f64));
    emit_i32_hex("si32_f64_nan", sat_i32_f64(nan64));
    emit_u32_hex("su32_f32_2p31", sat_u32_f32(2147483648.0f32));
    emit_u32_hex("su32_f64_max", sat_u32_f64(4294967295.0f64));
    emit_u32_hex("su32_f64_2p32", sat_u32_f64(4294967296.0f64));
    emit_u32_hex("su32_f32_m0p5", sat_u32_f32(-0.5f32));

    emit_i64_hex("si64_f32_min", sat_i64_f32(-9223372036854775808.0f32));
    emit_i64_hex("si64_f32_2p63", sat_i64_f32(9223372036854775808.0f32));
    emit_i64_hex("si64_f64_min", sat_i64_f64(-9223372036854775808.0f64));
    emit_i64_hex("si64_f64_below_2p63", sat_i64_f64(9223372036854774784.0f64));
    emit_i64_hex("si64_f64_2p63", sat_i64_f64(9223372036854775808.0f64));
    emit_i64_hex("si64_f64_nan", sat_i64_f64(nan64));
    emit_i64_hex("si64_f64_ninf", sat_i64_f64(ninf64));
    emit_i64_hex("si64_f64_pinf", sat_i64_f64(pinf64));

    emit_u64_hex("su64_f32_2p63", sat_u64_f32(9223372036854775808.0f32));
    emit_u64_hex("su64_f32_2p64", sat_u64_f32(18446744073709551616.0f32));
    emit_u64_hex("su64_f64_below_2p64", sat_u64_f64(18446744073709549568.0f64));
    emit_u64_hex("su64_f64_2p64", sat_u64_f64(18446744073709551616.0f64));
    emit_u64_hex("su64_f64_nz", sat_u64_f64(-0.0f64));
    emit_u64_hex("su64_f64_m0p5", sat_u64_f64(-0.5f64));
    emit_u64_hex("su64_f64_nan", sat_u64_f64(nan64));
    emit_u64_hex("su64_f64_ninf", sat_u64_f64(ninf64));
    emit_u64_hex("su64_f64_pinf", sat_u64_f64(pinf64));
}}

machine entry_start() reaches |process_exit|::ProcessExit + |process_authority|::StandardOutput {{
    test_int_to_float_runtime(
        -128i8, 127i8, 255u8,
        -32768i16, 65535u16,
        16777217i32, 16777219i32, -2147483648i32, 2147483647i32,
        4294967295u32,
        -9223372036854775808i64, 9007199254740993i64, 9007199254740995i64, 9223372036854775807i64,
        9223372036854775808u64, 9223372036854776832u64, 9223372036854776833u64, 9223372036854778880u64, 18446744073709551615u64
    );
    test_float_to_int_runtime(
        |float|::quiet_nan::<f32>(),
        |float|::infinity::<f32>(),
        |float|::negative_infinity::<f32>(),
        |float|::quiet_nan::<f64>(),
        |float|::infinity::<f64>(),
        |float|::negative_infinity::<f64>()
    );
    |process_exit|::ProcessExit::exit_process(0);
}}
"#
    );

    run_torture_case(
        "ieee754_int_conv",
        &main_omg,
        &[
            ("f32_i8_min", "C3000000"),
            ("f32_i8_max", "42FE0000"),
            ("f32_u8_max", "437F0000"),
            ("f64_i8_min", "C060000000000000"),
            ("f64_u8_max", "406FE00000000000"),
            ("f32_i16_min", "C7000000"),
            ("f64_u16_max", "40EFFFE000000000"),
            ("f32_i32_2p24p1", "4B800000"),
            ("f32_i32_2p24p3", "4B800002"),
            ("f32_i32_min", "CF000000"),
            ("f32_i32_max", "4F000000"),
            ("f64_i32_max", "41DFFFFFFFC00000"),
            ("f32_u32_max", "4F800000"),
            ("f64_u32_max", "41EFFFFFFFE00000"),
            ("f32_i64_min", "DF000000"),
            ("f64_i64_min", "C3E0000000000000"),
            ("f64_i64_2p53p1", "4340000000000000"),
            ("f64_i64_2p53p3", "4340000000000002"),
            ("f32_i64_max", "5F000000"),
            ("f64_i64_max", "43E0000000000000"),
            ("f32_u64_2p63", "5F000000"),
            ("f64_u64_2p63", "43E0000000000000"),
            ("f64_u64_2p63_tie", "43E0000000000000"),
            ("f64_u64_2p63_above", "43E0000000000001"),
            ("f64_u64_2p63_odd_tie", "43E0000000000002"),
            ("f32_u64_max", "5F800000"),
            ("f64_u64_max", "43F0000000000000"),
            ("si8_f32_m128", "FFFFFF80"),
            ("si8_f32_127", "0000007F"),
            ("si8_f32_128", "0000007F"),
            ("si8_f32_m129", "FFFFFF80"),
            ("si8_f32_nan", "00000000"),
            ("si8_f64_ninf", "FFFFFF80"),
            ("si8_f64_pinf", "0000007F"),
            ("su8_f32_nz", "00000000"),
            ("su8_f32_255", "000000FF"),
            ("su8_f32_256", "000000FF"),
            ("su8_f32_m1", "00000000"),
            ("su8_f64_nan", "00000000"),
            ("su8_f64_pinf", "000000FF"),
            ("si16_f32_m32768", "FFFF8000"),
            ("su16_f64_65535", "0000FFFF"),
            ("su16_f64_65536", "0000FFFF"),
            ("si32_f32_min", "80000000"),
            ("si32_f32_2p31", "7FFFFFFF"),
            ("si32_f64_max", "7FFFFFFF"),
            ("si32_f64_nan", "00000000"),
            ("su32_f32_2p31", "80000000"),
            ("su32_f64_max", "FFFFFFFF"),
            ("su32_f64_2p32", "FFFFFFFF"),
            ("su32_f32_m0p5", "00000000"),
            ("si64_f32_min", "8000000000000000"),
            ("si64_f32_2p63", "7FFFFFFFFFFFFFFF"),
            ("si64_f64_min", "8000000000000000"),
            ("si64_f64_below_2p63", "7FFFFFFFFFFFFC00"),
            ("si64_f64_2p63", "7FFFFFFFFFFFFFFF"),
            ("si64_f64_nan", "0000000000000000"),
            ("si64_f64_ninf", "8000000000000000"),
            ("si64_f64_pinf", "7FFFFFFFFFFFFFFF"),
            ("su64_f32_2p63", "8000000000000000"),
            ("su64_f32_2p64", "FFFFFFFFFFFFFFFF"),
            ("su64_f64_below_2p64", "FFFFFFFFFFFFF800"),
            ("su64_f64_2p64", "FFFFFFFFFFFFFFFF"),
            ("su64_f64_nz", "0000000000000000"),
            ("su64_f64_m0p5", "0000000000000000"),
            ("su64_f64_nan", "0000000000000000"),
            ("su64_f64_ninf", "0000000000000000"),
            ("su64_f64_pinf", "FFFFFFFFFFFFFFFF"),
        ],
    );
}

#[test]
fn algebraic_traps_fma_directed_rounding_and_vector_loop_native_equals_psi() {
    let algebraic_traps: String = ["f32", "f64"]
        .into_iter()
        .map(|float_type| {
            format!(
                "machine algebraic_traps_{float_type}(nz: {float_type}, pz: {float_type}, pinf: {float_type}, nan: {float_type}, neg_one: {float_type}) reaches |process_authority|::StandardOutput {{\n\
                     emit_{float_type}(\"alg_{float_type}_nz_add_0\", nz + 0.0{float_type});\n\
                     emit_{float_type}(\"alg_{float_type}_nz_sub_0\", nz - 0.0{float_type});\n\
                     emit_{float_type}(\"alg_{float_type}_pz_add_nz\", pz + (-0.0{float_type}));\n\
                     emit_{float_type}(\"alg_{float_type}_nz_add_nz\", nz + (-0.0{float_type}));\n\
                     emit_{float_type}_canon_nan(\"alg_{float_type}_inf_sub_self\", pinf - pinf);\n\
                     emit_{float_type}_canon_nan(\"alg_{float_type}_nan_sub_self\", nan - nan);\n\
                     emit_{float_type}(\"alg_{float_type}_nz_sub_self\", nz - nz);\n\
                     emit_{float_type}(\"alg_{float_type}_n1_mul_0\", neg_one * 0.0{float_type});\n\
                     emit_{float_type}_canon_nan(\"alg_{float_type}_inf_mul_0\", pinf * 0.0{float_type});\n\
                     emit_{float_type}(\"alg_{float_type}_nz_mul_1\", nz * 1.0{float_type});\n\
                     emit_{float_type}(\"alg_{float_type}_nz_div_1\", nz / 1.0{float_type});\n\
                     emit_{float_type}_canon_nan(\"alg_{float_type}_0_div_0\", pz / pz);\n\
                     emit_{float_type}_canon_nan(\"alg_{float_type}_inf_div_inf\", pinf / pinf);\n\
                     emit_{float_type}(\"alg_{float_type}_dneg_pz\", -(-pz));\n\
                     emit_{float_type}(\"alg_{float_type}_dneg_nz\", -(-nz));\n\
                     emit_{float_type}(\"alg_{float_type}_cst_neg_expr\", -(0.0{float_type} + 0.0{float_type}));\n\
                 }}\n"
            )
        })
        .collect();
    let main_omg = format!(
        r#"use {{omega}}/language/core/authority/process_authority.omg;
use {{omega}}/language/core/float/float.omg;
use {{omega}}/language/core/float/float_operations.omg;
use {{omega}}/language/core/process/process_exit.omg;
use {{system}}/console/console.omg;
{HEX_EMITTER_HELPERS}
{algebraic_traps}

machine test_fma_and_directed_rounding(pz32: f32, nz32: f32, max32: f32, min_sub32: f32, pz64: f64, nz64: f64, max64: f64, min_sub64: f64) reaches |process_authority|::StandardOutput {{
    // FMA signed zero & overflow-free cancellation
    emit_f32("fma_f32_pz_pz_nz", |float_operations|::F32::fused_multiply_add(pz32, pz32, nz32));
    emit_f32("fma_f32_nz_pz_nz", |float_operations|::F32::fused_multiply_add(nz32, pz32, nz32));
    emit_f32("fma_f32_max_no_ovf", |float_operations|::F32::fused_multiply_add(max32, 2.0f32, -max32));
    emit_f64("fma_f64_pz_pz_nz", |float_operations|::F64::fused_multiply_add(pz64, pz64, nz64));
    emit_f64("fma_f64_nz_pz_nz", |float_operations|::F64::fused_multiply_add(nz64, pz64, nz64));
    emit_f64("fma_f64_max_no_ovf", |float_operations|::F64::fused_multiply_add(max64, 2.0f64, -max64));

    // Directed rounding: round-toward-negative produces -0.0 on exact zero sum/diff!
    emit_f32("dr_f32_add_neg_zero", |float_operations|::F32::add_toward_negative(pz32, nz32));
    emit_f32("dr_f32_sub_neg_1_1", |float_operations|::F32::subtract_toward_negative(1.0f32, 1.0f32));
    emit_f32("dr_f32_add_pos_1_sub", |float_operations|::F32::add_toward_positive(1.0f32, min_sub32));
    emit_f32("dr_f32_add_zero_1_sub", |float_operations|::F32::add_toward_zero(1.0f32, min_sub32));
    emit_f64("dr_f64_add_neg_zero", |float_operations|::F64::add_toward_negative(pz64, nz64));
    emit_f64("dr_f64_sub_neg_1_1", |float_operations|::F64::subtract_toward_negative(1.0f64, 1.0f64));
    emit_f64("dr_f64_add_pos_1_sub", |float_operations|::F64::add_toward_positive(1.0f64, min_sub64));
    emit_f64("dr_f64_add_zero_1_sub", |float_operations|::F64::add_toward_zero(1.0f64, min_sub64));
}}

machine test_vector_loop() reaches |process_authority|::StandardOutput {{
    mutable lhs: [f32; 8] = [
        0.0f32,
        -0.0f32,
        |float|::infinity::<f32>(),
        |float|::negative_infinity::<f32>(),
        |float|::quiet_nan::<f32>(),
        |float|::min_positive_subnormal::<f32>(),
        |float|::max_subnormal::<f32>(),
        -1.0f32
    ];
    mutable rhs: [f32; 8] = [
        -0.0f32,
        -0.0f32,
        |float|::negative_infinity::<f32>(),
        -1.0f32,
        1.0f32,
        |float|::min_positive_subnormal::<f32>(),
        |float|::min_positive_subnormal::<f32>(),
        0.0f32
    ];
    mutable out: [f32; 8];
    add_loop(@lhs, @rhs, @mutable out, 0u64);
    emit_f32_canon_nan("vec_0", out[0]);
    emit_f32_canon_nan("vec_1", out[1]);
    emit_f32_canon_nan("vec_2", out[2]);
    emit_f32_canon_nan("vec_3", out[3]);
    emit_f32_canon_nan("vec_4", out[4]);
    emit_f32_canon_nan("vec_5", out[5]);
    emit_f32_canon_nan("vec_6", out[6]);
    emit_f32_canon_nan("vec_7", out[7]);

    machine add_loop(a: @[f32; 8], b: @[f32; 8], dst: @mutable [f32; 8], idx: u64)
    requires idx <= 8u64
    terminates by 8u64 - idx
    {{
        transition idx < 8u64 {{
            true -> step(a, b, dst, idx),
            _ -> done()
        }}
        machine done() {{}}
        machine step(a: @[f32; 8], b: @[f32; 8], dst: @mutable [f32; 8], idx: u64)
        requires idx < 8u64
        {{
            dst[idx] = a[idx] + b[idx];
            transition {{ _ -> add_loop(a, b, dst, idx + 1u64) }}
        }}
    }}
}}

machine entry_start() reaches |process_exit|::ProcessExit + |process_authority|::StandardOutput {{
    let pz32: f32 = |float|::from_bits(0x00000000u32);
    let nz32: f32 = |float|::from_bits(0x80000000u32);
    let pz64: f64 = |float|::from_bits(0x0000000000000000u64);
    let nz64: f64 = |float|::from_bits(0x8000000000000000u64);

    algebraic_traps_f32(nz32, pz32, |float|::infinity::<f32>(), |float|::quiet_nan::<f32>(), -1.0f32);
    algebraic_traps_f64(nz64, pz64, |float|::infinity::<f64>(), |float|::quiet_nan::<f64>(), -1.0f64);
    test_fma_and_directed_rounding(
        pz32, nz32, |float|::max::<f32>(), |float|::min_positive_subnormal::<f32>(),
        pz64, nz64, |float|::max::<f64>(), |float|::min_positive_subnormal::<f64>()
    );
    test_vector_loop();
    |process_exit|::ProcessExit::exit_process(0);
}}
"#
    );

    run_torture_case(
        "ieee754_alg_fma_dr_vec",
        &main_omg,
        &[
            ("alg_f32_nz_add_0", "00000000"),
            ("alg_f32_nz_sub_0", "80000000"),
            ("alg_f32_pz_add_nz", "00000000"),
            ("alg_f32_nz_add_nz", "80000000"),
            ("alg_f32_inf_sub_self", "7FC00000"),
            ("alg_f32_nan_sub_self", "7FC00000"),
            ("alg_f32_nz_sub_self", "00000000"),
            ("alg_f32_n1_mul_0", "80000000"),
            ("alg_f32_inf_mul_0", "7FC00000"),
            ("alg_f32_nz_mul_1", "80000000"),
            ("alg_f32_nz_div_1", "80000000"),
            ("alg_f32_0_div_0", "7FC00000"),
            ("alg_f32_inf_div_inf", "7FC00000"),
            ("alg_f32_dneg_pz", "00000000"),
            ("alg_f32_dneg_nz", "80000000"),
            ("alg_f32_cst_neg_expr", "80000000"),
            ("alg_f64_nz_add_0", "0000000000000000"),
            ("alg_f64_nz_sub_0", "8000000000000000"),
            ("alg_f64_pz_add_nz", "0000000000000000"),
            ("alg_f64_nz_add_nz", "8000000000000000"),
            ("alg_f64_inf_sub_self", "7FF8000000000000"),
            ("alg_f64_nan_sub_self", "7FF8000000000000"),
            ("alg_f64_nz_sub_self", "0000000000000000"),
            ("alg_f64_n1_mul_0", "8000000000000000"),
            ("alg_f64_inf_mul_0", "7FF8000000000000"),
            ("alg_f64_nz_mul_1", "8000000000000000"),
            ("alg_f64_nz_div_1", "8000000000000000"),
            ("alg_f64_0_div_0", "7FF8000000000000"),
            ("alg_f64_inf_div_inf", "7FF8000000000000"),
            ("alg_f64_dneg_pz", "0000000000000000"),
            ("alg_f64_dneg_nz", "8000000000000000"),
            ("alg_f64_cst_neg_expr", "8000000000000000"),
            ("fma_f32_pz_pz_nz", "00000000"),
            ("fma_f32_nz_pz_nz", "80000000"),
            ("fma_f32_max_no_ovf", "7F7FFFFF"),
            ("fma_f64_pz_pz_nz", "0000000000000000"),
            ("fma_f64_nz_pz_nz", "8000000000000000"),
            ("fma_f64_max_no_ovf", "7FEFFFFFFFFFFFFF"),
            ("dr_f32_add_neg_zero", "80000000"),
            ("dr_f32_sub_neg_1_1", "80000000"),
            ("dr_f32_add_pos_1_sub", "3F800001"),
            ("dr_f32_add_zero_1_sub", "3F800000"),
            ("dr_f64_add_neg_zero", "8000000000000000"),
            ("dr_f64_sub_neg_1_1", "8000000000000000"),
            ("dr_f64_add_pos_1_sub", "3FF0000000000001"),
            ("dr_f64_add_zero_1_sub", "3FF0000000000000"),
            ("vec_0", "00000000"),
            ("vec_1", "80000000"),
            ("vec_2", "7FC00000"),
            ("vec_3", "FF800000"),
            ("vec_4", "7FC00000"),
            ("vec_5", "00000002"),
            ("vec_6", "00800000"),
            ("vec_7", "BF800000"),
        ],
    );
}
