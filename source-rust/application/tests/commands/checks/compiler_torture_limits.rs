// Deterministic multi-axis compiler torture and limit suite exercising:
// 1. Numeric and bitwidth extremes (`u1..u64`, `i1..i64`, exact/wrapping/saturating/trapping, shifts, casts)
// 2. Structural and CFG scale extremes (64-field records, 16-level nesting, 32-variant sums, 220+ block CFGs, 36-param machines, ranked mutual recursion)
// 3. Multi-package 4-way diamond (`app -> {left, right} -> shared`), discovery-order permutations, package review audit, and `--emit-psi` -> `psi inspect` -> `--trusted-artifact` reopen
// 4. Negative soundness torture (overflow, OOB, overlapping `@mutable` borrow, use-after-move, unranked cycles, missing service reach)

#[path = "../../support/build_manifest.rs"]
mod build_manifest;
#[path = "../../support/project.rs"]
mod project;

use platform_custody::temporary_directory::TemporaryDirectory;
use std::fmt::Write as _;
use std::path::Path;
use std::process::{Command, Output};

fn omega_with_library(working_directory: &Path) -> Command {
    let mut command = project::omega_command(working_directory);
    command.env("OMEGA_LIBRARY_ROOT", project::library_root_directory());
    command
}

fn format_output_report(output: &Output) -> String {
    format!(
        "status: {:?}\nstdout:\n{}\nstderr:\n{}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    )
}

fn assert_silent_omega_succeeds(working_directory: &Path, arguments: &[&str], context: &str) {
    let output = omega_with_library(working_directory)
        .args(arguments)
        .output()
        .expect("omega executes");
    assert!(
        output.status.success(),
        "{context} failed:\n{}",
        format_output_report(&output)
    );
    assert!(
        output.stdout.is_empty() && output.stderr.is_empty(),
        "{context} produced unexpected output:\n{}",
        format_output_report(&output)
    );
}

fn assert_validated_native_psi_agreement(
    case_name: &str,
    files: &[(&str, &str)],
    entry_file: &str,
) {
    let psi_directory = project::stage(&format!("torture-psi-{case_name}"), files);
    assert_silent_omega_succeeds(
        psi_directory.path(),
        &["run", entry_file],
        &format!("[{case_name}] Psi run"),
    );

    let native_directory = project::stage(&format!("torture-native-{case_name}"), files);
    let mut command = omega_with_library(native_directory.path());
    command.args(["build", "--every-validator", entry_file]);
    let built_program = project::build_and_run_command(&mut command);
    assert!(
        built_program.compiler.status.success(),
        "[{case_name}] native build with --every-validator failed:\n{}",
        format_output_report(&built_program.compiler)
    );
    assert!(
        !built_program.report.contains("failed"),
        "[{case_name}] validator reported failure in build report:\n{}",
        built_program.report
    );
    let execution = built_program.execution.expect("native executable ran");
    assert!(
        execution.status.success(),
        "[{case_name}] native execution failed:\n{}",
        format_output_report(&execution)
    );
    assert!(
        execution.stdout.is_empty() && execution.stderr.is_empty(),
        "[{case_name}] native vs Psi output mismatch:\n{}",
        format_output_report(&execution)
    );
}

fn assert_validated_trap_agreement(case_name: &str, source: &str) {
    let psi_directory = project::stage(
        &format!("torture-trap-psi-{case_name}"),
        &[("main.omg", source)],
    );
    let psi_output = omega_with_library(psi_directory.path())
        .args(["run", "main.omg"])
        .output()
        .expect("omega run executes");
    assert!(
        !psi_output.status.success(),
        "[{case_name}] expected Psi trap (non-zero), got success:\n{}",
        format_output_report(&psi_output)
    );

    let native_directory = project::stage(
        &format!("torture-trap-nat-{case_name}"),
        &[("main.omg", source)],
    );
    let mut command = omega_with_library(native_directory.path());
    command.args(["build", "--every-validator", "main.omg"]);
    let built_program = project::build_and_run_command(&mut command);
    assert!(
        built_program.compiler.status.success(),
        "[{case_name}] expected trapping program to compile cleanly with --every-validator:\n{}",
        format_output_report(&built_program.compiler)
    );
    let execution = built_program.execution.expect("native executable ran");
    assert!(
        !execution.status.success(),
        "[{case_name}] expected native trap (non-zero), got exit 0:\n{}",
        format_output_report(&execution)
    );
}

fn assert_sound_rejection(case_name: &str, source: &str, expected_diagnostic_fragment: &str) {
    let scratch_directory =
        project::stage(&format!("torture-neg-{case_name}"), &[("main.omg", source)]);
    for arguments in [
        &["--check", "main.omg"][..],
        &["build", "--every-validator", "main.omg"][..],
    ] {
        let output = omega_with_library(scratch_directory.path())
            .args(arguments)
            .output()
            .expect("omega runs on negative fixture");
        let combined = format_output_report(&output);
        let command_label = arguments.join(" ");
        assert!(
            !output.status.success(),
            "[{case_name}] SOUNDNESS BUG: invalid program was ACCEPTED by `omega {command_label}`!\n{combined}"
        );
        assert_ne!(
            output.status.code(),
            Some(3),
            "[{case_name}] ICE / InternalFailure (exit 3) on `omega {command_label}`:\n{combined}"
        );
        assert!(
            output.status.code().is_some(),
            "[{case_name}] Compiler crashed with signal on `omega {command_label}`:\n{combined}"
        );
        let lowercase = combined.to_ascii_lowercase();
        assert!(
            !lowercase.contains("panicked at")
                && !lowercase.contains("internalfailure")
                && !lowercase.contains("internal compiler error"),
            "[{case_name}] ICE / panic detected in output of `omega {command_label}`:\n{combined}"
        );
        assert!(
            lowercase.contains(&expected_diagnostic_fragment.to_ascii_lowercase()),
            "[{case_name}] rejected, but not for expected semantic reason `{expected_diagnostic_fragment}` on `omega {command_label}`:\n{combined}"
        );
    }
}

// ============================================================================
// AXIS 1: Numeric & bitwidth extremes
// ============================================================================

#[test]
fn axis1_unsigned_bitwidth_extremes_all_policies() {
    let widths: &[(u32, u64)] = &[
        (1, 1),
        (7, 127),
        (8, 255),
        (13, 8191),
        (16, 65535),
        (31, 2147483647),
        (32, 4294967295),
        (63, 9223372036854775807),
        (64, 18446744073709551615),
    ];

    let mut source = String::new();
    let mut check_calls = Vec::new();

    for &(bit_width, max_value) in widths {
        let type_name = format!("u{bit_width}");
        let max_minus_one = max_value - 1;
        let top_shift = bit_width - 1;
        let top_bit_value: u64 = 1u64 << top_shift;

        writeln!(
            source,
            r#"
machine wrap_u{bit_width}(zero: {type_name}, one: {type_name}, max_m1: {type_name}, max_v: {type_name}, s0: u64, sh: u64, sw: u64) -> bool8
    requires one != 0{type_name}
{{
    let a1: {type_name} = max_v +% one;
    let a2: {type_name} = zero -% one;
    let a3: {type_name} = max_v *% one;
    let a4: {type_name} = max_m1 +% one;
    let a5: {type_name} = max_v /% one;
    let a6: {type_name} = max_v %% one;
    let sh0: {type_name} = one <<% s0;
    let sh_hi: {type_name} = one <<% sh;
    let sh_w: {type_name} = one <<% sw;
    let sr_hi: {type_name} = sh_hi >>% sh;
    let sr_w: {type_name} = max_v >>% sw;
    a1 == 0{type_name} && a2 == {max_value}{type_name} && a3 == {max_value}{type_name}
        && a4 == {max_value}{type_name} && a5 == {max_value}{type_name} && a6 == 0{type_name}
        && sh0 == 1{type_name} && sh_hi == {top_bit_value}{type_name} && sh_w == 1{type_name}
        && sr_hi == 1{type_name} && sr_w == {max_value}{type_name}
}}
machine sat_u{bit_width}(zero: {type_name}, one: {type_name}, max_m1: {type_name}, max_v: {type_name}, s0: u64, sh: u64) -> bool8
    requires s0 < {bit_width}u64
    requires sh < {bit_width}u64
{{
    let a1: {type_name} = max_v +| one;
    let a2: {type_name} = zero -| one;
    let a3: {type_name} = max_v *| max_v;
    let a4: {type_name} = max_m1 +| one;
    let sh0: {type_name} = one <<| s0;
    let sh_hi: {type_name} = one <<| sh;
    let sr_hi: {type_name} = max_v >>| sh;
    a1 == {max_value}{type_name} && a2 == 0{type_name} && a3 == {max_value}{type_name}
        && a4 == {max_value}{type_name} && sh0 == 1{type_name} && sh_hi == {top_bit_value}{type_name}
        && sr_hi == 1{type_name}
}}
machine exact_u{bit_width}(zero: {type_name}, one: {type_name}, max_m1: {type_name}, max_v: {type_name}, s0: u64, sh: u64) -> bool8
    requires max_m1 <= {max_minus_one}{type_name}
    requires one == 1{type_name}
    requires zero == 0{type_name}
    requires max_v == {max_value}{type_name}
    requires s0 == 0u64
    requires sh == {top_shift}u64
{{
    let a1: {type_name} = max_m1 + one;
    let a2: {type_name} = max_v - one;
    let a3: {type_name} = max_v * one;
    let a4: {type_name} = max_v / one;
    let a5: {type_name} = max_v % one;
    let sh0: {type_name} = one << s0;
    let sh_hi: {type_name} = one << sh;
    let sr_hi: {type_name} = sh_hi >> sh;
    a1 == {max_value}{type_name} && a2 == {max_minus_one}{type_name} && a3 == {max_value}{type_name}
        && a4 == {max_value}{type_name} && a5 == 0{type_name} && sh0 == 1{type_name}
        && sh_hi == {top_bit_value}{type_name} && sr_hi == 1{type_name}
}}
machine trap_ok_u{bit_width}(zero: {type_name}, one: {type_name}, max_m1: {type_name}, max_v: {type_name}, s0: u64, sh: u64) -> bool8
    crashes? Trap
{{
    let a1: {type_name} = max_m1 +! one;
    let a2: {type_name} = max_v -! one;
    let a3: {type_name} = max_v *! one;
    let a4: {type_name} = max_v /! one;
    let a5: {type_name} = max_v %! one;
    let sh0: {type_name} = one <<! s0;
    let sh_hi: {type_name} = one <<! sh;
    let sr_hi: {type_name} = sh_hi >>! sh;
    a1 == {max_value}{type_name} && a2 == {max_minus_one}{type_name} && a3 == {max_value}{type_name}
        && a4 == {max_value}{type_name} && a5 == 0{type_name} && sh0 == 1{type_name}
        && sh_hi == {top_bit_value}{type_name} && sr_hi == 1{type_name}
}}
"#
        )
        .unwrap();

        let shared_arguments = format!(
            "0{type_name}, 1{type_name}, {max_minus_one}{type_name}, {max_value}{type_name}, 0u64, {top_shift}u64"
        );
        check_calls.push(format!(
            "wrap_u{bit_width}({shared_arguments}, {bit_width}u64)"
        ));
        for prefix in ["sat", "exact", "trap_ok"] {
            check_calls.push(format!("{prefix}_u{bit_width}({shared_arguments})"));
        }
    }

    writeln!(
        source,
        "machine main() crashes? Trap {{\n    let valid: bool8 = {};\n    transition valid {{ true -> {{}}, false -> {{ crash Trap; }}, }}\n}}",
        check_calls.join("\n        && ")
    )
    .unwrap();

    assert_validated_native_psi_agreement("axis1-unsigned", &[("main.omg", &source)], "main.omg");
}

#[test]
fn axis1_signed_bitwidth_extremes_all_policies() {
    // Include both partial-width signed integers (`i7`, `i13`, `i31`, `i63`) and byte/word widths (`i8`, `i16`, `i32`, `i64`)!
    let widths: &[(u32, i64, i64)] = &[
        (7, -64, 63),
        (8, i8::MIN as i64, i8::MAX as i64),
        (13, -4096, 4095),
        (16, i16::MIN as i64, i16::MAX as i64),
        (31, -(1i64 << 30), (1i64 << 30) - 1),
        (32, i32::MIN as i64, i32::MAX as i64),
        (63, -(1i64 << 62), (1i64 << 62) - 1),
        (64, i64::MIN, i64::MAX),
    ];

    let mut source = String::new();
    let mut check_calls = Vec::new();

    for &(bit_width, min_value, max_value) in widths {
        let type_name = format!("i{bit_width}");
        let max_minus_one = max_value - 1;
        let min_plus_one = min_value + 1;
        let top_shift = bit_width - 1;

        writeln!(
            source,
            r#"
machine wrap_i{bit_width}(zero: {type_name}, one: {type_name}, neg1: {type_name}, max_m1: {type_name}, max_v: {type_name}, min_v: {type_name}, min_p1: {type_name}, s0: u64, sh: u64, sw: u64) -> bool8
    requires neg1 != 0{type_name}
{{
    let a1: {type_name} = max_v +% one;
    let a2: {type_name} = min_v -% one;
    let a3: {type_name} = min_v /% neg1;
    let a4: {type_name} = min_v %% neg1;
    let a5: {type_name} = max_m1 +% one;
    let a6: {type_name} = min_p1 -% one;
    let sh0: {type_name} = neg1 <<% s0;
    let sh_hi: {type_name} = one <<% sh;
    let sh_w: {type_name} = one <<% sw;
    let sr_hi: {type_name} = min_v >>% sh;
    let sr_w: {type_name} = min_v >>% sw;
    a1 == {min_value}{type_name} && a2 == {max_value}{type_name} && a3 == {min_value}{type_name}
        && a4 == 0{type_name} && a5 == {max_value}{type_name} && a6 == {min_value}{type_name}
        && sh0 == -1{type_name} && sh_hi == {min_value}{type_name} && sh_w == 1{type_name}
        && sr_hi == -1{type_name} && sr_w == {min_value}{type_name}
}}
machine sat_i{bit_width}(zero: {type_name}, one: {type_name}, neg1: {type_name}, max_v: {type_name}, min_v: {type_name}, s0: u64, sh: u64) -> bool8
    requires s0 < {bit_width}u64
    requires sh < {bit_width}u64
{{
    let a1: {type_name} = max_v +| one;
    let a2: {type_name} = min_v -| one;
    let a3: {type_name} = min_v *| neg1;
    let a4: {type_name} = max_v *| max_v;
    let sh0: {type_name} = one <<| s0;
    let sh_hi: {type_name} = one <<| sh;
    let sr_hi: {type_name} = min_v >>| sh;
    a1 == {max_value}{type_name} && a2 == {min_value}{type_name} && a3 == {max_value}{type_name}
        && a4 == {max_value}{type_name} && sh0 == 1{type_name} && sh_hi == {max_value}{type_name}
        && sr_hi == -1{type_name}
}}
machine exact_i{bit_width}(one: {type_name}, neg1: {type_name}, max_m1: {type_name}, max_v: {type_name}, min_v: {type_name}, min_p1: {type_name}, s0: u64, sh: u64) -> bool8
    requires one == 1{type_name}
    requires neg1 == -1{type_name}
    requires max_m1 == {max_minus_one}{type_name}
    requires max_v == {max_value}{type_name}
    requires min_v == {min_value}{type_name}
    requires min_p1 == {min_plus_one}{type_name}
    requires s0 == 0u64
    requires sh == {top_shift}u64
{{
    let a1: {type_name} = max_m1 + one;
    let a2: {type_name} = min_p1 - one;
    let a3: {type_name} = min_p1 / neg1;
    let a4: {type_name} = max_v * one;
    let sh0: {type_name} = neg1 << s0;
    let sr_hi: {type_name} = min_v >> sh;
    a1 == {max_value}{type_name} && a2 == {min_value}{type_name} && a3 == {max_value}{type_name}
        && a4 == {max_value}{type_name} && sh0 == -1{type_name} && sr_hi == -1{type_name}
}}
machine trap_ok_i{bit_width}(one: {type_name}, neg1: {type_name}, max_m1: {type_name}, max_v: {type_name}, min_v: {type_name}, min_p1: {type_name}, s0: u64, sh: u64) -> bool8
    crashes? Trap
{{
    let a1: {type_name} = max_m1 +! one;
    let a2: {type_name} = min_p1 -! one;
    let a3: {type_name} = min_p1 /! neg1;
    let a4: {type_name} = min_p1 %! neg1;
    let sh0: {type_name} = neg1 <<! s0;
    let sr_hi: {type_name} = min_v >>! sh;
    a1 == {max_value}{type_name} && a2 == {min_value}{type_name} && a3 == {max_value}{type_name}
        && a4 == 0{type_name} && sh0 == -1{type_name} && sr_hi == -1{type_name}
}}
"#
        )
        .unwrap();

        let exact_arguments = format!(
            "1{type_name}, -1{type_name}, {max_minus_one}{type_name}, {max_value}{type_name}, {min_value}{type_name}, {min_plus_one}{type_name}, 0u64, {top_shift}u64"
        );
        check_calls.push(format!(
            "wrap_i{bit_width}(0{type_name}, {exact_arguments}, {bit_width}u64)"
        ));
        check_calls.push(format!(
            "sat_i{bit_width}(0{type_name}, 1{type_name}, -1{type_name}, {max_value}{type_name}, {min_value}{type_name}, 0u64, {top_shift}u64)"
        ));
        check_calls.push(format!("exact_i{bit_width}({exact_arguments})"));
        check_calls.push(format!("trap_ok_i{bit_width}({exact_arguments})"));
    }

    writeln!(
        source,
        "machine main() crashes? Trap {{\n    let valid: bool8 = {};\n    transition valid {{ true -> {{}}, false -> {{ crash Trap; }}, }}\n}}",
        check_calls.join("\n        && ")
    )
    .unwrap();

    assert_validated_native_psi_agreement("axis1-signed", &[("main.omg", &source)], "main.omg");
}

#[test]
fn axis1_mixed_width_casts_and_trapping_boundaries() {
    let cast_source = r#"
machine widen_chain(a: u1, b: u7, c: u13, d: u31, e: u63, s: i8) -> u64 {
    let w1: u7 = a as u7;
    let w2: u13 = (w1 as u13) +% (b as u13);
    let w3: u31 = (w2 as u31) +% (c as u31);
    let w4: u63 = (w3 as u63) +% (d as u63);
    let w5: u64 = (w4 as u64) +% (e as u64);
    let si: i64 = s as i64;
    transition si == -128i64 { true -> w5, false -> 0u64, }
}
machine narrow_guarded(x: u64, y: i64) -> u13
    requires x <= 8191u64
    requires y >= -128i64
    requires y <= 127i64
{
    let n1: u13 = x as u13;
    let n2: i8 = y as i8;
    transition n2 == -128i8 { true -> n1, false -> 0u13, }
}
machine main() crashes? Trap {
    let total: u64 = widen_chain(1u1, 127u7, 8191u13, 2147483647u31, 9223372036854775807u63, -128i8);
    let expected: u64 = 1u64 +% 127u64 +% 8191u64 +% 2147483647u64 +% 9223372036854775807u64;
    let narrowed: u13 = narrow_guarded(8191u64, -128i64);
    transition total == expected && narrowed == 8191u13 { true -> {}, false -> { crash Trap; }, }
}
"#;
    assert_validated_native_psi_agreement("axis1-casts", &[("main.omg", cast_source)], "main.omg");

    for (case_name, source) in [
        (
            "u7-add-overflow",
            "machine f(a: u7, b: u7) -> u7 crashes? Trap { a +! b }\nmachine main() crashes? Trap { _ = f(127u7, 1u7); }",
        ),
        (
            "u13-shift-width",
            "machine f(a: u13, s: u64) -> u13 crashes? Trap { a <<! s }\nmachine main() crashes? Trap { _ = f(1u13, 13u64); }",
        ),
        (
            "u63-sub-underflow",
            "machine f(a: u63, b: u63) -> u63 crashes? Trap { a -! b }\nmachine main() crashes? Trap { _ = f(0u63, 1u63); }",
        ),
        (
            "i13-min-div-neg1",
            "machine f(a: i13, b: i13) -> i13 crashes? Trap { a /! b }\nmachine main() crashes? Trap { _ = f(-4096i13, -1i13); }",
        ),
        (
            "i64-min-div-neg1",
            "machine f(a: i64, b: i64) -> i64 crashes? Trap { a /! b }\nmachine main() crashes? Trap { _ = f(-9223372036854775808i64, -1i64); }",
        ),
        (
            "i8-shift-width",
            "machine f(a: i8, s: u64) -> i8 crashes? Trap { a >>! s }\nmachine main() crashes? Trap { _ = f(-1i8, 8u64); }",
        ),
    ] {
        assert_validated_trap_agreement(case_name, source);
    }
}

// ============================================================================
// AXIS 2: Structural & CFG scale extremes
// ============================================================================

#[test]
fn axis2_record_64_fields_and_36_parameters() {
    let mut source = String::from("data WideRecord {\n");
    let field_types = ["u8", "u16", "u32", "u64", "i8", "i16", "i32", "u13"];
    for field_index in 0..64usize {
        writeln!(
            source,
            "    field_{field_index}: {};",
            field_types[field_index % field_types.len()]
        )
        .unwrap();
    }
    writeln!(
        source,
        "}}\nmachine make_wide(seed: u8) -> WideRecord {{\n    WideRecord {{"
    )
    .unwrap();
    for field_index in 0..64usize {
        let field_type = field_types[field_index % field_types.len()];
        let field_magnitude = (field_index % 17) + 1;
        match field_type {
            "u8" => writeln!(
                source,
                "        field_{field_index}: seed +% {field_magnitude}u8,"
            ),
            "i8" => writeln!(source, "        field_{field_index}: -{field_magnitude}i8,"),
            _ => writeln!(
                source,
                "        field_{field_index}: {field_magnitude}{field_type},"
            ),
        }
        .unwrap();
    }
    writeln!(
        source,
        "    }}\n}}\n\
         machine bump_wide(record: @mutable WideRecord) {{\n\
         \x20   record.field_0 = record.field_0 +% 1u8;\n\
         \x20   record.field_31 = record.field_31 +% 2u13;\n\
         \x20   record.field_63 = record.field_63 +% 3u13;\n\
         }}\n\
         machine sum_wide(record: WideRecord) -> u64 {{\n\
         \x20   mutable acc: u64 = 0u64;"
    )
    .unwrap();
    for field_index in 0..64usize {
        let field_type = field_types[field_index % field_types.len()];
        if field_type.starts_with('i') {
            writeln!(
                source,
                "    let t_{field_index}: i64 = record.field_{field_index} as i64;\n\
                 \x20   let p_{field_index}: u64 = match t_{field_index} < 0i64 {{ true -> (0i64 - t_{field_index}) as u64, false -> t_{field_index} as u64 }};\n\
                 \x20   acc = acc +% p_{field_index};"
            )
            .unwrap();
        } else {
            writeln!(
                source,
                "    acc = acc +% (record.field_{field_index} as u64);"
            )
            .unwrap();
        }
    }
    writeln!(source, "    acc\n}}").unwrap();

    let parameter_declarations: Vec<String> = (0..36usize)
        .map(|parameter_index| format!("param_{parameter_index}: u64"))
        .collect();
    let weighted_terms: Vec<String> = (0..36usize)
        .map(|parameter_index| format!("(param_{parameter_index} *% {}u64)", parameter_index + 1))
        .collect();
    let call_arguments: Vec<String> = (0..36usize)
        .map(|parameter_index| format!("{}u64", parameter_index + 1))
        .collect();
    writeln!(
        source,
        "machine sum_36_params({}) -> u64 {{ {} }}",
        parameter_declarations.join(", "),
        weighted_terms.join(" +% ")
    )
    .unwrap();

    let expected_parameter_sum: u64 = (1..=36u64).map(|value| value * value).sum();
    let expected_record_sum: u64 = (0..64usize).fold(0u64, |accumulator, field_index| {
        let field_type = field_types[field_index % field_types.len()];
        let field_magnitude = ((field_index % 17) + 1) as u64;
        let contribution = match field_index {
            0 => (5u8.wrapping_add(field_magnitude as u8)).wrapping_add(1) as u64,
            31 => field_magnitude + 2,
            63 => field_magnitude + 3,
            _ if field_type == "u8" => 5u8.wrapping_add(field_magnitude as u8) as u64,
            _ => field_magnitude,
        };
        accumulator.wrapping_add(contribution)
    });

    writeln!(
        source,
        r#"
machine main() crashes? Trap {{
    mutable rec: WideRecord = make_wide(5u8);
    bump_wide(@mutable rec);
    let w_sum: u64 = sum_wide(rec);
    let p_sum: u64 = sum_36_params({});
    transition w_sum == {expected_record_sum}u64 && p_sum == {expected_parameter_sum}u64 {{
        true -> {{}},
        false -> {{ crash Trap; }},
    }}
}}
"#,
        call_arguments.join(", ")
    )
    .unwrap();

    assert_validated_native_psi_agreement(
        "axis2-wide-record-params",
        &[("main.omg", &source)],
        "main.omg",
    );
}

#[test]
fn axis2_nested_16_levels_and_32_variant_sum() {
    let mut source = String::from("data Level0 { leaf: u64; tag: u8; }\n");
    for level_index in 1..16usize {
        writeln!(
            source,
            "data Level{level_index} {{ inner: Level{}; delta: u64; }}",
            level_index - 1
        )
        .unwrap();
    }
    writeln!(
        source,
        "machine build_nested(base: u64) -> Level15 {{\n    let v0: Level0 = Level0 {{ leaf: base, tag: 7u8 }};"
    )
    .unwrap();
    for level_index in 1..16usize {
        writeln!(
            source,
            "    let v{level_index}: Level{level_index} = Level{level_index} {{ inner: v{}, delta: {level_index}u64 }};",
            level_index - 1
        )
        .unwrap();
    }
    let nested_chain = format!("top{}", ".inner".repeat(15));
    writeln!(
        source,
        "    v15\n}}\nmachine read_deepest(top: Level15) -> u64 {{ {nested_chain}.leaf +% ({nested_chain}.tag as u64) +% top.delta }}\ndata WideSum {{"
    )
    .unwrap();

    for variant_index in 0..32usize {
        match variant_index % 3 {
            0 => writeln!(source, "    case V{variant_index}(a: u64, b: u16);"),
            1 => writeln!(source, "    case V{variant_index}(x: u32);"),
            _ => writeln!(source, "    case V{variant_index};"),
        }
        .unwrap();
    }
    writeln!(
        source,
        "}}\nmachine make_variant(index: u64) -> WideSum {{\n    transition index % 32u64 {{"
    )
    .unwrap();
    for variant_index in 0..31usize {
        match variant_index % 3 {
            0 => writeln!(
                source,
                "        {variant_index}u64 -> WideSum::V{variant_index} {{ a: {variant_index}u64, b: {}u16 }},",
                variant_index + 1
            ),
            1 => writeln!(
                source,
                "        {variant_index}u64 -> WideSum::V{variant_index} {{ x: {}u32 }},",
                variant_index * 2
            ),
            _ => writeln!(
                source,
                "        {variant_index}u64 -> WideSum::V{variant_index},"
            ),
        }
        .unwrap();
    }
    writeln!(
        source,
        "        _ -> WideSum::V31 {{ x: 62u32 }},\n    }}\n}}\nmachine eval_variant(item: WideSum) -> u64 {{\n    transition item {{"
    )
    .unwrap();
    for variant_index in 0..32usize {
        match variant_index % 3 {
            0 => writeln!(
                source,
                "        WideSum::V{variant_index} {{ a, b }} -> a +% (b as u64),"
            ),
            1 => writeln!(
                source,
                "        WideSum::V{variant_index} {{ x }} -> x as u64,"
            ),
            _ => writeln!(
                source,
                "        WideSum::V{variant_index} -> {variant_index}u64,"
            ),
        }
        .unwrap();
    }
    let expected_sum: u64 = (0..32u64)
        .map(|variant_index| match variant_index % 3 {
            0 => variant_index + (variant_index + 1),
            1 => variant_index * 2,
            _ => variant_index,
        })
        .sum();
    let expected_deep: u64 = 100 + 7 + 15;
    writeln!(
        source,
        r#"    }}
}}
machine sum_all_variants(remaining: u64, acc: u64) -> u64 terminates by remaining {{
    transition remaining == 0u64 {{ true -> acc, false -> sum_all_variants_advance(remaining, acc), }}
    machine sum_all_variants_advance(remaining: u64, acc: u64) -> u64
    terminates by remaining requires remaining > 0u64 {{
        let idx: u64 = remaining - 1u64;
        let val: u64 = eval_variant(make_variant(idx));
        sum_all_variants(idx, acc +% val)
    }}
}}
machine main() crashes? Trap {{
    let nested: Level15 = build_nested(100u64);
    let deep_val: u64 = read_deepest(nested);
    let variant_total: u64 = sum_all_variants(32u64, 0u64);
    transition deep_val == {expected_deep}u64 && variant_total == {expected_sum}u64 {{
        true -> {{}},
        false -> {{ crash Trap; }},
    }}
}}
"#
    )
    .unwrap();

    assert_validated_native_psi_agreement(
        "axis2-nested-sum32",
        &[("main.omg", &source)],
        "main.omg",
    );
}

#[test]
fn axis2_cfg_220_blocks_diamond_and_mutual_recursion_ranked() {
    let mut source =
        String::from("machine deep_diamonds(seed: u64) -> u64 {\n    mutable state: u64 = seed;\n");
    let mut expected_diamond: u64 = 42;
    for step in 0..115usize {
        let bit = (step % 7) as u64;
        let add_true = (step * 3 + 1) as u64;
        let add_false = (step * 5 + 2) as u64;
        writeln!(
            source,
            "    state = match ((state >>% {bit}u64) & 1u64) == 0u64 {{ true -> state +% {add_true}u64, false -> state ^ {add_false}u64 }};"
        )
        .unwrap();
        if ((expected_diamond >> bit) & 1) == 0 {
            expected_diamond = expected_diamond.wrapping_add(add_true);
        } else {
            expected_diamond ^= add_false;
        }
    }
    writeln!(source, "    state\n}}").unwrap();

    let mut remaining_calls = 25u64;
    let mut accumulator = 0u64;
    let mut phase = 0u8;
    let expected_mutual = loop {
        if remaining_calls == 0 {
            break match phase {
                0 => accumulator,
                1 => accumulator.wrapping_add(1000),
                _ => accumulator.wrapping_add(2000),
            };
        }
        accumulator = accumulator.wrapping_add(remaining_calls.wrapping_mul(u64::from(phase) + 1));
        remaining_calls -= 1;
        phase = (phase + 1) % 3;
    };

    // 3-way mutually recursive machines with ranking measures
    writeln!(
        source,
        r#"
machine tri_a(remaining: u64, acc: u64) -> u64 terminates by remaining {{
    transition remaining == 0u64 {{ true -> acc, false -> tri_b(remaining - 1u64, acc +% remaining), }}
}}
machine tri_b(remaining: u64, acc: u64) -> u64 terminates by remaining {{
    transition remaining == 0u64 {{ true -> acc +% 1000u64, false -> tri_c(remaining - 1u64, acc +% (remaining *% 2u64)), }}
}}
machine tri_c(remaining: u64, acc: u64) -> u64 terminates by remaining {{
    transition remaining == 0u64 {{ true -> acc +% 2000u64, false -> tri_a(remaining - 1u64, acc +% (remaining *% 3u64)), }}
}}
machine main() crashes? Trap {{
    let d: u64 = deep_diamonds(42u64);
    let m: u64 = tri_a(25u64, 0u64);
    transition d == {expected_diamond}u64 && m == {expected_mutual}u64 {{
        true -> {{}},
        false -> {{ crash Trap; }},
    }}
}}
"#
    )
    .unwrap();

    assert_validated_native_psi_agreement("axis2-cfg-mutual", &[("main.omg", &source)], "main.omg");
}

// ============================================================================
// AXIS 3: Multi-package diamond, discovery-order permutations & saved Psi reopen
// ============================================================================

#[test]
fn axis3_multi_package_diamond_permutations_audit_and_saved_psi_roundtrip() {
    let host_target = project::host_target_name();
    let shared_manifest = build_manifest::package_manifest("shared", "", "");
    let branch_manifest = |package_name: &str| {
        build_manifest::package_manifest(
            package_name,
            "use {omega}/build/dependency.omg;",
            "    _ = Build::dependency(builder, |dependency|::from_source(Source::Path { location: \"../shared\" }));",
        )
    };
    let left_manifest = branch_manifest("left");
    let right_manifest = branch_manifest("right");

    for reverse_order in [false, true] {
        let order_label = if reverse_order { "rev" } else { "fwd" };
        let workspace =
            TemporaryDirectory::create(&format!("torture-diamond-{order_label}"), false).unwrap();
        let root_directory = workspace.path();

        let shared_declarations = [
            "public data Token { value: u64; tag: u16; }",
            "public boundary trait LeftService { machine combine_left(token: Token) -> u64 reaches none; }",
            "public boundary trait RightService { machine combine_right(token: Token) -> u64 reaches none; }",
            "public machine make_token(value: u64, tag: u16) -> Token reaches none { Token { value: value, tag: tag } }",
        ];
        let shared_main = if reverse_order {
            shared_declarations
                .into_iter()
                .rev()
                .collect::<Vec<_>>()
                .join("\n")
        } else {
            shared_declarations.join("\n")
        };

        let left_main = r#"use {shared}/main.omg as shared;
public LeftCombiner satisfies |shared|::LeftService {
    machine combine_left(token: |shared|::Token) -> u64 reaches none { token.value +% (token.tag as u64) +% 10u64 }
}
public machine compute_left(seed: u64) -> u64 reaches |shared|::LeftService {
    let tok: |shared|::Token = |shared|::make_token(seed, 3u16);
    |shared|::LeftService::combine_left(tok)
}
"#;
        let right_main = r#"use {shared}/main.omg as shared;
public RightCombiner satisfies |shared|::RightService {
    machine combine_right(token: |shared|::Token) -> u64 reaches none { (token.value *% 2u64) +% (token.tag as u64) +% 20u64 }
}
public machine compute_right(seed: u64) -> u64 reaches |shared|::RightService {
    let tok: |shared|::Token = |shared|::make_token(seed, 5u16);
    |shared|::RightService::combine_right(tok)
}
"#;
        let mut import_lines = [
            "use {shared}/main.omg as shared;",
            "use {left}/main.omg as left;",
            "use {right}/main.omg as right;",
        ];
        let mut service_lines = [
            "    let allowed_left: [BoundaryServiceReference; 1] = [Build::service::<|shared|::LeftService>(builder)];",
            "    let allowed_right: [BoundaryServiceReference; 1] = [Build::service::<|shared|::RightService>(builder)];",
        ];
        let mut dependency_lines = [
            "    _ = |dependency|::add(builder, |dependency|::from_source(Source::Path { location: \"../shared\" }));",
            "    _ = |dependency|::add(builder, |dependency|::from_source(Source::Path { location: \"../left\" }), @allowed_left[..]);",
            "    _ = |dependency|::add(builder, |dependency|::from_source(Source::Path { location: \"../right\" }), @allowed_right[..]);",
        ];
        let mut provider_lines = [
            format!(
                "    Build::select_provider::<|shared|::LeftService, |left|::LeftCombiner>(builder, {host_target});"
            ),
            format!(
                "    Build::select_provider::<|shared|::RightService, |right|::RightCombiner>(builder, {host_target});"
            ),
        ];
        if reverse_order {
            import_lines.reverse();
            service_lines.reverse();
            dependency_lines.reverse();
            provider_lines.reverse();
        }
        let app_manifest = format!(
            "use main.omg as app;\nuse {{omega}}/build/dependency.omg;\n{}\n\
             machine build(builder: @mutable BuildPlan) {{\n\
             \x20   builder.product = BuildProduct::Application {{ name: \"diamond_app\" }};\n\
             {}\n{}\n{}\n\
             \x20   Build::bind(builder, {host_target}::ProgramEntry, |app|::main);\n\
             }}\n",
            import_lines.join("\n"),
            service_lines.join("\n"),
            dependency_lines.join("\n"),
            provider_lines.join("\n"),
        );
        let app_main = if !reverse_order {
            r#"use {left}/main.omg as left;
use {right}/main.omg as right;
use {shared}/main.omg as shared;
machine main() crashes? Trap reaches |shared|::LeftService, |shared|::RightService {
    let l: u64 = |left|::compute_left(7u64);
    let r: u64 = |right|::compute_right(7u64);
    transition l == 20u64 && r == 39u64 { true -> {}, false -> { crash Trap; }, }
}
"#
        } else {
            r#"use {right}/main.omg as right;
use {left}/main.omg as left;
use {shared}/main.omg as shared;
machine main() crashes? Trap reaches |shared|::RightService, |shared|::LeftService {
    let r: u64 = |right|::compute_right(7u64);
    let l: u64 = |left|::compute_left(7u64);
    transition l == 20u64 && r == 39u64 { true -> {}, false -> { crash Trap; }, }
}
"#
        };
        project::write(
            root_directory,
            &[
                ("shared/build.omg", &shared_manifest),
                ("shared/main.omg", &shared_main),
                ("left/build.omg", &left_manifest),
                ("left/main.omg", left_main),
                ("right/build.omg", &right_manifest),
                ("right/main.omg", right_main),
                ("app/build.omg", &app_manifest),
                ("app/main.omg", app_main),
            ],
        );

        for package_name in ["shared", "left", "right"] {
            let audit_output = omega_with_library(&root_directory.join(package_name))
                .args([
                    "packages",
                    "audit",
                    "--offline",
                    "--target",
                    host_target,
                    "--details",
                ])
                .output()
                .expect("omega packages audit runs");
            assert!(
                matches!(audit_output.status.code(), Some(0 | 3)),
                "[{order_label}/{package_name}] packages audit failed:\n{}",
                format_output_report(&audit_output)
            );
            let stdout = String::from_utf8_lossy(&audit_output.stdout);
            assert!(
                stdout.contains("fresh-analysis complete"),
                "[{order_label}/{package_name}] unexpected audit report:\n{stdout}"
            );
        }

        let app_directory = root_directory.join("app");
        assert_silent_omega_succeeds(
            &app_directory,
            &["run", "build.omg"],
            &format!("[{order_label}] diamond Psi run"),
        );

        let mut build_command = omega_with_library(&app_directory);
        build_command.args(["build", "--every-validator", "build.omg"]);
        let built_program = project::build_and_run_command(&mut build_command);
        assert!(
            built_program.compiler.status.success(),
            "[{order_label}] diamond native build failed:\n{}",
            format_output_report(&built_program.compiler)
        );
        assert!(
            built_program.execution.unwrap().status.success(),
            "[{order_label}] diamond native execution failed"
        );

        let emit_output = omega_with_library(&app_directory)
            .args([
                "--emit-psi",
                "product.psi",
                "--target",
                host_target,
                "build.omg",
            ])
            .output()
            .expect("omega --emit-psi");
        assert!(
            emit_output.status.success(),
            "[{order_label}] --emit-psi failed:\n{}",
            format_output_report(&emit_output)
        );
        let emit_stdout = String::from_utf8_lossy(&emit_output.stdout);
        let manifest_identity = emit_stdout
            .lines()
            .find_map(|line| line.strip_prefix("Psi manifest "))
            .unwrap_or_else(|| panic!("[{order_label}] missing Psi manifest line:\n{emit_stdout}"))
            .to_string();

        let inspect_output = omega_with_library(&app_directory)
            .args(["psi", "inspect", "--artifact", "product.psi"])
            .output()
            .expect("omega psi inspect --artifact");
        assert!(
            inspect_output.status.success(),
            "[{order_label}] psi inspect --artifact failed:\n{}",
            format_output_report(&inspect_output)
        );

        assert_silent_omega_succeeds(
            &app_directory,
            &[
                "run",
                "--trusted-artifact",
                &manifest_identity,
                "product.psi",
            ],
            &format!("[{order_label}] run --trusted-artifact"),
        );

        let mut reopen_native_command = omega_with_library(&app_directory);
        reopen_native_command.args([
            "--trusted-artifact",
            &manifest_identity,
            "--target",
            host_target,
            "product.psi",
        ]);
        let reopened_program = project::build_and_run_command(&mut reopen_native_command);
        assert!(
            reopened_program.compiler.status.success(),
            "[{order_label}] native --trusted-artifact reopen failed:\n{}",
            format_output_report(&reopened_program.compiler)
        );
        assert!(
            reopened_program.execution.unwrap().status.success(),
            "[{order_label}] reopened native binary execution failed"
        );
    }
}

// ============================================================================
// AXIS 4: Negative soundness torture
// ============================================================================

#[test]
fn axis4_negative_soundness_torture() {
    for (case_name, source, expected_fragment) in [
        (
            "unproved-u8-overflow",
            "machine add(a: u8, b: u8) -> u8 { a + b }\nmachine main() { _ = add(200u8, 100u8); }",
            "overflow",
        ),
        (
            "unproved-u13-overflow",
            "machine add(a: u13, b: u13) -> u13 { a + b }\nmachine main() { _ = add(8191u13, 1u13); }",
            "overflow",
        ),
        (
            "unproved-i13-min-div-neg1",
            "machine div(a: i13, b: i13) -> i13 requires b != 0i13 { a / b }\nmachine main() { _ = div(-4096i13, -1i13); }",
            "no proof found",
        ),
        (
            "unproved-i64-min-sub",
            "machine sub(a: i64, b: i64) -> i64 { a - b }\nmachine main() { _ = sub(-9223372036854775808i64, 1i64); }",
            "overflow",
        ),
        (
            "unproved-shift-by-width",
            "machine sh(a: u13, s: u64) -> u13 { a << s }\nmachine main() { _ = sh(1u13, 13u64); }",
            "shift count",
        ),
        (
            "unproved-saturating-shift-by-width",
            "machine sh(a: u13, s: u64) -> u13 { a <<| s }\nmachine main() { _ = sh(1u13, 13u64); }",
            "shift count",
        ),
        (
            "unproved-narrowing-cast",
            "machine narrow(a: u64) -> u13 { a as u13 }\nmachine main() { _ = narrow(9000u64); }",
            "not provably representable",
        ),
        (
            "unproved-oob-index",
            "machine get(items: [u64; 4], idx: u64) -> u64 { items[idx] }\nmachine main() { let arr: [u64; 4] = [1u64, 2u64, 3u64, 4u64]; _ = get(arr, 4u64); }",
            "index",
        ),
        (
            "overlapping-mutable-borrow",
            "machine swap_pair(a: @mutable u64, b: @mutable u64) { a = 1u64; b = 2u64; }\nmachine main() { mutable x: u64 = 0u64; swap_pair(@mutable x, @mutable x); }",
            "borrow",
        ),
        (
            "overlapping-mutable-field-borrow",
            "data Pair { left: u64; right: u64; }\nmachine bump(a: @mutable u64, b: @mutable u64) { a = 1u64; b = 2u64; }\nmachine main() { mutable p: Pair = Pair { left: 0u64, right: 0u64 }; bump(@mutable p.left, @mutable p.left); }",
            "borrow",
        ),
        (
            "stale-use-after-move",
            "data Ticket [linear] { id: u64; }\nmachine consume(t: Ticket) { let { id } = move t; _ = id; }\nmachine main() { let t: Ticket = Ticket { id: 1u64 }; consume(move t); consume(move t); }",
            "move",
        ),
        (
            "unranked-self-cycle",
            "machine spin(n: u64) -> u64 { spin(n) }\nmachine main() { _ = spin(5u64); }",
            "terminat",
        ),
        (
            "unranked-mutual-cycle",
            "machine a(n: u64) -> u64 { b(n) }\nmachine b(n: u64) -> u64 { a(n) }\nmachine main() { _ = a(5u64); }",
            "terminat",
        ),
        (
            "non-decreasing-ranking-measure",
            "machine stuck(remaining: u64) -> u64 terminates by remaining { transition remaining == 0u64 { true -> 0u64, false -> stuck(remaining) } }\nmachine main() { _ = stuck(5u64); }",
            "preserves the measure",
        ),
        (
            "missing-service-reach",
            "boundary trait AuditLog { machine ping() reaches none; }\nmachine privileged() reaches AuditLog {}\nmachine restricted() reaches none { privileged(); }\nmachine main() { restricted(); }",
            "reach",
        ),
    ] {
        assert_sound_rejection(case_name, source, expected_fragment);
    }
}

#[test]
fn axis1_and_2_cross_target_all_validators() {
    let mut source = String::from(
        r#"
machine narrow_mix(a: u1, b: u7, c: u13, d: u31, e: u63, f: i7, g: i13, h: i31, k: i63) -> u64 crashes? Trap {
    let x1: u7 = (b +% 1u7) +| (a as u7);
    let x2: u13 = (c <<% 13u64) +% (x1 as u13);
    let x3: u31 = (d -% 1u31) +| (x2 as u31);
    let x4: u63 = (e -! 1u63) +% (x3 as u63);
    let y1: i13 = (g -| 1i13) +% (f as i13);
    let y2: i31 = (h +% 1i31) +| (y1 as i31);
    let y3: i63 = (k -% 1i63) +% (y2 as i63);
    let ok: bool8 = y3 == y3;
    transition ok { true -> x4 as u64, false -> 0u64, }
}
"#,
    );

    let parameter_declarations: Vec<String> = (0..36usize)
        .map(|parameter_index| format!("p{parameter_index}: u64"))
        .collect();
    let parameter_references: Vec<String> = (0..36usize)
        .map(|parameter_index| format!("p{parameter_index}"))
        .collect();
    let call_arguments: Vec<String> = (0..36usize)
        .map(|parameter_index| format!("{parameter_index}u64"))
        .collect();
    writeln!(
        source,
        "machine wide_call({}) -> u64 {{ {} }}\n\
         machine main() crashes? Trap {{\n\
         \x20   let a: u64 = narrow_mix(1u1, 127u7, 8191u13, 2147483647u31, 9223372036854775807u63, -64i7, -4096i13, -1073741824i31, -4611686018427387904i63);\n\
         \x20   let b: u64 = wide_call({});\n\
         \x20   transition a == a && b == 630u64 {{ true -> {{}}, false -> {{ crash Trap; }}, }}\n\
         }}\n",
        parameter_declarations.join(", "),
        parameter_references.join(" +% "),
        call_arguments.join(", ")
    )
    .unwrap();

    let scratch_directory = project::stage("torture-cross-target", &[("main.omg", &source)]);
    for target_name in [
        "linux_x86_64",
        "linux_arm64",
        "macos_arm64",
        "windows_x86_64",
        "windows_arm64",
    ] {
        let output_directory = scratch_directory.path().join(format!("out-{target_name}"));
        let report_path = scratch_directory
            .path()
            .join(format!("report-{target_name}.txt"));
        let output = omega_with_library(scratch_directory.path())
            .args([
                "build",
                "--every-validator",
                "--target",
                target_name,
                "--build-dir",
                output_directory.to_str().unwrap(),
                "--report-file",
                report_path.to_str().unwrap(),
                "main.omg",
            ])
            .output()
            .expect("omega cross-target build runs");
        assert!(
            output.status.success(),
            "[cross-target/{target_name}] build with --every-validator failed:\n{}",
            format_output_report(&output)
        );
        let report = std::fs::read_to_string(&report_path).unwrap_or_default();
        assert!(
            !report.contains("failed"),
            "[cross-target/{target_name}] validator failure in report:\n{report}"
        );
    }
}
