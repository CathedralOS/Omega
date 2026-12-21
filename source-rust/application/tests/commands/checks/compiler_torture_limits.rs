// Deterministic multi-axis compiler torture and limit suite exercising:
// 1. Numeric and bitwidth extremes (`u1..u64`, `i1..i64`, exact/wrapping/saturating/trapping, shifts, casts)
// 2. Structural and CFG scale extremes (64-field records, 16-level nesting, 32-variant sums, 220+ block CFGs, 36-param machines, ranked mutual recursion)
// 3. Multi-package 4-way diamond (`app -> {left, right} -> shared`), discovery-order permutations, package review audit, and `--emit-psi` -> `psi inspect` -> `--trusted-artifact` reopen
// 4. Negative soundness torture (overflow, OOB, overlapping `@mutable` borrow, use-after-move, unranked cycles, missing service reach)

#[path = "../../support/project.rs"]
mod project;
#[path = "../../support/mod.rs"]
mod support;

use platform_custody::temporary_directory::TemporaryDirectory;
use std::fmt::Write as _;
use std::path::Path;
use std::process::{Command, Output, Stdio};

fn omega_cmd(directory: &Path) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_omega"));
    command
        .current_dir(directory)
        .env(
            "OMEGA_LIBRARY_ROOT",
            support::repository_root().join("source/library"),
        )
        .stdin(Stdio::null());
    command
}

fn combined_output(output: &Output) -> String {
    format!(
        "status: {:?}\nstdout:\n{}\nstderr:\n{}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    )
}

fn assert_validated_native_psi_agreement(case_name: &str, files: &[(&str, &str)], entry: &str) {
    // 1. Psi interpretation
    let psi_dir = project::stage(&format!("torture-psi-{case_name}"), files);
    let psi_output = omega_cmd(psi_dir.path())
        .args(["run", "--outputs", "observed", entry])
        .output()
        .expect("omega run executes");
    assert!(
        psi_output.status.success(),
        "[{case_name}] Psi run failed:\n{}",
        combined_output(&psi_output)
    );
    let observed = psi_dir.path().join("observed");
    let psi_stdout = std::fs::read(observed.join("stdout")).unwrap();
    let psi_stderr = std::fs::read(observed.join("stderr")).unwrap();
    let psi_term = std::fs::read_to_string(observed.join("termination.tsv")).unwrap();
    assert_eq!(
        psi_term, "psi\treturn\n",
        "[{case_name}] unexpected Psi termination: {psi_term}"
    );
    assert!(
        psi_stdout.is_empty() && psi_stderr.is_empty(),
        "[{case_name}] unexpected Psi output: stdout={psi_stdout:?}, stderr={psi_stderr:?}"
    );

    // 2. Native build with --every-validator + execution
    let native_dir = project::stage(&format!("torture-native-{case_name}"), files);
    let mut command = omega_cmd(native_dir.path());
    command.args(["build", "--every-validator", entry]);
    let built = project::build_and_run_command(&mut command);
    assert!(
        built.compiler.status.success(),
        "[{case_name}] native build with --every-validator failed:\n{}",
        combined_output(&built.compiler)
    );
    assert!(
        !built.report.contains("failed"),
        "[{case_name}] validator reported failure in build report:\n{}",
        built.report
    );
    let execution = built.execution.expect("native executable ran");
    assert!(
        execution.status.success(),
        "[{case_name}] native execution failed:\n{}",
        combined_output(&execution)
    );
    assert_eq!(
        execution.stdout, psi_stdout,
        "[{case_name}] native vs Psi stdout mismatch"
    );
    assert_eq!(
        execution.stderr, psi_stderr,
        "[{case_name}] native vs Psi stderr mismatch"
    );
}

fn assert_validated_trap_agreement(case_name: &str, source: &str) {
    let psi_dir = project::stage(
        &format!("torture-trap-psi-{case_name}"),
        &[("main.omg", source)],
    );
    let psi_output = omega_cmd(psi_dir.path())
        .args(["run", "main.omg"])
        .output()
        .expect("omega run executes");
    assert!(
        !psi_output.status.success(),
        "[{case_name}] expected Psi trap (non-zero), got success:\n{}",
        combined_output(&psi_output)
    );

    let native_dir = project::stage(
        &format!("torture-trap-nat-{case_name}"),
        &[("main.omg", source)],
    );
    let mut command = omega_cmd(native_dir.path());
    command.args(["build", "--every-validator", "main.omg"]);
    let built = project::build_and_run_command(&mut command);
    assert!(
        built.compiler.status.success(),
        "[{case_name}] expected trapping program to compile cleanly with --every-validator:\n{}",
        combined_output(&built.compiler)
    );
    let execution = built.execution.expect("native executable ran");
    assert!(
        !execution.status.success(),
        "[{case_name}] expected native trap (non-zero), got exit 0:\n{}",
        combined_output(&execution)
    );
}

fn assert_sound_rejection(case_name: &str, source: &str, expected_diagnostic_fragment: &str) {
    let dir = project::stage(&format!("torture-neg-{case_name}"), &[("main.omg", source)]);
    for args in [
        vec!["--check", "main.omg"],
        vec!["build", "--every-validator", "main.omg"],
    ] {
        let output = omega_cmd(dir.path())
            .args(&args)
            .output()
            .expect("omega runs on negative fixture");
        let combined = combined_output(&output);
        assert!(
            !output.status.success(),
            "[{case_name}] SOUNDNESS BUG: invalid program was ACCEPTED by `omega {}`!\n{combined}",
            args.join(" ")
        );
        assert_ne!(
            output.status.code(),
            Some(3),
            "[{case_name}] ICE / InternalFailure (exit 3) on `omega {}`:\n{combined}",
            args.join(" ")
        );
        assert!(
            output.status.code().is_some(),
            "[{case_name}] Compiler crashed with signal on `omega {}`:\n{combined}",
            args.join(" ")
        );
        let lower = combined.to_ascii_lowercase();
        assert!(
            !lower.contains("panicked at")
                && !lower.contains("internalfailure")
                && !lower.contains("internal compiler error"),
            "[{case_name}] ICE / panic detected in output of `omega {}`:\n{combined}",
            args.join(" ")
        );
        assert!(
            lower.contains(&expected_diagnostic_fragment.to_ascii_lowercase()),
            "[{case_name}] rejected, but not for expected semantic reason `{expected_diagnostic_fragment}` on `omega {}`:\n{combined}",
            args.join(" ")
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
    let mut checks = Vec::new();

    for &(width, max_val) in widths {
        let ty = format!("u{width}");
        let max_m1 = max_val - 1;
        let shift_hi = width - 1;
        let msb: u64 = 1u64 << shift_hi;

        writeln!(
            source,
            r#"
machine wrap_u{width}(zero: {ty}, one: {ty}, max_m1: {ty}, max_v: {ty}, s0: u64, sh: u64, sw: u64) -> bool8
    requires one != 0{ty}
{{
    let a1: {ty} = max_v +% one;
    let a2: {ty} = zero -% one;
    let a3: {ty} = max_v *% one;
    let a4: {ty} = max_m1 +% one;
    let a5: {ty} = max_v /% one;
    let a6: {ty} = max_v %% one;
    let sh0: {ty} = one <<% s0;
    let sh_hi: {ty} = one <<% sh;
    let sh_w: {ty} = one <<% sw;
    let sr_hi: {ty} = sh_hi >>% sh;
    let sr_w: {ty} = max_v >>% sw;
    a1 == 0{ty}
        && a2 == {max_val}{ty}
        && a3 == {max_val}{ty}
        && a4 == {max_val}{ty}
        && a5 == {max_val}{ty}
        && a6 == 0{ty}
        && sh0 == 1{ty}
        && sh_hi == {msb}{ty}
        && sh_w == 1{ty}
        && sr_hi == 1{ty}
        && sr_w == {max_val}{ty}
}}

machine sat_u{width}(zero: {ty}, one: {ty}, max_m1: {ty}, max_v: {ty}, s0: u64, sh: u64) -> bool8
    requires s0 < {width}u64
    requires sh < {width}u64
{{
    let a1: {ty} = max_v +| one;
    let a2: {ty} = zero -| one;
    let a3: {ty} = max_v *| max_v;
    let a4: {ty} = max_m1 +| one;
    let sh0: {ty} = one <<| s0;
    let sh_hi: {ty} = one <<| sh;
    let sr_hi: {ty} = max_v >>| sh;
    a1 == {max_val}{ty}
        && a2 == 0{ty}
        && a3 == {max_val}{ty}
        && a4 == {max_val}{ty}
        && sh0 == 1{ty}
        && sh_hi == {msb}{ty}
        && sr_hi == 1{ty}
}}

machine exact_u{width}(zero: {ty}, one: {ty}, max_m1: {ty}, max_v: {ty}, s0: u64, sh: u64) -> bool8
    requires max_m1 <= {max_m1}{ty}
    requires one == 1{ty}
    requires zero == 0{ty}
    requires max_v == {max_val}{ty}
    requires s0 == 0u64
    requires sh == {shift_hi}u64
{{
    let a1: {ty} = max_m1 + one;
    let a2: {ty} = max_v - one;
    let a3: {ty} = max_v * one;
    let a4: {ty} = max_v / one;
    let a5: {ty} = max_v % one;
    let sh0: {ty} = one << s0;
    let sh_hi: {ty} = one << sh;
    let sr_hi: {ty} = sh_hi >> sh;
    a1 == {max_val}{ty}
        && a2 == {max_m1}{ty}
        && a3 == {max_val}{ty}
        && a4 == {max_val}{ty}
        && a5 == 0{ty}
        && sh0 == 1{ty}
        && sh_hi == {msb}{ty}
        && sr_hi == 1{ty}
}}

machine trap_ok_u{width}(zero: {ty}, one: {ty}, max_m1: {ty}, max_v: {ty}, s0: u64, sh: u64) -> bool8
    crashes? Trap
{{
    let a1: {ty} = max_m1 +! one;
    let a2: {ty} = max_v -! one;
    let a3: {ty} = max_v *! one;
    let a4: {ty} = max_v /! one;
    let a5: {ty} = max_v %! one;
    let sh0: {ty} = one <<! s0;
    let sh_hi: {ty} = one <<! sh;
    let sr_hi: {ty} = sh_hi >>! sh;
    a1 == {max_val}{ty}
        && a2 == {max_m1}{ty}
        && a3 == {max_val}{ty}
        && a4 == {max_val}{ty}
        && a5 == 0{ty}
        && sh0 == 1{ty}
        && sh_hi == {msb}{ty}
        && sr_hi == 1{ty}
}}
"#
        )
        .unwrap();

        checks.push(format!(
            "wrap_u{width}(0{ty}, 1{ty}, {max_m1}{ty}, {max_val}{ty}, 0u64, {shift_hi}u64, {width}u64)"
        ));
        checks.push(format!(
            "sat_u{width}(0{ty}, 1{ty}, {max_m1}{ty}, {max_val}{ty}, 0u64, {shift_hi}u64)"
        ));
        checks.push(format!(
            "exact_u{width}(0{ty}, 1{ty}, {max_m1}{ty}, {max_val}{ty}, 0u64, {shift_hi}u64)"
        ));
        checks.push(format!(
            "trap_ok_u{width}(0{ty}, 1{ty}, {max_m1}{ty}, {max_val}{ty}, 0u64, {shift_hi}u64)"
        ));
    }

    writeln!(
        source,
        "machine main() crashes? Trap {{\n    match {} {{\n        true -> {{}},\n        false -> {{ crash Trap; }},\n    }}\n}}",
        checks.join("\n        && ")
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
    let mut checks = Vec::new();

    for &(width, min_val, max_val) in widths {
        let ty = format!("i{width}");
        let max_m1 = max_val - 1;
        let min_p1 = min_val + 1;
        let shift_hi = width - 1;

        writeln!(
            source,
            r#"
machine wrap_i{width}(zero: {ty}, one: {ty}, neg1: {ty}, max_m1: {ty}, max_v: {ty}, min_v: {ty}, min_p1: {ty}, s0: u64, sh: u64, sw: u64) -> bool8
    requires neg1 != 0{ty}
{{
    let a1: {ty} = max_v +% one;
    let a2: {ty} = min_v -% one;
    let a3: {ty} = min_v /% neg1;
    let a4: {ty} = min_v %% neg1;
    let a5: {ty} = max_m1 +% one;
    let a6: {ty} = min_p1 -% one;
    let sh0: {ty} = neg1 <<% s0;
    let sh_hi: {ty} = one <<% sh;
    let sh_w: {ty} = one <<% sw;
    let sr_hi: {ty} = min_v >>% sh;
    let sr_w: {ty} = min_v >>% sw;
    a1 == {min_val}{ty}
        && a2 == {max_val}{ty}
        && a3 == {min_val}{ty}
        && a4 == 0{ty}
        && a5 == {max_val}{ty}
        && a6 == {min_val}{ty}
        && sh0 == -1{ty}
        && sh_hi == {min_val}{ty}
        && sh_w == 1{ty}
        && sr_hi == -1{ty}
        && sr_w == {min_val}{ty}
}}

machine sat_i{width}(zero: {ty}, one: {ty}, neg1: {ty}, max_v: {ty}, min_v: {ty}, s0: u64, sh: u64) -> bool8
    requires s0 < {width}u64
    requires sh < {width}u64
{{
    let a1: {ty} = max_v +| one;
    let a2: {ty} = min_v -| one;
    let a3: {ty} = min_v *| neg1;
    let a4: {ty} = max_v *| max_v;
    let sh0: {ty} = one <<| s0;
    let sh_hi: {ty} = one <<| sh;
    let sr_hi: {ty} = min_v >>| sh;
    a1 == {max_val}{ty}
        && a2 == {min_val}{ty}
        && a3 == {max_val}{ty}
        && a4 == {max_val}{ty}
        && sh0 == 1{ty}
        && sh_hi == {max_val}{ty}
        && sr_hi == -1{ty}
}}

machine exact_i{width}(one: {ty}, neg1: {ty}, max_m1: {ty}, max_v: {ty}, min_v: {ty}, min_p1: {ty}, s0: u64, sh: u64) -> bool8
    requires one == 1{ty}
    requires neg1 == -1{ty}
    requires max_m1 == {max_m1}{ty}
    requires max_v == {max_val}{ty}
    requires min_v == {min_val}{ty}
    requires min_p1 == {min_p1}{ty}
    requires s0 == 0u64
    requires sh == {shift_hi}u64
{{
    let a1: {ty} = max_m1 + one;
    let a2: {ty} = min_p1 - one;
    let a3: {ty} = min_p1 / neg1;
    let a4: {ty} = max_v * one;
    let sh0: {ty} = neg1 << s0;
    let sr_hi: {ty} = min_v >> sh;
    a1 == {max_val}{ty}
        && a2 == {min_val}{ty}
        && a3 == {max_val}{ty}
        && a4 == {max_val}{ty}
        && sh0 == -1{ty}
        && sr_hi == -1{ty}
}}

machine trap_ok_i{width}(one: {ty}, neg1: {ty}, max_m1: {ty}, max_v: {ty}, min_v: {ty}, min_p1: {ty}, s0: u64, sh: u64) -> bool8
    crashes? Trap
{{
    let a1: {ty} = max_m1 +! one;
    let a2: {ty} = min_p1 -! one;
    let a3: {ty} = min_p1 /! neg1;
    let a4: {ty} = min_p1 %! neg1;
    let sh0: {ty} = neg1 <<! s0;
    let sr_hi: {ty} = min_v >>! sh;
    a1 == {max_val}{ty}
        && a2 == {min_val}{ty}
        && a3 == {max_val}{ty}
        && a4 == 0{ty}
        && sh0 == -1{ty}
        && sr_hi == -1{ty}
}}
"#
        )
        .unwrap();

        checks.push(format!(
            "wrap_i{width}(0{ty}, 1{ty}, -1{ty}, {max_m1}{ty}, {max_val}{ty}, {min_val}{ty}, {min_p1}{ty}, 0u64, {shift_hi}u64, {width}u64)"
        ));
        checks.push(format!(
            "sat_i{width}(0{ty}, 1{ty}, -1{ty}, {max_val}{ty}, {min_val}{ty}, 0u64, {shift_hi}u64)"
        ));
        checks.push(format!(
            "exact_i{width}(1{ty}, -1{ty}, {max_m1}{ty}, {max_val}{ty}, {min_val}{ty}, {min_p1}{ty}, 0u64, {shift_hi}u64)"
        ));
        checks.push(format!(
            "trap_ok_i{width}(1{ty}, -1{ty}, {max_m1}{ty}, {max_val}{ty}, {min_val}{ty}, {min_p1}{ty}, 0u64, {shift_hi}u64)"
        ));
    }

    writeln!(
        source,
        "machine main() crashes? Trap {{\n    match {} {{\n        true -> {{}},\n        false -> {{ crash Trap; }},\n    }}\n}}",
        checks.join("\n        && ")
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
    match si == -128i64 {
        true -> w5,
        false -> 0u64,
    }
}

machine narrow_guarded(x: u64, y: i64) -> u13
    requires x <= 8191u64
    requires y >= -128i64
    requires y <= 127i64
{
    let n1: u13 = x as u13;
    let n2: i8 = y as i8;
    match n2 == -128i8 {
        true -> n1,
        false -> 0u13,
    }
}

machine main() crashes? Trap {
    let total: u64 = widen_chain(1u1, 127u7, 8191u13, 2147483647u31, 9223372036854775807u63, -128i8);
    let expected: u64 = 1u64 +% 127u64 +% 8191u64 +% 2147483647u64 +% 9223372036854775807u64;
    let narrowed: u13 = narrow_guarded(8191u64, -128i64);
    match total == expected && narrowed == 8191u13 {
        true -> {},
        false -> { crash Trap; },
    }
}
"#;
    assert_validated_native_psi_agreement("axis1-casts", &[("main.omg", cast_source)], "main.omg");

    let trap_cases: &[(&str, &str)] = &[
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
    ];

    for (name, src) in trap_cases {
        assert_validated_trap_agreement(name, src);
    }
}

// ============================================================================
// AXIS 2: Structural & CFG scale extremes
// ============================================================================

#[test]
fn axis2_record_64_fields_and_36_parameters() {
    let mut source = String::new();

    writeln!(source, "data WideRecord {{").unwrap();
    let field_types = ["u8", "u16", "u32", "u64", "i8", "i16", "i32", "u13"];
    for idx in 0..64usize {
        let ty = field_types[idx % field_types.len()];
        writeln!(source, "    field_{idx}: {ty};").unwrap();
    }
    writeln!(source, "}}").unwrap();

    writeln!(source, "machine make_wide(seed: u8) -> WideRecord {{").unwrap();
    writeln!(source, "    WideRecord {{").unwrap();
    for idx in 0..64usize {
        let ty = field_types[idx % field_types.len()];
        let val = (idx % 17) + 1;
        match ty {
            "u8" => writeln!(source, "        field_{idx}: seed +% {val}u8,").unwrap(),
            "i8" => writeln!(source, "        field_{idx}: -{val}i8,").unwrap(),
            _ => writeln!(source, "        field_{idx}: {val}{ty},").unwrap(),
        }
    }
    writeln!(source, "    }}\n}}").unwrap();

    writeln!(source, "machine bump_wide(record: @mutable WideRecord) {{").unwrap();
    writeln!(source, "    record.field_0 = record.field_0 +% 1u8;").unwrap();
    writeln!(source, "    record.field_31 = record.field_31 +% 2u13;").unwrap();
    writeln!(source, "    record.field_63 = record.field_63 +% 3u13;").unwrap();
    writeln!(source, "}}").unwrap();

    writeln!(source, "machine sum_wide(record: WideRecord) -> u64 {{").unwrap();
    writeln!(source, "    mutable acc: u64 = 0u64;").unwrap();
    for idx in 0..64usize {
        let ty = field_types[idx % field_types.len()];
        if ty.starts_with('i') {
            writeln!(source, "    let t_{idx}: i64 = record.field_{idx} as i64;").unwrap();
            writeln!(
                source,
                "    let p_{idx}: u64 = match t_{idx} < 0i64 {{ true -> (0i64 - t_{idx}) as u64, false -> t_{idx} as u64 }};"
            )
            .unwrap();
            writeln!(source, "    acc = acc +% p_{idx};").unwrap();
        } else {
            writeln!(source, "    acc = acc +% (record.field_{idx} as u64);").unwrap();
        }
    }
    writeln!(source, "    acc\n}}").unwrap();

    let params: Vec<String> = (0..36usize).map(|i| format!("param_{i}: u64")).collect();
    writeln!(
        source,
        "machine sum_36_params({}) -> u64 {{",
        params.join(", ")
    )
    .unwrap();
    let sum_expr: Vec<String> = (0..36usize)
        .map(|i| format!("(param_{i} *% {}u64)", i + 1))
        .collect();
    writeln!(source, "    {}\n}}", sum_expr.join(" +% ")).unwrap();

    let args: Vec<String> = (0..36usize).map(|i| format!("{}u64", i + 1)).collect();
    let expected_36: u64 = (0..36u64).map(|i| (i + 1) * (i + 1)).sum();

    let mut expected_wide: u64 = 0;
    for idx in 0..64usize {
        let ty = field_types[idx % field_types.len()];
        let val = ((idx % 17) + 1) as u64;
        let mut entry = match ty {
            "u8" => (5u8.wrapping_add(val as u8)) as u64,
            "i8" => val,
            _ => val,
        };
        if idx == 0 {
            entry = ((5u8.wrapping_add(val as u8)).wrapping_add(1)) as u64;
        } else if idx == 31 {
            entry += 2;
        } else if idx == 63 {
            entry += 3;
        }
        expected_wide = expected_wide.wrapping_add(entry);
    }

    writeln!(
        source,
        r#"
machine main() crashes? Trap {{
    mutable rec: WideRecord = make_wide(5u8);
    bump_wide(@mutable rec);
    let w_sum: u64 = sum_wide(rec);
    let p_sum: u64 = sum_36_params({});
    match w_sum == {expected_wide}u64 && p_sum == {expected_36}u64 {{
        true -> {{}},
        false -> {{ crash Trap; }},
    }}
}}
"#,
        args.join(", ")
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
    let mut source = String::new();

    writeln!(source, "data Level0 {{ leaf: u64; tag: u8; }}").unwrap();
    for lvl in 1..16usize {
        writeln!(
            source,
            "data Level{lvl} {{ inner: Level{}; delta: u64; }}",
            lvl - 1
        )
        .unwrap();
    }

    writeln!(source, "machine build_nested(base: u64) -> Level15 {{").unwrap();
    writeln!(
        source,
        "    let v0: Level0 = Level0 {{ leaf: base, tag: 7u8 }};"
    )
    .unwrap();
    for lvl in 1..16usize {
        writeln!(
            source,
            "    let v{lvl}: Level{lvl} = Level{lvl} {{ inner: v{}, delta: {lvl}u64 }};",
            lvl - 1
        )
        .unwrap();
    }
    writeln!(source, "    v15\n}}").unwrap();

    let mut chain = String::from("top");
    for _ in 0..15 {
        chain.push_str(".inner");
    }
    writeln!(
        source,
        "machine read_deepest(top: Level15) -> u64 {{ {chain}.leaf +% ({chain}.tag as u64) +% top.delta }}"
    )
    .unwrap();

    writeln!(source, "data WideSum {{").unwrap();
    for v in 0..32usize {
        if v % 3 == 0 {
            writeln!(source, "    case V{v}(a: u64, b: u16);").unwrap();
        } else if v % 3 == 1 {
            writeln!(source, "    case V{v}(x: u32);").unwrap();
        } else {
            writeln!(source, "    case V{v};").unwrap();
        }
    }
    writeln!(source, "}}").unwrap();

    writeln!(source, "machine make_variant(index: u64) -> WideSum {{").unwrap();
    writeln!(source, "    match index % 32u64 {{").unwrap();
    for v in 0..31usize {
        if v % 3 == 0 {
            writeln!(
                source,
                "        {v}u64 -> WideSum::V{v} {{ a: {v}u64, b: {}u16 }},",
                v + 1
            )
            .unwrap();
        } else if v % 3 == 1 {
            writeln!(
                source,
                "        {v}u64 -> WideSum::V{v} {{ x: {}u32 }},",
                v * 2
            )
            .unwrap();
        } else {
            writeln!(source, "        {v}u64 -> WideSum::V{v},").unwrap();
        }
    }
    writeln!(source, "        _ -> WideSum::V31 {{ x: 62u32 }},").unwrap();
    writeln!(source, "    }}\n}}").unwrap();

    writeln!(source, "machine eval_variant(item: WideSum) -> u64 {{").unwrap();
    writeln!(source, "    match item {{").unwrap();
    for v in 0..32usize {
        if v % 3 == 0 {
            writeln!(
                source,
                "        WideSum::V{v} {{ a, b }} -> a +% (b as u64),"
            )
            .unwrap();
        } else if v % 3 == 1 {
            writeln!(source, "        WideSum::V{v} {{ x }} -> x as u64,").unwrap();
        } else {
            writeln!(source, "        WideSum::V{v} -> {v}u64,").unwrap();
        }
    }
    writeln!(source, "    }}\n}}").unwrap();

    writeln!(
        source,
        r#"
machine sum_all_variants(remaining: u64, acc: u64) -> u64
    terminates by remaining
{{
    match remaining == 0u64 {{
        true -> acc,
        false -> {{
            let idx: u64 = remaining - 1u64;
            let val: u64 = eval_variant(make_variant(idx));
            sum_all_variants(idx, acc +% val)
        }},
    }}
}}
"#
    )
    .unwrap();

    let expected_sum: u64 = (0..32u64)
        .map(|v| {
            if v % 3 == 0 {
                v + (v + 1)
            } else if v % 3 == 1 {
                v * 2
            } else {
                v
            }
        })
        .sum();
    let expected_deep: u64 = 100 + 7 + 15;

    writeln!(
        source,
        r#"
machine main() crashes? Trap {{
    let nested: Level15 = build_nested(100u64);
    let deep_val: u64 = read_deepest(nested);
    let variant_total: u64 = sum_all_variants(32u64, 0u64);
    match deep_val == {expected_deep}u64 && variant_total == {expected_sum}u64 {{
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
    let mut source = String::new();

    writeln!(source, "machine deep_diamonds(seed: u64) -> u64 {{").unwrap();
    writeln!(source, "    mutable state: u64 = seed;").unwrap();
    for step in 0..115usize {
        let bit = (step % 7) as u64;
        let add_t = (step * 3 + 1) as u64;
        let add_f = (step * 5 + 2) as u64;
        writeln!(
            source,
            "    state = match ((state >>% {bit}u64) & 1u64) == 0u64 {{ true -> state +% {add_t}u64, false -> state ^ {add_f}u64 }};"
        )
        .unwrap();
    }
    writeln!(source, "    state\n}}").unwrap();

    let mut expected_diamond: u64 = 42;
    for step in 0..115usize {
        let bit = (step % 7) as u64;
        let add_t = (step * 3 + 1) as u64;
        let add_f = (step * 5 + 2) as u64;
        if ((expected_diamond >> bit) & 1) == 0 {
            expected_diamond = expected_diamond.wrapping_add(add_t);
        } else {
            expected_diamond ^= add_f;
        }
    }

    // 3-way mutually recursive machines with ranking measures
    writeln!(
        source,
        r#"
machine tri_a(remaining: u64, acc: u64) -> u64
    terminates by remaining
{{
    match remaining == 0u64 {{
        true -> acc,
        false -> tri_b(remaining - 1u64, acc +% remaining),
    }}
}}

machine tri_b(remaining: u64, acc: u64) -> u64
    terminates by remaining
{{
    match remaining == 0u64 {{
        true -> acc +% 1000u64,
        false -> tri_c(remaining - 1u64, acc +% (remaining *% 2u64)),
    }}
}}

machine tri_c(remaining: u64, acc: u64) -> u64
    terminates by remaining
{{
    match remaining == 0u64 {{
        true -> acc +% 2000u64,
        false -> tri_a(remaining - 1u64, acc +% (remaining *% 3u64)),
    }}
}}
"#
    )
    .unwrap();

    let mut rem = 25u64;
    let mut acc = 0u64;
    let mut phase = 0u8;
    let expected_mutual = loop {
        if rem == 0 {
            break match phase {
                0 => acc,
                1 => acc.wrapping_add(1000),
                _ => acc.wrapping_add(2000),
            };
        }
        match phase {
            0 => acc = acc.wrapping_add(rem),
            1 => acc = acc.wrapping_add(rem.wrapping_mul(2)),
            _ => acc = acc.wrapping_add(rem.wrapping_mul(3)),
        }
        rem -= 1;
        phase = (phase + 1) % 3;
    };

    writeln!(
        source,
        r#"
machine main() crashes? Trap {{
    let d: u64 = deep_diamonds(42u64);
    let m: u64 = tri_a(25u64, 0u64);
    match d == {expected_diamond}u64 && m == {expected_mutual}u64 {{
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
    for reverse_order in [false, true] {
        let label = if reverse_order { "rev" } else { "fwd" };
        let workspace =
            TemporaryDirectory::create(&format!("torture-diamond-{label}"), false).unwrap();
        let root = workspace.path();

        let shared_dir = root.join("shared");
        let left_dir = root.join("left");
        let right_dir = root.join("right");
        let app_dir = root.join("app");
        for d in [&shared_dir, &left_dir, &right_dir, &app_dir] {
            std::fs::create_dir_all(d).unwrap();
        }

        std::fs::write(
            shared_dir.join("build.omg"),
            r#"
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "shared" };
}
"#,
        )
        .unwrap();
        let shared_main = if !reverse_order {
            r#"
public data Token { value: u64; tag: u16; }
public boundary trait LeftService {
    machine combine_left(token: Token) -> u64 reaches none;
}
public boundary trait RightService {
    machine combine_right(token: Token) -> u64 reaches none;
}
public machine make_token(value: u64, tag: u16) -> Token reaches none {
    Token { value: value, tag: tag }
}
"#
        } else {
            r#"
public machine make_token(value: u64, tag: u16) -> Token reaches none {
    Token { value: value, tag: tag }
}
public boundary trait RightService {
    machine combine_right(token: Token) -> u64 reaches none;
}
public boundary trait LeftService {
    machine combine_left(token: Token) -> u64 reaches none;
}
public data Token { value: u64; tag: u16; }
"#
        };
        std::fs::write(shared_dir.join("main.omg"), shared_main).unwrap();

        std::fs::write(
            left_dir.join("build.omg"),
            r#"
use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "left" };
    _ = Build::dependency(
        builder,
        |dependency|::from_source(Source::Path { location: "../shared" }),
    );
}
"#,
        )
        .unwrap();
        std::fs::write(
            left_dir.join("main.omg"),
            r#"
use {shared}/main.omg as shared;
public LeftCombiner satisfies |shared|::LeftService {
    machine combine_left(token: |shared|::Token) -> u64 reaches none {
        token.value +% (token.tag as u64) +% 10u64
    }
}
public machine compute_left(seed: u64) -> u64 reaches |shared|::LeftService {
    let tok: |shared|::Token = |shared|::make_token(seed, 3u16);
    |shared|::LeftService::combine_left(tok)
}
"#,
        )
        .unwrap();

        std::fs::write(
            right_dir.join("build.omg"),
            r#"
use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "right" };
    _ = Build::dependency(
        builder,
        |dependency|::from_source(Source::Path { location: "../shared" }),
    );
}
"#,
        )
        .unwrap();
        std::fs::write(
            right_dir.join("main.omg"),
            r#"
use {shared}/main.omg as shared;
public RightCombiner satisfies |shared|::RightService {
    machine combine_right(token: |shared|::Token) -> u64 reaches none {
        (token.value *% 2u64) +% (token.tag as u64) +% 20u64
    }
}
public machine compute_right(seed: u64) -> u64 reaches |shared|::RightService {
    let tok: |shared|::Token = |shared|::make_token(seed, 5u16);
    |shared|::RightService::combine_right(tok)
}
"#,
        )
        .unwrap();

        let host_target = if cfg!(target_os = "windows") {
            if cfg!(target_arch = "aarch64") {
                "windows_arm64"
            } else {
                "windows_x86_64"
            }
        } else if cfg!(target_os = "macos") {
            if cfg!(target_arch = "aarch64") {
                "macos_arm64"
            } else {
                "macos_x86_64"
            }
        } else if cfg!(target_arch = "aarch64") {
            "linux_arm64"
        } else {
            "linux_x86_64"
        };
        let app_build = if !reverse_order {
            format!(
                r#"
use main.omg as app;
use {{omega}}/build/dependency.omg;
use {{shared}}/main.omg as shared;
use {{left}}/main.omg as left;
use {{right}}/main.omg as right;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "diamond_app" }};
    let allowed_left: [BoundaryServiceReference; 1] = [Build::service::<|shared|::LeftService>(builder)];
    let allowed_right: [BoundaryServiceReference; 1] = [Build::service::<|shared|::RightService>(builder)];
    _ = |dependency|::add(
        builder,
        |dependency|::from_source(Source::Path {{ location: "../shared" }}),
    );
    _ = |dependency|::add(
        builder,
        |dependency|::from_source(Source::Path {{ location: "../left" }}),
        @allowed_left[..],
    );
    _ = |dependency|::add(
        builder,
        |dependency|::from_source(Source::Path {{ location: "../right" }}),
        @allowed_right[..],
    );
    Build::select_provider::<|shared|::LeftService, |left|::LeftCombiner>(builder, {host_target});
    Build::select_provider::<|shared|::RightService, |right|::RightCombiner>(builder, {host_target});
    Build::bind(builder, {host_target}::ProgramEntry, |app|::main);
}}
"#
            )
        } else {
            format!(
                r#"
use main.omg as app;
use {{omega}}/build/dependency.omg;
use {{right}}/main.omg as right;
use {{left}}/main.omg as left;
use {{shared}}/main.omg as shared;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "diamond_app" }};
    let allowed_right: [BoundaryServiceReference; 1] = [Build::service::<|shared|::RightService>(builder)];
    let allowed_left: [BoundaryServiceReference; 1] = [Build::service::<|shared|::LeftService>(builder)];
    _ = |dependency|::add(
        builder,
        |dependency|::from_source(Source::Path {{ location: "../right" }}),
        @allowed_right[..],
    );
    _ = |dependency|::add(
        builder,
        |dependency|::from_source(Source::Path {{ location: "../left" }}),
        @allowed_left[..],
    );
    _ = |dependency|::add(
        builder,
        |dependency|::from_source(Source::Path {{ location: "../shared" }}),
    );
    Build::select_provider::<|shared|::RightService, |right|::RightCombiner>(builder, {host_target});
    Build::select_provider::<|shared|::LeftService, |left|::LeftCombiner>(builder, {host_target});
    Build::bind(builder, {host_target}::ProgramEntry, |app|::main);
}}
"#
            )
        };
        std::fs::write(app_dir.join("build.omg"), app_build).unwrap();

        let app_main = if !reverse_order {
            r#"
use {left}/main.omg as left;
use {right}/main.omg as right;
use {shared}/main.omg as shared;
machine main() crashes? Trap reaches |shared|::LeftService, |shared|::RightService {
    let l: u64 = |left|::compute_left(7u64);
    let r: u64 = |right|::compute_right(7u64);
    match l == 20u64 && r == 39u64 {
        true -> {},
        false -> { crash Trap; },
    }
}
"#
        } else {
            r#"
use {right}/main.omg as right;
use {left}/main.omg as left;
use {shared}/main.omg as shared;
machine main() crashes? Trap reaches |shared|::RightService, |shared|::LeftService {
    let r: u64 = |right|::compute_right(7u64);
    let l: u64 = |left|::compute_left(7u64);
    match l == 20u64 && r == 39u64 {
        true -> {},
        false -> { crash Trap; },
    }
}
"#
        };
        std::fs::write(app_dir.join("main.omg"), app_main).unwrap();

        for (pkg_name, pkg_dir) in [
            ("shared", &shared_dir),
            ("left", &left_dir),
            ("right", &right_dir),
        ] {
            let audit = omega_cmd(pkg_dir)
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
                matches!(audit.status.code(), Some(0 | 3)),
                "[{label}/{pkg_name}] packages audit failed:\n{}",
                combined_output(&audit)
            );
            let stdout = String::from_utf8_lossy(&audit.stdout);
            assert!(
                stdout.contains("fresh-analysis complete"),
                "[{label}/{pkg_name}] unexpected audit report:\n{stdout}"
            );
        }

        let psi_run = omega_cmd(&app_dir)
            .args(["run", "--outputs", "observed", "build.omg"])
            .output()
            .expect("omega run diamond app");
        assert!(
            psi_run.status.success(),
            "[{label}] diamond Psi run failed:\n{}",
            combined_output(&psi_run)
        );
        assert_eq!(
            std::fs::read_to_string(app_dir.join("observed/termination.tsv")).unwrap(),
            "psi\treturn\n"
        );

        let mut build_cmd = omega_cmd(&app_dir);
        build_cmd.args(["build", "--every-validator", "build.omg"]);
        let built = project::build_and_run_command(&mut build_cmd);
        assert!(
            built.compiler.status.success(),
            "[{label}] diamond native build failed:\n{}",
            combined_output(&built.compiler)
        );
        assert!(
            built.execution.unwrap().status.success(),
            "[{label}] diamond native execution failed"
        );

        let emit = omega_cmd(&app_dir)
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
            emit.status.success(),
            "[{label}] --emit-psi failed:\n{}",
            combined_output(&emit)
        );
        let emit_stdout = String::from_utf8_lossy(&emit.stdout);
        let manifest = emit_stdout
            .lines()
            .find_map(|line| line.strip_prefix("Psi manifest "))
            .unwrap_or_else(|| panic!("[{label}] missing Psi manifest line:\n{emit_stdout}"))
            .to_string();

        let inspect = omega_cmd(&app_dir)
            .args(["psi", "inspect", "--artifact", "product.psi"])
            .output()
            .expect("omega psi inspect --artifact");
        assert!(
            inspect.status.success(),
            "[{label}] psi inspect --artifact failed:\n{}",
            combined_output(&inspect)
        );

        let reopen_psi = omega_cmd(&app_dir)
            .args([
                "run",
                "--trusted-artifact",
                &manifest,
                "--outputs",
                "reopened",
                "product.psi",
            ])
            .output()
            .expect("omega run --trusted-artifact");
        assert!(
            reopen_psi.status.success(),
            "[{label}] run --trusted-artifact failed:\n{}",
            combined_output(&reopen_psi)
        );
        assert_eq!(
            std::fs::read_to_string(app_dir.join("reopened/termination.tsv")).unwrap(),
            "psi\treturn\n"
        );

        let mut reopen_native_cmd = omega_cmd(&app_dir);
        reopen_native_cmd.args([
            "--trusted-artifact",
            &manifest,
            "--target",
            host_target,
            "product.psi",
        ]);
        let reopen_built = project::build_and_run_command(&mut reopen_native_cmd);
        assert!(
            reopen_built.compiler.status.success(),
            "[{label}] native --trusted-artifact reopen failed:\n{}",
            combined_output(&reopen_built.compiler)
        );
        assert!(
            reopen_built.execution.unwrap().status.success(),
            "[{label}] reopened native binary execution failed"
        );
    }
}

// ============================================================================
// AXIS 4: Negative soundness torture
// ============================================================================

#[test]
fn axis4_negative_soundness_torture() {
    let negative_cases: &[(&str, &str, &str)] = &[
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
            "machine stuck(remaining: u64) -> u64 terminates by remaining { match remaining == 0u64 { true -> 0u64, false -> stuck(remaining) } }\nmachine main() { _ = stuck(5u64); }",
            "preserves the measure",
        ),
        (
            "missing-service-reach",
            "boundary trait AuditLog { machine ping() reaches none; }\nmachine privileged() reaches AuditLog {}\nmachine restricted() reaches none { privileged(); }\nmachine main() { restricted(); }",
            "reach",
        ),
    ];

    for (name, source, expected_fragment) in negative_cases {
        assert_sound_rejection(name, source, expected_fragment);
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
    match ok {
        true -> x4 as u64,
        false -> 0u64,
    }
}
"#,
    );

    let params: Vec<String> = (0..36usize).map(|i| format!("p{i}: u64")).collect();
    let body: Vec<String> = (0..36usize).map(|i| format!("p{i}")).collect();
    let args: Vec<String> = (0..36usize).map(|i| format!("{i}u64")).collect();
    writeln!(
        source,
        "machine wide_call({}) -> u64 {{ {} }}",
        params.join(", "),
        body.join(" +% ")
    )
    .unwrap();
    writeln!(
        source,
        r#"
machine main() crashes? Trap {{
    let a: u64 = narrow_mix(1u1, 127u7, 8191u13, 2147483647u31, 9223372036854775807u63, -64i7, -4096i13, -1073741824i31, -4611686018427387904i63);
    let b: u64 = wide_call({});
    match a == a && b == 630u64 {{
        true -> {{}},
        false -> {{ crash Trap; }},
    }}
}}
"#,
        args.join(", ")
    )
    .unwrap();

    let dir = project::stage("torture-cross-target", &[("main.omg", &source)]);
    for target in [
        "linux_x86_64",
        "linux_arm64",
        "macos_arm64",
        "windows_x86_64",
        "windows_arm64",
    ] {
        let out_dir = dir.path().join(format!("out-{target}"));
        let report_file = dir.path().join(format!("report-{target}.txt"));
        let output = omega_cmd(dir.path())
            .args([
                "build",
                "--every-validator",
                "--target",
                target,
                "--build-dir",
                out_dir.to_str().unwrap(),
                "--report-file",
                report_file.to_str().unwrap(),
                "main.omg",
            ])
            .output()
            .expect("omega cross-target build runs");
        assert!(
            output.status.success(),
            "[cross-target/{target}] build with --every-validator failed:\n{}",
            combined_output(&output)
        );
        let report = std::fs::read_to_string(&report_file).unwrap_or_default();
        assert!(
            !report.contains("failed"),
            "[cross-target/{target}] validator failure in report:\n{report}"
        );
    }
}
