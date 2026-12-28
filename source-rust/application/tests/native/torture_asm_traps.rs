// Axis 18 torture suite: inline `asm machine` helpers (register clobbers,
// callee-saved preservation, flag preservation under heavy register pressure),
// `crashes? Trap` / `Abort` and `in Trapping` / `!` integer overflow semantics
// (both non-trapping Psi==Native agreement and clean trapping on every boundary),
// and fail-closed negative twins with 0 ICEs.

#[path = "../support/observations.rs"]
mod observations;
use observations::project;
use platform_custody::temporary_directory::TemporaryDirectory;
use std::process::Command;

fn stage_source(source: &str) -> TemporaryDirectory {
    project::stage("torture-asm-traps", &[("main.omg", source)])
}

fn check_x86_source(source: &str) -> (std::process::Output, String) {
    observations::run(
        &stage_source(source),
        &["--check", "--target", "linux_x86_64"],
        &["main.omg"],
    )
}

fn assert_no_ice(label: &str, report: &str) {
    let lowered = report.to_ascii_lowercase();
    assert!(
        !lowered.contains("panicked")
            && !lowered.contains("internal compiler error")
            && !lowered.contains("stack backtrace"),
        "compiler ICE detected for `{label}`:\n{report}"
    );
}

fn assert_rejects_cleanly(label: &str, source: &str) {
    let (output, report) = check_x86_source(source);
    assert_no_ice(label, &report);
    assert!(
        !output.status.success(),
        "negative twin `{label}` unexpectedly succeeded:\n{report}"
    );
}

fn assert_traps_in_psi_and_native(label: &str, source: &str) {
    let psi_scratch = stage_source(source);
    let (psi_output, psi_report) = observations::run(&psi_scratch, &["run"], &["main.omg"]);
    assert_no_ice(&format!("{label} (psi)"), &psi_report);
    assert!(
        !psi_output.status.success(),
        "expected Psi trap for `{label}`, but exited 0:\n{psi_report}"
    );

    let native_scratch = stage_source(source);
    let mut command = Command::new(env!("CARGO_BIN_EXE_omega"));
    command
        .arg("build")
        .arg("main.omg")
        .current_dir(native_scratch.path());
    let result = project::build_and_run_command(&mut command);
    assert_no_ice(&format!("{label} (native build)"), &result.report);
    assert!(
        result.compiler.status.success(),
        "native build failed for trapping case `{label}`:\n{:?}\n{}",
        result.compiler,
        result.report
    );
    let execution = result
        .execution
        .expect("compiled trapping binary must be executed");
    assert!(
        !execution.status.success(),
        "expected native trap for `{label}`, but binary exited 0 (silent wraparound or eliminated trap!):\n{execution:?}"
    );
}

// ============================================================================
// Part A: Inline `asm machine` register clobbers, callee-saved preservation,
// flag preservation, and heavy caller register pressure
// ============================================================================

#[test]
fn asm_machine_clobbers_all_gprs_while_preserving_fourteen_live_caller_values() {
    if !cfg!(target_arch = "x86_64") {
        return;
    }
    let source = r#"
asm machine clobber_caller_saved(seed: u32) -> u32
registers eax = seed
{
    mov ecx, 0x11111111;
    mov edx, 0x22222222;
    mov esi, 0x33333333;
    mov edi, 0x44444444;
    mov r8d, 0x55555555;
    mov r9d, 0x66666666;
    mov r10d, 0x77777777;
    mov r11d, 0x12345678;
    add eax, ecx;
    sub eax, edx;
    add eax, esi;
    sub eax, edi;
    add eax, r8d;
    sub eax, r9d;
    add eax, r10d;
    sub eax, r11d;
    cmp eax, 0;
    test eax, eax;
    ret;
}

asm machine clobber_callee_saved(seed: u32) -> u32
registers eax = seed
{
    mov ebx, 0x10203040;
    mov r12d, 0x01020304;
    mov r13d, 0x05060708;
    mov r14d, 0x090a0b0c;
    mov r15d, 0x0d0e0f10;
    add eax, ebx;
    add eax, r12d;
    add eax, r13d;
    add eax, r14d;
    add eax, r15d;
    cmp ebx, r12d;
    ret;
}

asm machine clobber_all_fourteen(seed: u32) -> u32
registers eax = seed
{
    mov ebx, 3;
    mov ecx, 5;
    mov edx, 7;
    mov esi, 11;
    mov edi, 13;
    mov r8d, 17;
    mov r9d, 19;
    mov r10d, 23;
    mov r11d, 29;
    mov r12d, 31;
    mov r13d, 37;
    mov r14d, 41;
    mov r15d, 43;
    add eax, ebx;
    add eax, ecx;
    add eax, edx;
    add eax, esi;
    add eax, edi;
    add eax, r8d;
    add eax, r9d;
    add eax, r10d;
    add eax, r11d;
    add eax, r12d;
    add eax, r13d;
    add eax, r14d;
    add eax, r15d;
    ret;
}

machine verify_pressure(base: u64) -> bool8
requires base <= 1000u64
{
    let live_00: u64 = base + 101u64;
    let live_01: u64 = base + 202u64;
    let live_02: u64 = base + 303u64;
    let live_03: u64 = base + 404u64;
    let live_04: u64 = base + 505u64;
    let live_05: u64 = base + 606u64;
    let live_06: u64 = base + 707u64;
    let live_07: u64 = base + 808u64;
    let live_08: u64 = base + 909u64;
    let live_09: u64 = base + 1010u64;
    let live_10: u64 = base + 1111u64;
    let live_11: u64 = base + 1212u64;
    let live_12: u64 = base + 1313u64;
    let live_13: u64 = base + 1414u64;

    let first_call: u32 = clobber_caller_saved(0x50000000u32);
    let second_call: u32 = clobber_callee_saved(10u32);
    let third_call: u32 = clobber_all_fourteen(100u32);

    let values_intact: bool8 =
        live_00 == base + 101u64
        && live_01 == base + 202u64
        && live_02 == base + 303u64
        && live_03 == base + 404u64
        && live_04 == base + 505u64
        && live_05 == base + 606u64
        && live_06 == base + 707u64
        && live_07 == base + 808u64
        && live_08 == base + 909u64
        && live_09 == base + 1010u64
        && live_10 == base + 1111u64
        && live_11 == base + 1212u64
        && live_12 == base + 1313u64
        && live_13 == base + 1414u64;

    let results_intact: bool8 =
        first_call == 0x820fedcc_u32
        && second_call == 0x2c405472_u32
        && third_call == 379u32;

    values_intact && results_intact
}

public machine main() crashes? Trap {
    match verify_pressure(42u64) {
        true -> ok(),
        false -> bad()
    };
    machine ok() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    observations::assert_silent_return(|| stage_source(source), &["main.omg"]);
}

#[test]
fn asm_machine_flag_clobbers_and_loops_preserve_caller_comparisons_and_trapping_ops() {
    if !cfg!(target_arch = "x86_64") {
        return;
    }
    let source = r#"
asm machine leave_zf_set(seed: u32) -> u32
registers eax = seed
{
    mov ecx, eax;
    sub ecx, eax;
    add eax, 7;
    cmp ecx, 0;
    ret;
}

asm machine leave_zf_clear(seed: u32) -> u32
registers eax = seed
{
    mov ecx, 1;
    test ecx, ecx;
    add eax, 13;
    ret;
}

asm machine accumulate_loop(count: u32) -> u32
requires count <= 20u32
terminates?
registers ecx = count
{
    mov eax, 0;
    mov ebx, 0;
    transition -> header;

    asm machine header {
        test ecx, ecx;
        jz done;
        transition -> body;

        asm machine body
        requires ecx > 0u32
        {
            add eax, ecx;
            add ebx, 2;
            sub ecx, 1;
            jmp header;
        }
    }

    asm machine done
    requires ecx == 0u32
    {
        add eax, ebx;
        ret;
    }
}

machine verify_flags_and_interleaving(alpha: u64, beta: u64, gamma: i64) -> bool8
requires alpha == 100u64 && beta == 200u64 && gamma == -50i64
terminates?
crashes? Trap
{
    let less_before: bool8 = alpha < beta;
    let equal_before: bool8 = alpha == beta;
    let negative_before: bool8 = gamma < 0i64;

    let zf_set_result: u32 = leave_zf_set(5u32);
    let product_live: u64 = alpha *! beta;
    let zf_clear_result: u32 = leave_zf_clear(zf_set_result);
    let quotient_live: i64 = gamma /! 5i64;
    let remainder_live: i64 = gamma %! 7i64;
    let shifted_live: u64 = alpha <<! 3u64;
    let loop_result: u32 = accumulate_loop(10u32);

    let after_checks: bool8 =
        less_before
        && !equal_before
        && negative_before
        && alpha < beta
        && alpha != beta
        && gamma < 0i64
        && zf_set_result == 12u32
        && zf_clear_result == 25u32
        && product_live == 20000u64
        && quotient_live == -10i64
        && remainder_live == -1i64
        && shifted_live == 800u64
        && loop_result == 75u32;

    after_checks
}

public machine main() terminates? crashes? Trap {
    match verify_flags_and_interleaving(100u64, 200u64, -50i64) {
        true -> ok(),
        false -> bad()
    };
    machine ok() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    observations::assert_silent_return(|| stage_source(source), &["main.omg"]);
}

#[test]
fn asm_machine_pushfq_fences_and_hints_preserve_caller_state_natively() {
    if !cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        return;
    }
    let source = r#"
machine snapshot_rflags() -> u64 reaches none {
    mutable flags: u64 = 0u64;
    read_flags(@write flags);
    flags
    asm machine read_flags(dst: @write u64) {
        lfence;
        sfence;
        mfence;
        nop;
        pause;
        pushfq $dst;
        ret;
    }
}

public machine main() crashes? Trap {
    let keep_0: u64 = 0x1122334455667788u64;
    let keep_1: u64 = 0x99aabbccddeeff00u64;
    let keep_2: u64 = 0x0f1e2d3c4b5a6978u64;
    let keep_3: u64 = 0xfedcba9876543210u64;
    let keep_4: u64 = 0x0123456789abcdefu64;
    let keep_5: u64 = 0x55555555aaaaaaaa_u64;

    let flags_first: u64 = snapshot_rflags();
    let flags_second: u64 = snapshot_rflags();

    // Bit 1 of x86-64 RFLAGS is architecturally always 1.
    let ok: bool8 =
        ((flags_first & 2u64) == 2u64)
        && ((flags_second & 2u64) == 2u64)
        && keep_0 == 0x1122334455667788u64
        && keep_1 == 0x99aabbccddeeff00u64
        && keep_2 == 0x0f1e2d3c4b5a6978u64
        && keep_3 == 0xfedcba9876543210u64
        && keep_4 == 0x0123456789abcdefu64
        && keep_5 == 0x55555555aaaaaaaa_u64;

    transition ok {
        true -> done(),
        false -> bad()
    }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    let scratch = stage_source(source);
    let output_directory = scratch.path().join("out");
    let build_output = project::omega(
        scratch.path(),
        &[
            "build",
            "--target",
            "linux_x86_64",
            "--build-dir",
            output_directory.to_str().unwrap(),
            "main.omg",
        ],
    );
    assert!(
        build_output.status.success(),
        "native build for pushfq/fences failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&build_output.stdout),
        String::from_utf8_lossy(&build_output.stderr),
    );
    let executable_path = output_directory.join("omega-program");
    let run = Command::new(&executable_path).output().unwrap();
    assert!(
        run.status.success(),
        "native pushfq/fences binary failed: status={:?} stderr={}",
        run.status.code(),
        String::from_utf8_lossy(&run.stderr)
    );
}

// ============================================================================
// Part B: Non-trapping boundary matrix (Psi == Native bit-for-bit!) and
// Trapping overflow / div-by-zero / shift-overflow / Abort crash matrix
// ============================================================================

#[test]
fn trapping_non_overflow_boundaries_and_in_trapping_domain_match_psi_and_native() {
    let source = r#"
use {omega}/language/core/numeric/numeric_policy.omg;

machine check_u8(max_val: u8, one: u8, zero: u8, shift_seven: u8) -> bool8 crashes? Trap {
    let trapped_max: u8 in |numeric_policy|::Trapping = max_val as + |numeric_policy|::Trapping;
    let trapped_one: u8 in |numeric_policy|::Trapping = one as + |numeric_policy|::Trapping;
    let sum_domain: u8 = ((trapped_max - one) + trapped_one) as - |numeric_policy|::Trapping;
    let mul_domain: u8 = (trapped_max * one) as - |numeric_policy|::Trapping;
    let div_domain: u8 = (trapped_max / one) as - |numeric_policy|::Trapping;
    let rem_domain: u8 = (trapped_max % one) as - |numeric_policy|::Trapping;
    let shl_domain: u8 = (trapped_one << shift_seven) as - |numeric_policy|::Trapping;
    let shr_domain: u8 = (trapped_max >> shift_seven) as - |numeric_policy|::Trapping;

    sum_domain == 255u8
        && mul_domain == 255u8
        && div_domain == 255u8
        && rem_domain == 0u8
        && shl_domain == 128u8
        && shr_domain == 1u8
        && (max_val +! zero) == 255u8
        && (zero -! zero) == 0u8
        && (zero *! max_val) == 0u8
}

machine check_i8(min_val: i8, max_val: i8, one: i8, neg_one: i8) -> bool8 crashes? Trap {
    let trapped_min: i8 in |numeric_policy|::Trapping = min_val as + |numeric_policy|::Trapping;
    let trapped_max: i8 in |numeric_policy|::Trapping = max_val as + |numeric_policy|::Trapping;
    let trapped_neg_one: i8 in |numeric_policy|::Trapping = neg_one as + |numeric_policy|::Trapping;
    let sum_ok: i8 = ((trapped_min + one) - one) as - |numeric_policy|::Trapping;
    let div_ok: i8 = (trapped_max / neg_one) as - |numeric_policy|::Trapping;
    let shl_neg_ok: i8 = (trapped_neg_one << 7u8) as - |numeric_policy|::Trapping;
    let shl_pos_ok: i8 = ((one as + |numeric_policy|::Trapping) << 6u8) as - |numeric_policy|::Trapping;
    let shr_min_ok: i8 = (trapped_min >> 7i8) as - |numeric_policy|::Trapping;

    sum_ok == -128i8
        && div_ok == -127i8
        && shl_neg_ok == -128i8
        && shl_pos_ok == 64i8
        && shr_min_ok == -1i8
        && (min_val /! one) == -128i8
        && (min_val %! one) == 0i8
        && (max_val *! neg_one) == -127i8
}

machine check_u16_i16(u_max: u16, i_min: i16, i_max: i16) -> bool8 crashes? Trap {
    let u_ok: bool8 =
        ((u_max -! 1u16) +! 1u16) == 65535u16
        && (1u16 <<! 15u16) == 32768u16
        && (u_max >>! 15u16) == 1u16
        && (u_max /! 255u16) == 257u16
        && (u_max %! 255u16) == 0u16;
    let i_ok: bool8 =
        ((i_min +! 1i16) -! 1i16) == -32768i16
        && (i_max /! -1i16) == -32767i16
        && (-1i16 <<! 15u16) == -32768i16
        && (1i16 <<! 14u16) == 16384i16
        && (i_min >>! 15i16) == -1i16;
    u_ok && i_ok
}

machine check_u32_i32(u_max: u32, i_min: i32, i_max: i32) -> bool8 crashes? Trap {
    let trapped_u: u32 in |numeric_policy|::Trapping = u_max as + |numeric_policy|::Trapping;
    let trapped_i: i32 in |numeric_policy|::Trapping = i_min as + |numeric_policy|::Trapping;
    let u_ok: bool8 =
        (((trapped_u - 1u32) + 1u32) as - |numeric_policy|::Trapping) == 4294967295u32
        && (1u32 <<! 31u32) == 2147483648u32
        && (u_max >>! 31u32) == 1u32
        && (65535u32 *! 65537u32) == 4294967295u32;
    let i_ok: bool8 =
        (((trapped_i + 1i32) - 1i32) as - |numeric_policy|::Trapping) == -2147483648i32
        && (i_max /! -1i32) == -2147483647i32
        && (-1i32 <<! 31u32) == -2147483648i32
        && (1i32 <<! 30u32) == 1073741824i32
        && (i_min >>! 31i32) == -1i32;
    u_ok && i_ok
}

machine check_u64_i64(u_max: u64, i_min: i64, i_max: i64) -> bool8 crashes? Trap {
    let trapped_u: u64 in |numeric_policy|::Trapping = u_max as + |numeric_policy|::Trapping;
    let trapped_i: i64 in |numeric_policy|::Trapping = i_min as + |numeric_policy|::Trapping;
    let u_ok: bool8 =
        (((trapped_u - 1u64) + 1u64) as - |numeric_policy|::Trapping) == 18446744073709551615u64
        && (1u64 <<! 63u64) == 9223372036854775808u64
        && (u_max >>! 63u64) == 1u64
        && (4294967295u64 *! 4294967297u64) == 18446744073709551615u64
        && (u_max /! 1u64) == 18446744073709551615u64
        && (u_max %! 1u64) == 0u64;
    let i_ok: bool8 =
        (((trapped_i + 1i64) - 1i64) as - |numeric_policy|::Trapping) == -9223372036854775808i64
        && (i_max /! -1i64) == -9223372036854775807i64
        && (-1i64 <<! 63u64) == -9223372036854775808i64
        && (1i64 <<! 62u64) == 4611686018427387904i64
        && (i_min >>! 63i64) == -1i64
        && (i_min /! 1i64) == -9223372036854775808i64
        && (i_min %! 1i64) == 0i64;
    u_ok && i_ok
}

machine maybe_abort(should_abort: bool8) -> u32 crashes? Abort {
    transition should_abort {
        true -> fail(),
        false -> pass()
    }
    machine fail() crashes Abort { crash Abort; }
    machine pass() -> u32 { 77u32 }
}

public machine main() crashes? Trap crashes? Abort {
    let ok: bool8 =
        check_u8(255u8, 1u8, 0u8, 7u8)
        && check_i8(-128i8, 127i8, 1i8, -1i8)
        && check_u16_i16(65535u16, -32768i16, 32767i16)
        && check_u32_i32(4294967295u32, -2147483648i32, 2147483647i32)
        && check_u64_i64(18446744073709551615u64, -9223372036854775808i64, 9223372036854775807i64)
        && maybe_abort(false) == 77u32;

    transition ok {
        true -> done(),
        false -> bad()
    }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    observations::assert_silent_return(|| stage_source(source), &["main.omg"]);
}

#[test]
fn trapping_overflows_div_by_zero_shifts_and_aborts_crash_cleanly_in_psi_and_native() {
    let cases: &[(&str, &str)] = &[
        (
            "u8_add_overflow",
            "machine f(left: u8, right: u8) -> u8 crashes? Trap { left +! right }
             public machine main() crashes? Trap { let _unused: u8 = f(255u8, 1u8); }",
        ),
        (
            "i8_add_pos_overflow",
            "machine f(left: i8, right: i8) -> i8 crashes? Trap { left +! right }
             public machine main() crashes? Trap { let _unused: i8 = f(127i8, 1i8); }",
        ),
        (
            "i8_add_neg_overflow",
            "machine f(left: i8, right: i8) -> i8 crashes? Trap { left +! right }
             public machine main() crashes? Trap { let _unused: i8 = f(-128i8, -1i8); }",
        ),
        (
            "u16_add_overflow",
            "machine f(left: u16, right: u16) -> u16 crashes? Trap { left +! right }
             public machine main() crashes? Trap { let _unused: u16 = f(65535u16, 1u16); }",
        ),
        (
            "i32_add_overflow",
            "machine f(left: i32, right: i32) -> i32 crashes? Trap { left +! right }
             public machine main() crashes? Trap { let _unused: i32 = f(2147483647i32, 1i32); }",
        ),
        (
            "u64_add_overflow_in_trapping",
            "use {omega}/language/core/numeric/numeric_policy.omg;
             machine f(left: u64 in |numeric_policy|::Trapping, right: u64) -> u64 in |numeric_policy|::Trapping crashes? Trap { left + right }
             public machine main() crashes? Trap { let _unused: u64 in |numeric_policy|::Trapping = f(18446744073709551615u64 as + |numeric_policy|::Trapping, 1u64); }",
        ),
        (
            "i64_add_overflow_in_trapping",
            "use {omega}/language/core/numeric/numeric_policy.omg;
             machine f(left: i64 in |numeric_policy|::Trapping, right: i64) -> i64 in |numeric_policy|::Trapping crashes? Trap { left + right }
             public machine main() crashes? Trap { let _unused: i64 in |numeric_policy|::Trapping = f(9223372036854775807i64 as + |numeric_policy|::Trapping, 1i64); }",
        ),
        (
            "u8_sub_underflow",
            "machine f(left: u8, right: u8) -> u8 crashes? Trap { left -! right }
             public machine main() crashes? Trap { let _unused: u8 = f(0u8, 1u8); }",
        ),
        (
            "i8_sub_underflow",
            "machine f(left: i8, right: i8) -> i8 crashes? Trap { left -! right }
             public machine main() crashes? Trap { let _unused: i8 = f(-128i8, 1i8); }",
        ),
        (
            "i8_sub_overflow",
            "machine f(left: i8, right: i8) -> i8 crashes? Trap { left -! right }
             public machine main() crashes? Trap { let _unused: i8 = f(127i8, -1i8); }",
        ),
        (
            "u64_sub_underflow_in_trapping",
            "use {omega}/language/core/numeric/numeric_policy.omg;
             machine f(left: u64 in |numeric_policy|::Trapping, right: u64) -> u64 in |numeric_policy|::Trapping crashes? Trap { left - right }
             public machine main() crashes? Trap { let _unused: u64 in |numeric_policy|::Trapping = f(0u64 as + |numeric_policy|::Trapping, 1u64); }",
        ),
        (
            "i64_sub_underflow",
            "machine f(left: i64, right: i64) -> i64 crashes? Trap { left -! right }
             public machine main() crashes? Trap { let _unused: i64 = f(-9223372036854775808i64, 1i64); }",
        ),
        (
            "u8_mul_overflow",
            "machine f(left: u8, right: u8) -> u8 crashes? Trap { left *! right }
             public machine main() crashes? Trap { let _unused: u8 = f(16u8, 16u8); }",
        ),
        (
            "i8_mul_min_neg_one",
            "machine f(left: i8, right: i8) -> i8 crashes? Trap { left *! right }
             public machine main() crashes? Trap { let _unused: i8 = f(-128i8, -1i8); }",
        ),
        (
            "u32_mul_overflow",
            "machine f(left: u32, right: u32) -> u32 crashes? Trap { left *! right }
             public machine main() crashes? Trap { let _unused: u32 = f(65536u32, 65536u32); }",
        ),
        (
            "u64_mul_overflow",
            "machine f(left: u64, right: u64) -> u64 crashes? Trap { left *! right }
             public machine main() crashes? Trap { let _unused: u64 = f(4294967296u64, 4294967296u64); }",
        ),
        (
            "i64_mul_min_neg_one_in_trapping",
            "use {omega}/language/core/numeric/numeric_policy.omg;
             machine f(left: i64 in |numeric_policy|::Trapping, right: i64) -> i64 in |numeric_policy|::Trapping crashes? Trap { left * right }
             public machine main() crashes? Trap { let _unused: i64 in |numeric_policy|::Trapping = f(-9223372036854775808i64 as + |numeric_policy|::Trapping, -1i64); }",
        ),
        (
            "u8_div_zero",
            "machine f(left: u8, right: u8) -> u8 crashes? Trap { left /! right }
             public machine main() crashes? Trap { let _unused: u8 = f(10u8, 0u8); }",
        ),
        (
            "i32_rem_zero",
            "machine f(left: i32, right: i32) -> i32 crashes? Trap { left %! right }
             public machine main() crashes? Trap { let _unused: i32 = f(10i32, 0i32); }",
        ),
        (
            "u64_div_zero_in_trapping",
            "use {omega}/language/core/numeric/numeric_policy.omg;
             machine f(left: u64 in |numeric_policy|::Trapping, right: u64) -> u64 in |numeric_policy|::Trapping crashes? Trap { left / right }
             public machine main() crashes? Trap { let _unused: u64 in |numeric_policy|::Trapping = f(42u64 as + |numeric_policy|::Trapping, 0u64); }",
        ),
        (
            "i8_div_min_neg_one",
            "machine f(left: i8, right: i8) -> i8 crashes? Trap { left /! right }
             public machine main() crashes? Trap { let _unused: i8 = f(-128i8, -1i8); }",
        ),
        (
            "i64_div_min_neg_one",
            "machine f(left: i64, right: i64) -> i64 crashes? Trap { left /! right }
             public machine main() crashes? Trap { let _unused: i64 = f(-9223372036854775808i64, -1i64); }",
        ),
        (
            "i64_rem_min_neg_one",
            "machine f(left: i64, right: i64) -> i64 crashes? Trap { left %! right }
             public machine main() crashes? Trap { let _unused: i64 = f(-9223372036854775808i64, -1i64); }",
        ),
        (
            "u8_shl_count_eq_width",
            "machine f(value: u8, count: u8) -> u8 crashes? Trap { value <<! count }
             public machine main() crashes? Trap { let _unused: u8 = f(1u8, 8u8); }",
        ),
        (
            "u64_shl_count_eq_width",
            "machine f(value: u64, count: u64) -> u64 crashes? Trap { value <<! count }
             public machine main() crashes? Trap { let _unused: u64 = f(1u64, 64u64); }",
        ),
        (
            "i64_shr_negative_count",
            "machine f(value: i64, count: i64) -> i64 crashes? Trap { value >>! count }
             public machine main() crashes? Trap { let _unused: i64 = f(16i64, -1i64); }",
        ),
        (
            "u8_shl_msb_overflow",
            "machine f(value: u8, count: u8) -> u8 crashes? Trap { value <<! count }
             public machine main() crashes? Trap { let _unused: u8 = f(128u8, 1u8); }",
        ),
        (
            "u64_shl_msb_overflow_in_trapping",
            "use {omega}/language/core/numeric/numeric_policy.omg;
             machine f(value: u64 in |numeric_policy|::Trapping, count: u64) -> u64 in |numeric_policy|::Trapping crashes? Trap { value << count }
             public machine main() crashes? Trap { let _unused: u64 in |numeric_policy|::Trapping = f(9223372036854775808u64 as + |numeric_policy|::Trapping, 1u64); }",
        ),
        (
            "i8_shl_sign_flip_overflow",
            "machine f(value: i8, count: u8) -> i8 crashes? Trap { value <<! count }
             public machine main() crashes? Trap { let _unused: i8 = f(1i8, 7u8); }",
        ),
        (
            "i64_shl_sign_flip_overflow",
            "machine f(value: i64, count: u64) -> i64 crashes? Trap { value <<! count }
             public machine main() crashes? Trap { let _unused: i64 = f(1i64, 63u64); }",
        ),
        (
            "i64_shl_negative_overflow",
            "machine f(value: i64, count: u64) -> i64 crashes? Trap { value <<! count }
             public machine main() crashes? Trap { let _unused: i64 = f(-4611686018427387905i64, 1u64); }",
        ),
        (
            "explicit_crash_abort",
            "machine fail() crashes Abort { crash Abort; }
             public machine main() crashes? Abort { fail(); }",
        ),
        (
            "explicit_crash_trap",
            "machine fail() crashes Trap { crash Trap; }
             public machine main() crashes? Trap { fail(); }",
        ),
    ];

    for (label, source) in cases {
        assert_traps_in_psi_and_native(label, source);
    }
}

// ============================================================================
// Part C: Negative twins — MUST fail closed with 0 ICEs!
// ============================================================================

#[test]
fn negative_twins_undeclared_trap_or_abort_fail_closed_with_zero_ices() {
    let cases: &[(&str, &str)] = &[
        (
            "undeclared_trap_add",
            "machine f(left: u32, right: u32) -> u32 { left +! right }
             public machine main() { let _x: u32 = f(1u32, 2u32); }",
        ),
        (
            "undeclared_trap_sub",
            "machine f(left: u32, right: u32) -> u32 { left -! right }
             public machine main() { let _x: u32 = f(2u32, 1u32); }",
        ),
        (
            "undeclared_trap_mul",
            "machine f(left: u32, right: u32) -> u32 { left *! right }
             public machine main() { let _x: u32 = f(2u32, 3u32); }",
        ),
        (
            "undeclared_trap_div",
            "machine f(left: u32, right: u32) -> u32 { left /! right }
             public machine main() { let _x: u32 = f(6u32, 2u32); }",
        ),
        (
            "undeclared_trap_rem",
            "machine f(left: u32, right: u32) -> u32 { left %! right }
             public machine main() { let _x: u32 = f(6u32, 2u32); }",
        ),
        (
            "undeclared_trap_shl",
            "machine f(left: u32, right: u32) -> u32 { left <<! right }
             public machine main() { let _x: u32 = f(1u32, 2u32); }",
        ),
        (
            "undeclared_trap_shr",
            "machine f(left: u32, right: u32) -> u32 { left >>! right }
             public machine main() { let _x: u32 = f(8u32, 1u32); }",
        ),
        (
            "undeclared_trap_in_trapping_domain_add",
            "use {omega}/language/core/numeric/numeric_policy.omg;
             machine f(left: u64 in |numeric_policy|::Trapping, right: u64) -> u64 in |numeric_policy|::Trapping { left + right }
             public machine main() { let _x: u64 in |numeric_policy|::Trapping = f(1u64 as + |numeric_policy|::Trapping, 2u64); }",
        ),
        (
            "undeclared_trap_in_trapping_domain_shl",
            "use {omega}/language/core/numeric/numeric_policy.omg;
             machine f(left: u64 in |numeric_policy|::Trapping, right: u64) -> u64 in |numeric_policy|::Trapping { left << right }
             public machine main() { let _x: u64 in |numeric_policy|::Trapping = f(1u64 as + |numeric_policy|::Trapping, 2u64); }",
        ),
        (
            "caller_missing_crashes_trap_for_callee",
            "machine callee(left: u32, right: u32) -> u32 crashes? Trap { left +! right }
             public machine main() { let _x: u32 = callee(1u32, 2u32); }",
        ),
        (
            "crash_abort_in_trap_only_machine",
            "public machine main() crashes? Trap { crash Abort; }",
        ),
        (
            "crash_trap_in_abort_only_machine",
            "public machine main() crashes? Abort { crash Trap; }",
        ),
        (
            "calling_abort_callee_from_trap_only_caller",
            "machine aborting() crashes Abort { crash Abort; }
             public machine main() crashes? Trap { aborting(); }",
        ),
    ];

    for (label, source) in cases {
        assert_rejects_cleanly(label, source);
    }
}

#[test]
fn negative_twins_invalid_or_unauthorized_asm_fail_closed_with_zero_ices() {
    let cases: &[(&str, &str)] = &[
        (
            "unknown_mnemonic",
            "asm machine bad() -> u32 { frobnicate eax, 1; ret; }
             public machine main() { let _x: u32 = bad(); }",
        ),
        (
            "refused_syscall_mnemonic",
            "asm machine bad() { syscall; ret; }
             public machine main() { bad(); }",
        ),
        (
            "refused_ud2_mnemonic",
            "asm machine bad() { ud2; ret; }
             public machine main() { bad(); }",
        ),
        (
            "refused_int3_mnemonic",
            "asm machine bad() { int3; ret; }
             public machine main() { bad(); }",
        ),
        (
            "wrong_operand_count_mov",
            "asm machine bad() -> u32 { mov eax; ret; }
             public machine main() { let _x: u32 = bad(); }",
        ),
        (
            "wrong_operand_count_add",
            "asm machine bad() -> u32 { mov eax, 1; add eax, 1, 2; ret; }
             public machine main() { let _x: u32 = bad(); }",
        ),
        (
            "unmodeled_8bit_register_alias",
            "asm machine bad() -> u32 { mov al, 1; ret; }
             public machine main() { let _x: u32 = bad(); }",
        ),
        (
            "unmodeled_16bit_register_alias",
            "asm machine bad() -> u32 { mov ax, 1; ret; }
             public machine main() { let _x: u32 = bad(); }",
        ),
        (
            "uninitialized_register_read",
            "asm machine bad() -> u32 { mov eax, ebx; ret; }
             public machine main() { let _x: u32 = bad(); }",
        ),
        (
            "duplicate_register_binding",
            "asm machine bad(first: u32, second: u32) -> u32
             registers eax = first, eax = second
             { ret; }
             public machine main() { let _x: u32 = bad(1u32, 2u32); }",
        ),
        (
            "missing_terminator_fallthrough",
            "asm machine bad() -> u32 { mov eax, 42; }
             public machine main() { let _x: u32 = bad(); }",
        ),
        (
            "retired_anonymous_asm_block",
            "public machine main() { asm { nop; } }",
        ),
        (
            "unauthorized_cli",
            "asm machine bad() reaches none { cli; ret; }
             public machine main() { bad(); }",
        ),
        (
            "unauthorized_sti",
            "asm machine bad() reaches none { sti; ret; }
             public machine main() { bad(); }",
        ),
        (
            "unauthorized_hlt",
            "asm machine bad() reaches none { hlt; ret; }
             public machine main() { bad(); }",
        ),
        (
            "unauthorized_popfq",
            "asm machine bad(flags: u64) reaches none { popfq flags; ret; }
             public machine main() { bad(2u64); }",
        ),
        (
            "unauthorized_wbinvd",
            "asm machine bad() reaches none { wbinvd; ret; }
             public machine main() { bad(); }",
        ),
        (
            "unauthorized_port_out",
            "asm machine bad(port: u16, value: u8) reaches none { out port, value; ret; }
             public machine main() { bad(0x80u16, 1u8); }",
        ),
        (
            "unauthorized_software_int",
            "asm machine bad() reaches none { int 0x80; ret; }
             public machine main() { bad(); }",
        ),
    ];

    for (label, source) in cases {
        assert_rejects_cleanly(label, source);
    }
}
