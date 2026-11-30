//! Trapping arithmetic, shifts, and conversions on partial fixed-width integers
//! (`1..=63` bits) agree between Psi interpretation and native execution.
use std::process::Command;

use super::program;

fn assert_trap_agreement(source: &str) {
    let (psi_output, psi_detail) = program::invoke(source, &["run"]);
    assert!(
        !psi_output.status.success(),
        "expected Psi trapping crash:\n{psi_detail}"
    );

    let scratch = program::project::stage("omega-trapping-native", &[("main.omg", source)]);
    let mut command = Command::new(env!("CARGO_BIN_EXE_omega"));
    command
        .arg("build")
        .arg("main.omg")
        .current_dir(scratch.path());
    let result = program::project::build_and_run_command(&mut command);
    assert!(
        result.compiler.status.success(),
        "expected native build to succeed for trapping program:\n{:?}\n{}",
        result.compiler,
        result.report
    );
    let execution = result.execution.expect("compiled trapping binary must run");
    assert!(
        !execution.status.success(),
        "expected native trapping crash, got exit 0:\n{execution:?}"
    );
}

#[test]
fn partial_width_trapping_operations_agree_natively_and_on_psi() {
    program::assert_silent_return(
        r"
machine add_u1(a: u1, b: u1) -> u1 crashes Trap { ((a as +Trapping) + b) as -Trapping }
machine sub_u1(a: u1, b: u1) -> u1 crashes Trap { ((a as +Trapping) - b) as -Trapping }
machine mul_u1(a: u1, b: u1) -> u1 crashes Trap { ((a as +Trapping) * b) as -Trapping }
machine div_u1(a: u1, b: u1) -> u1 crashes Trap { ((a as +Trapping) / b) as -Trapping }
machine rem_u1(a: u1, b: u1) -> u1 crashes Trap { ((a as +Trapping) % b) as -Trapping }
machine shl_u1(a: u1, c: u1) -> u1 crashes Trap { ((a as +Trapping) << c) as -Trapping }
machine shr_u1(a: u1, c: u1) -> u1 crashes Trap { ((a as +Trapping) >> c) as -Trapping }

machine add_i1(a: i1, b: i1) -> i1 crashes Trap { ((a as +Trapping) + b) as -Trapping }
machine sub_i1(a: i1, b: i1) -> i1 crashes Trap { ((a as +Trapping) - b) as -Trapping }
machine mul_i1(a: i1, b: i1) -> i1 crashes Trap { ((a as +Trapping) * b) as -Trapping }
machine div_i1(a: i1, b: i1) -> i1 crashes Trap { ((a as +Trapping) / b) as -Trapping }
machine rem_i1(a: i1, b: i1) -> i1 crashes Trap { ((a as +Trapping) % b) as -Trapping }
machine shl_i1(a: i1, c: u1) -> i1 crashes Trap { ((a as +Trapping) << c) as -Trapping }
machine shr_i1(a: i1, c: u1) -> i1 crashes Trap { ((a as +Trapping) >> c) as -Trapping }

machine add_u13(a: u13, b: u13) -> u13 crashes Trap { ((a as +Trapping) + b) as -Trapping }
machine sub_u13(a: u13, b: u13) -> u13 crashes Trap { ((a as +Trapping) - b) as -Trapping }
machine mul_u13(a: u13, b: u13) -> u13 crashes Trap { ((a as +Trapping) * b) as -Trapping }
machine div_u13(a: u13, b: u13) -> u13 crashes Trap { ((a as +Trapping) / b) as -Trapping }
machine rem_u13(a: u13, b: u13) -> u13 crashes Trap { ((a as +Trapping) % b) as -Trapping }
machine shl_u13(a: u13, c: u13) -> u13 crashes Trap { ((a as +Trapping) << c) as -Trapping }
machine shl_u13_signed_count(a: u13, c: i13) -> u13 crashes Trap { ((a as +Trapping) << c) as -Trapping }
machine shr_u13(a: u13, c: u13) -> u13 crashes Trap { ((a as +Trapping) >> c) as -Trapping }

machine add_i13(a: i13, b: i13) -> i13 crashes Trap { ((a as +Trapping) + b) as -Trapping }
machine sub_i13(a: i13, b: i13) -> i13 crashes Trap { ((a as +Trapping) - b) as -Trapping }
machine mul_i13(a: i13, b: i13) -> i13 crashes Trap { ((a as +Trapping) * b) as -Trapping }
machine div_i13(a: i13, b: i13) -> i13 crashes Trap { ((a as +Trapping) / b) as -Trapping }
machine rem_i13(a: i13, b: i13) -> i13 crashes Trap { ((a as +Trapping) % b) as -Trapping }
machine shl_i13(a: i13, c: u13) -> i13 crashes Trap { ((a as +Trapping) << c) as -Trapping }
machine shr_i13(a: i13, c: i13) -> i13 crashes Trap { ((a as +Trapping) >> c) as -Trapping }

machine add_u63(a: u63, b: u63) -> u63 crashes Trap { ((a as +Trapping) + b) as -Trapping }
machine sub_i63(a: i63, b: i63) -> i63 crashes Trap { ((a as +Trapping) - b) as -Trapping }

machine main() crashes Trap {
    let ok_u1: bool = add_u1(0u1, 1u1) == 1u1
        && sub_u1(1u1, 1u1) == 0u1
        && mul_u1(1u1, 1u1) == 1u1
        && div_u1(1u1, 1u1) == 1u1
        && rem_u1(1u1, 1u1) == 0u1
        && shl_u1(1u1, 0u1) == 1u1
        && shr_u1(1u1, 0u1) == 1u1;

    let ok_i1: bool = add_i1(-1i1, 0i1) == -1i1
        && sub_i1(0i1, 0i1) == 0i1
        && mul_i1(-1i1, 0i1) == 0i1
        && div_i1(0i1, -1i1) == 0i1
        && rem_i1(0i1, -1i1) == 0i1
        && shl_i1(-1i1, 0u1) == -1i1
        && shr_i1(-1i1, 0u1) == -1i1;

    let ok_u13: bool = add_u13(4000u13, 4191u13) == 8191u13
        && sub_u13(8191u13, 8191u13) == 0u13
        && mul_u13(63u13, 130u13) == 8190u13
        && div_u13(8191u13, 13u13) == 630u13
        && rem_u13(8191u13, 13u13) == 1u13
        && shl_u13(1u13, 12u13) == 4096u13
        && shl_u13_signed_count(1u13, 12i13) == 4096u13
        && shr_u13(4096u13, 12u13) == 1u13;

    let ok_i13: bool = add_i13(4000i13, 95i13) == 4095i13
        && sub_i13(-4000i13, 96i13) == -4096i13
        && mul_i13(-64i13, 64i13) == -4096i13
        && div_i13(-4096i13, 2i13) == -2048i13
        && rem_i13(-4096i13, 3i13) == -1i13
        && shl_i13(-1i13, 12u13) == -4096i13
        && shr_i13(-4096i13, 12i13) == -1i13;

    let ok_63: bool = add_u63(9223372036854775806u63, 1u63) == 9223372036854775807u63
        && sub_i63(-4611686018427387903i63, 1i63) == -4611686018427387904i63;

    match ok_u1 && ok_i1 && ok_u13 && ok_i13 && ok_63 {
        true -> {},
        false -> { crash Trap; },
    }
}
",
    );
}

#[test]
fn partial_width_trapping_overflows_and_invalid_inputs_crash_natively_and_on_psi() {
    let cases = [
        // u13 add overflow (8191 + 1)
        "machine f(a: u13, b: u13) -> u13 crashes Trap { ((a as +Trapping) + b) as -Trapping }
         machine main() crashes Trap { let _x: u13 = f(8191u13, 1u13); }",
        // u13 sub underflow (0 - 1)
        "machine f(a: u13, b: u13) -> u13 crashes Trap { ((a as +Trapping) - b) as -Trapping }
         machine main() crashes Trap { let _x: u13 = f(0u13, 1u13); }",
        // u13 mul overflow (128 * 64 = 8192)
        "machine f(a: u13, b: u13) -> u13 crashes Trap { ((a as +Trapping) * b) as -Trapping }
         machine main() crashes Trap { let _x: u13 = f(128u13, 64u13); }",
        // i13 add overflow (4095 + 1)
        "machine f(a: i13, b: i13) -> i13 crashes Trap { ((a as +Trapping) + b) as -Trapping }
         machine main() crashes Trap { let _x: i13 = f(4095i13, 1i13); }",
        // i13 sub underflow (-4096 - 1)
        "machine f(a: i13, b: i13) -> i13 crashes Trap { ((a as +Trapping) - b) as -Trapping }
         machine main() crashes Trap { let _x: i13 = f(-4096i13, 1i13); }",
        // i13 MIN / -1
        "machine f(a: i13, b: i13) -> i13 crashes Trap { ((a as +Trapping) / b) as -Trapping }
         machine main() crashes Trap { let _x: i13 = f(-4096i13, -1i13); }",
        // i13 MIN % -1
        "machine f(a: i13, b: i13) -> i13 crashes Trap { ((a as +Trapping) % b) as -Trapping }
         machine main() crashes Trap { let _x: i13 = f(-4096i13, -1i13); }",
        // u13 shift count >= width
        "machine f(a: u13, c: u13) -> u13 crashes Trap { ((a as +Trapping) << c) as -Trapping }
         machine main() crashes Trap { let _x: u13 = f(1u13, 13u13); }",
        // u13 negative signed shift count
        "machine f(a: u13, c: i13) -> u13 crashes Trap { ((a as +Trapping) >> c) as -Trapping }
         machine main() crashes Trap { let _x: u13 = f(1u13, -1i13); }",
        // u13 shift left overflow (4096 << 1 = 8192)
        "machine f(a: u13, c: u13) -> u13 crashes Trap { ((a as +Trapping) << c) as -Trapping }
         machine main() crashes Trap { let _x: u13 = f(4096u13, 1u13); }",
        // i13 shift left overflow (-4096 << 1 = -8192)
        "machine f(a: i13, c: u13) -> i13 crashes Trap { ((a as +Trapping) << c) as -Trapping }
         machine main() crashes Trap { let _x: i13 = f(-4096i13, 1u13); }",
        // i1 add underflow (-1 + -1)
        "machine f(a: i1, b: i1) -> i1 crashes Trap { ((a as +Trapping) + b) as -Trapping }
         machine main() crashes Trap { let _x: i1 = f(-1i1, -1i1); }",
        // i1 MIN / -1 (-1 / -1)
        "machine f(a: i1, b: i1) -> i1 crashes Trap { ((a as +Trapping) / b) as -Trapping }
         machine main() crashes Trap { let _x: i1 = f(-1i1, -1i1); }",
        // u63 add overflow
        "machine f(a: u63, b: u63) -> u63 crashes Trap { ((a as +Trapping) + b) as -Trapping }
         machine main() crashes Trap { let _x: u63 = f(9223372036854775807u63, 1u63); }",
        // i63 sub underflow
        "machine f(a: i63, b: i63) -> i63 crashes Trap { ((a as +Trapping) - b) as -Trapping }
         machine main() crashes Trap { let _x: i63 = f(-4611686018427387904i63, 1i63); }",
    ];
    for case in cases {
        assert_trap_agreement(case);
    }
}

#[test]
fn partial_width_trapping_builds_natively_for_all_hosted_targets() {
    let source = r"
machine add_u13(a: u13, b: u13) -> u13 crashes Trap { ((a as +Trapping) + b) as -Trapping }
machine rem_i13(a: i13, b: i13) -> i13 crashes Trap { ((a as +Trapping) % b) as -Trapping }
machine shl_u13(a: u13, c: i13) -> u13 crashes Trap { ((a as +Trapping) << c) as -Trapping }
machine main() crashes Trap {
    match add_u13(4000u13, 100u13) == 4100u13
        && rem_i13(-4096i13, 3i13) == -1i13
        && shl_u13(1u13, 12i13) == 4096u13 {
        true -> {},
        false -> { crash Trap; },
    }
}
";
    for target in [
        "linux_x86_64",
        "linux_arm64",
        "macos_arm64",
        "windows_x86_64",
        "windows_arm64",
    ] {
        let (output, detail) = program::invoke(source, &["build", "--target", target]);
        assert!(
            output.status.success(),
            "native build failed for target `{target}`:\n{detail}"
        );
    }
}
