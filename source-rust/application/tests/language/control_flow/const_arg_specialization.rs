// We verify that interprocedural constant-argument specialization clones a
// private internal helper called with compile-time constant arguments,
// preserves exact Psi == Native behavior across constant and dynamic call
// sites, and passes `--every-validator`.

use super::program;
use std::process::{Command, Stdio};

const MAIN_SOURCE: &str = r#"
// A medium-sized private helper with a loop and constant-controlled mode/width
// branches so it is not trivially inlined into every call site, exercising
// interprocedural constant-argument specialization.
machine accumulate_block(base: u64, width: u64, mode: u64) -> u64 terminates? {
    transition width == 16u64 {
        true -> fast_16(base, mode),
        _ -> general_path(base, width, mode)
    }

    machine fast_16(base: u64, mode: u64) -> u64 terminates? {
        transition mode == 1u64 {
            true -> loop_fast(0u64, 16u64, base, 0u64),
            _ -> loop_alt(0u64, 16u64, base, 0u64)
        }
    }

    machine general_path(base: u64, width: u64, mode: u64) -> u64 terminates? {
        transition mode == 1u64 {
            true -> loop_fast(0u64, width, base, 100u64),
            _ -> loop_alt(0u64, width, base, 200u64)
        }
    }

    machine loop_fast(index: u64, limit: u64, base: u64, acc: u64) -> u64 terminates? {
        transition index < limit {
            true -> loop_fast(index +% 1u64, limit, base, acc +% ((base +% index) *% 3u64)),
            _ -> done(acc)
        }
    }

    machine loop_alt(index: u64, limit: u64, base: u64, acc: u64) -> u64 terminates? {
        transition index < limit {
            true -> loop_alt(index +% 1u64, limit, base, acc +% ((base +% index) *% 5u64)),
            _ -> done(acc)
        }
    }

    machine done(acc: u64) -> u64 { acc }
}

machine dynamic_width(step: u64) -> u64 {
    transition step == 0u64 {
        true -> w8(),
        _ -> w16()
    }
    machine w8() -> u64 { 8u64 }
    machine w16() -> u64 { 16u64 }
}

public machine start() terminates? crashes? Trap {
    // Two calls with identical constant tuple (16, 1) share one specialized clone.
    let first_16: u64 = accumulate_block(10u64, 16u64, 1u64);
    let second_16: u64 = accumulate_block(20u64, 16u64, 1u64);
    // Distinct constant tuple (16, 2) gets a second specialized clone.
    let alt_16: u64 = accumulate_block(10u64, 16u64, 2u64);
    // Dynamic call site stays on the unspecialized original body.
    let dyn_w: u64 = dynamic_width(0u64);
    let dynamic_8: u64 = accumulate_block(5u64, dyn_w, 1u64);

    // Expected values:
    // first_16  = sum_{i=0..15} (10 + i) * 3 = (16*10 + 120) * 3 = 840
    // second_16 = sum_{i=0..15} (20 + i) * 3 = (16*20 + 120) * 3 = 1320
    // alt_16    = sum_{i=0..15} (10 + i) * 5 = 280 * 5 = 1400
    // dynamic_8 = 100 + sum_{i=0..7} (5 + i) * 3 = 100 + (40 + 28) * 3 = 304
    // total     = 840 + 1320 + 1400 + 304 = 3864
    let total: u64 = first_16 +% second_16 +% alt_16 +% dynamic_8;
    transition total == 3864u64 {
        true -> ok(),
        _ -> fail()
    }
    machine ok() {}
    machine fail() crashes Trap { crash Trap; }
}
"#;

const DEFAULT_BUILD_SOURCE: &str = r#"
use main.omg as program;

machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "const_arg_specialization" };
    Build::bind(plan, linux_x86_64::ProgramEntry, |program|::start);
    Build::bind(plan, linux_arm64::ProgramEntry, |program|::start);
    Build::bind(plan, macos_arm64::ProgramEntry, |program|::start);
    Build::bind(plan, macos_x86_64::ProgramEntry, |program|::start);
    Build::bind(plan, windows_x86_64::ProgramEntry, |program|::start);
    Build::bind(plan, windows_arm64::ProgramEntry, |program|::start);
}
"#;

const OPT_BUILD_SOURCE: &str = r#"
use main.omg as program;

machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "const_arg_specialization" };
    Optimizations::enable(@mutable plan.optimizations, Optimization::SelectedAcyclicCallInlining);
    Build::bind(plan, linux_x86_64::ProgramEntry, |program|::start);
    Build::bind(plan, linux_arm64::ProgramEntry, |program|::start);
    Build::bind(plan, macos_arm64::ProgramEntry, |program|::start);
    Build::bind(plan, macos_x86_64::ProgramEntry, |program|::start);
    Build::bind(plan, windows_x86_64::ProgramEntry, |program|::start);
    Build::bind(plan, windows_arm64::ProgramEntry, |program|::start);
}
"#;

#[test]
fn constant_argument_specialization_preserves_psi_native_parity_and_passes_every_validator() {
    let directory = std::env::temp_dir().join(format!(
        "omega-const-arg-specialization-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&directory);
    std::fs::create_dir_all(&directory).unwrap();
    std::fs::write(directory.join("main.omg"), MAIN_SOURCE).unwrap();
    std::fs::write(directory.join("build.omg"), DEFAULT_BUILD_SOURCE).unwrap();

    // 1. Default Psi == Native equivalence check.
    program::assert_fixture_silent_return(&directory);

    // 2. SelectedAcyclicCallInlining Psi == Native equivalence check.
    program::assert_selected_fixture_silent_return(&directory, &["SelectedAcyclicCallInlining"]);

    // 3. Build with SelectedAcyclicCallInlining + --every-validator.
    std::fs::write(directory.join("build.omg"), OPT_BUILD_SOURCE).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_omega"))
        .args([
            "build",
            "--every-validator",
            "--build-input",
            "build.omg",
            "--build-input",
            "main.omg",
            "build.omg",
        ])
        .current_dir(&directory)
        .stdin(Stdio::null())
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "build with --every-validator failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );

    let _ = std::fs::remove_dir_all(&directory);
}
