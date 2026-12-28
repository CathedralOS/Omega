//! End-to-end ABI and calling-convention marshaling torture suite.
//!
//! Exercises:
//! 1. Structs of sizes 1, 2, 3, 4, 5, 7, 8, 9, 12, 15, 16, 17, 24, 32, 33, 64,
//!    and 128 bytes passed by value and returned by value across non-inlined
//!    machine calls and nested call chains.
//! 2. Mixed integer/float structs (`{ u8, f32, u16, f64 }`, `{ f32, f32, f32 }`,
//!    `{ f64, i32, u8 }`, `{ u8, [u8; 7] }`, `{ u64, u64, u8 }`, plus register-
//!    pair and HFA edge cases) hitting register-pair, hidden `sret`, and stack
//!    argument boundaries.
//! 3. High-arity calls with 7, 8, 9, 12, 16 integer arguments, 9, 10, 12 float
//!    arguments, and mixed 10 int + 10 float arguments (grouped, interleaved,
//!    and paired with hidden `sret`), verifying 16-byte stack alignment and
//!    exact argument ordering.
//!
//! Every program is verified under Psi (`omega run`), host native `disable_all`
//! with `--every-validator`, and host native full optimizations with
//! `--every-validator`, asserting bit-exact `Native == Psi` stdout and exit
//! status, plus cross-target `--every-validator` compilation across all six
//! hosted targets.

#[path = "../support/project.rs"]
mod project;

const HOSTED_TARGETS: &[&str] = &[
    "macos_x86_64",
    "linux_x86_64",
    "macos_arm64",
    "linux_arm64",
    "windows_x86_64",
    "windows_arm64",
];

fn host_target_name() -> &'static str {
    if cfg!(all(target_os = "macos", target_arch = "x86_64")) {
        "macos_x86_64"
    } else if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
        "macos_arm64"
    } else if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        "linux_x86_64"
    } else if cfg!(all(target_os = "linux", target_arch = "aarch64")) {
        "linux_arm64"
    } else if cfg!(all(target_os = "windows", target_arch = "x86_64")) {
        "windows_x86_64"
    } else if cfg!(all(target_os = "windows", target_arch = "aarch64")) {
        "windows_arm64"
    } else {
        panic!("unsupported host platform for native execution");
    }
}

fn build_plan_source(product_name: &str, disable_optimizations: bool) -> String {
    let optimization_lines = if disable_optimizations {
        "    Optimizations::disable_all(@mutable builder.optimizations);\n"
    } else {
        "    Optimizations::enable(@mutable builder.optimizations, Optimization::ControlFlowCleanup);\n\
         \x20   Optimizations::enable(@mutable builder.optimizations, Optimization::SparseConditionalConstantPropagation);\n\
         \x20   Optimizations::enable(@mutable builder.optimizations, Optimization::CopyPropagation);\n\
         \x20   Optimizations::enable(@mutable builder.optimizations, Optimization::GlobalValueNumbering);\n\
         \x20   Optimizations::enable(@mutable builder.optimizations, Optimization::DeadPureScalarElimination);\n\
         \x20   Optimizations::enable(@mutable builder.optimizations, Optimization::ProofCheckElision);\n\
         \x20   Optimizations::enable(@mutable builder.optimizations, Optimization::SelectedAcyclicCallInlining);\n\
         \x20   Optimizations::enable(@mutable builder.optimizations, Optimization::SelectedPackedVectorPromotion);\n"
    };
    format!(
        r#"use {{omega}}/build/dependency.omg;
use {{omega}}/language/core/process/process_exit.omg;
use {{omega}}/language/core/authority/process_authority.omg;
use main.omg as app;

machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "{product_name}" }};
    _ = |dependency|::add(builder, |dependency|::from_source(Source::Bundled {{ name: "hardware" }}));
    let sys: DependencyDescription = |dependency|::from_source(Source::Bundled {{ name: "system" }});
    let services: [BoundaryServiceReference; 3] = [
        Build::service::<|process_authority|::StandardInput>(builder),
        Build::service::<|process_authority|::StandardOutput>(builder),
        Build::service::<|process_exit|::ProcessExit>(builder)
    ];
    _ = |dependency|::add(builder, sys, @services[..]);
{optimization_lines}    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
}}
"#
    )
}

const HEX_PRINTER_OMEGA: &str = r#"
machine mix64(state: u64, value: u64) -> u64 {
    let combined: u64 = (state ^ value) *% 0x9E3779B97F4A7C15u64;
    (combined ^ (combined >> 30u64)) *% 0xBF58476D1CE4E5B9u64 +% 0x94D049BB133111EBu64
}

machine print_hex_line(value: u64)
terminates? reaches |process_authority|::StandardOutput {
    emit_nibble(value, 16u64)
    machine emit_nibble(value: u64, remaining: u64)
    requires remaining <= 16u64
    terminates? reaches |process_authority|::StandardOutput {
        transition remaining == 0u64 {
            true -> |console|::Console::write_byte(10),
            false -> step(value, remaining)
        }
    }
    machine step(value: u64, remaining: u64)
    requires remaining >= 1u64 && remaining <= 16u64
    terminates? reaches |process_authority|::StandardOutput {
        let shift: u64 = (remaining - 1u64) * 4u64;
        let nibble: u64 = (value >> shift) & 15u64;
        transition nibble < 10u64 {
            true -> write_and_continue(value, remaining, (nibble as i32) + 48),
            false -> write_and_continue(value, remaining, ((nibble - 10u64) as i32) + 97)
        }
    }
    machine write_and_continue(value: u64, remaining: u64, ch: i32)
    requires remaining >= 1u64 && remaining <= 16u64
    terminates? reaches |process_authority|::StandardOutput {
        |console|::Console::write_byte(ch);
        transition { _ -> emit_nibble(value, remaining - 1u64) }
    }
}
"#;

fn run_torture_program(name: &str, main_source: &str) {
    let build_source = build_plan_source(name, false);
    let build_disabled_source = build_plan_source(name, true);
    let scratch = project::stage(
        name,
        &[
            ("build.omg", &build_source),
            ("build_disabled.omg", &build_disabled_source),
            ("main.omg", main_source),
        ],
    );

    // 1. Psi reference execution.
    let psi = project::omega(scratch.path(), &["run", "build.omg"]);
    assert!(
        psi.status.success(),
        "{name}: Psi run failed (status {:?}):\nstderr:\n{}\nstdout:\n{}",
        psi.status.code(),
        String::from_utf8_lossy(&psi.stderr),
        String::from_utf8_lossy(&psi.stdout),
    );
    let psi_stdout = String::from_utf8(psi.stdout.clone()).expect("UTF-8 Psi stdout");
    assert!(
        !psi_stdout.trim().is_empty(),
        "{name}: Psi produced empty stdout"
    );

    // 2. Host native execution under BOTH `Optimizations::disable_all` and full
    //    optimizations with `--every-validator`, asserting bit-exact Native == Psi.
    let host = host_target_name();
    for (mode_label, manifest) in [
        ("disable-all", "build_disabled.omg"),
        ("full-opt", "build.omg"),
    ] {
        let arguments = ["--every-validator", "--target", host, manifest];
        let built = project::build_and_run_command(
            std::process::Command::new(env!("CARGO_BIN_EXE_omega"))
                .arg("build")
                .args(arguments)
                .current_dir(scratch.path())
                .stdin(std::process::Stdio::null()),
        );
        assert!(
            built.compiler.status.success(),
            "{name} ({host} {mode_label}): build failed:\n{}",
            String::from_utf8_lossy(&built.compiler.stderr),
        );
        let execution = built
            .execution
            .expect("built host executable must be executed");
        let native_stdout =
            String::from_utf8(execution.stdout.clone()).expect("UTF-8 native stdout");
        assert!(
            execution.status.success(),
            "{name} ({host} {mode_label}): native execution failed (status {:?}):\nstderr:\n{}\nnative stdout:\n{}\npsi stdout:\n{}",
            execution.status.code(),
            String::from_utf8_lossy(&execution.stderr),
            native_stdout,
            psi_stdout,
        );
        assert_eq!(
            native_stdout, psi_stdout,
            "{name} ({host} {mode_label}): Native != Psi bit-exact mismatch!"
        );
    }

    // 3. Cross-target compile verification with `--every-validator` under both
    //    `Optimizations::disable_all` and full optimizations across every other hosted target.
    for &target in HOSTED_TARGETS {
        if target == host {
            continue;
        }
        for (mode_label, manifest) in [
            ("disable-all", "build_disabled.omg"),
            ("full-opt", "build.omg"),
        ] {
            let output_directory = format!("out-{target}-{mode_label}");
            let arguments = [
                "build",
                "--every-validator",
                "--target",
                target,
                "--build-dir",
                &output_directory,
                manifest,
            ];
            let output = project::omega(scratch.path(), &arguments);
            let (command_succeeded, stderr) = project::status(&output);
            assert!(
                command_succeeded,
                "{name} ({target} {mode_label}): cross-target build failed:\n{stderr}"
            );
        }
    }
}

fn generate_boundary_sizes_source() -> String {
    let sizes: &[usize] = &[1, 2, 3, 4, 5, 7, 8, 9, 12, 15, 16, 17, 24, 32, 33, 64, 128];
    let mut source = String::from(
        r#"use {omega}/language/core/authority/process_authority.omg;
use {omega}/language/core/process/process_exit.omg;
use {system}/console/console.omg;
"#,
    );
    source.push_str(HEX_PRINTER_OMEGA);

    for &size in sizes {
        source.push_str(&format!(
            r#"
data Size{size} {{
    bytes: [u8; {size}];
}}

machine make_s{size}(seed: u64) -> Size{size} terminates? {{
    mutable out: Size{size};
    fill(@mutable out, 0u64, seed);
    out
    machine fill(target: @mutable Size{size}, index: u64, state: u64)
    requires index <= {size}u64
    terminates? {{
        transition index < {size}u64 {{
            true -> step(target, index, state),
            false -> {{}}
        }}
    }}
    machine step(target: @mutable Size{size}, index: u64, state: u64)
    requires index < {size}u64
    terminates? {{
        let next: u64 = state *% 6364136223846793005u64 +% 1442695040888963407u64;
        target.bytes[index] = (((next >> 24u64) & 255u64) as u8) ^ (((index & 255u64) as u8) *% 29u8 +% 7u8);
        transition {{ _ -> fill(target, index + 1u64, next) }}
    }}
}}

machine hash_s{size}(value: @Size{size}, initial: u64) -> u64 terminates? {{
    walk(value, 0u64, initial)
    machine walk(value: @Size{size}, index: u64, acc: u64) -> u64
    requires index <= {size}u64
    terminates? {{
        transition index < {size}u64 {{
            true -> step(value, index, acc),
            false -> acc
        }}
    }}
    machine step(value: @Size{size}, index: u64, acc: u64) -> u64
    requires index < {size}u64
    terminates? {{
        let byte_val: u64 = (value.bytes[index] as u64) +% (index *% 131u64);
        let next: u64 = mix64(acc, byte_val);
        transition {{ _ -> walk(value, index + 1u64, next) }}
    }}
}}

machine leaf_s{size}(depth: u64, tag: u8, input: Size{size}) -> Size{size} terminates? {{
    mutable work: Size{size} = input;
    mutate(@mutable work, 0u64, tag, ((depth & 255u64) as u8));
    transition depth == 0u64 {{
        true -> work,
        false -> leaf_s{size}(depth - 1u64, tag +% 19u8, work)
    }}
    machine mutate(target: @mutable Size{size}, index: u64, tag: u8, d: u8)
    requires index <= {size}u64
    terminates? {{
        transition index < {size}u64 {{
            true -> step(target, index, tag, d),
            false -> {{}}
        }}
    }}
    machine step(target: @mutable Size{size}, index: u64, tag: u8, d: u8)
    requires index < {size}u64
    terminates? {{
        let cur: u8 = target.bytes[index];
        target.bytes[index] = (cur +% tag) ^ (((index & 255u64) as u8) *% 13u8 +% d);
        transition {{ _ -> mutate(target, index + 1u64, tag, d) }}
    }}
}}

machine chain_s{size}(depth: u64, input: Size{size}, tag: u8) -> Size{size} terminates? {{
    let mid: Size{size} = leaf_s{size}(1u64, tag, input);
    let out: Size{size} = leaf_s{size}(0u64, tag +% 37u8, mid);
    transition depth == 0u64 {{
        true -> out,
        false -> chain_s{size}(depth - 1u64, out, tag +% 11u8)
    }}
}}

machine pair_s{size}(depth: u64, left: Size{size}, salt: u64, right: Size{size}) -> Size{size} terminates? {{
    mutable out: Size{size} = left;
    blend(@mutable out, @right, 0u64, salt);
    transition depth == 0u64 {{
        true -> out,
        false -> pair_s{size}(depth - 1u64, out, salt +% 0x10101u64, right)
    }}
    machine blend(target: @mutable Size{size}, other: @Size{size}, index: u64, salt: u64)
    requires index <= {size}u64
    terminates? {{
        transition index < {size}u64 {{
            true -> step(target, other, index, salt),
            false -> {{}}
        }}
    }}
    machine step(target: @mutable Size{size}, other: @Size{size}, index: u64, salt: u64)
    requires index < {size}u64
    terminates? {{
        let shift: u64 = (index & 7u64) * 8u64;
        let salt_byte: u8 = (((salt >> shift) & 255u64) as u8);
        target.bytes[index] = (target.bytes[index] ^ other.bytes[index]) +% salt_byte;
        transition {{ _ -> blend(target, other, index + 1u64, salt) }}
    }}
}}
"#
        ));
    }

    source.push_str(
        r#"
machine ping_s17(depth: u64, tag: u8, s: Size17) -> Size17 terminates? {
    let mid: Size17 = leaf_s17(0u64, tag, s);
    transition depth == 0u64 {
        true -> mid,
        false -> pong_s17(depth - 1u64, tag +% 7u8, mid)
    }
}

machine pong_s17(depth: u64, tag: u8, s: Size17) -> Size17 terminates? {
    let mid: Size17 = leaf_s17(0u64, tag +% 3u8, s);
    transition depth == 0u64 {
        true -> mid,
        false -> ping_s17(depth - 1u64, tag +% 11u8, mid)
    }
}

machine ping_s33(depth: u64, tag: u8, s: Size33) -> Size33 terminates? {
    let mid: Size33 = leaf_s33(0u64, tag, s);
    transition depth == 0u64 {
        true -> mid,
        false -> pong_s33(depth - 1u64, tag +% 5u8, mid)
    }
}

machine pong_s33(depth: u64, tag: u8, s: Size33) -> Size33 terminates? {
    let mid: Size33 = leaf_s33(0u64, tag +% 9u8, s);
    transition depth == 0u64 {
        true -> mid,
        false -> ping_s33(depth - 1u64, tag +% 13u8, mid)
    }
}

machine ping_s16(depth: u64, tag: u8, s: Size16) -> Size16 terminates? {
    let mid: Size16 = leaf_s16(0u64, tag, s);
    transition depth == 0u64 {
        true -> mid,
        false -> pong_s16(depth - 1u64, tag +% 5u8, mid)
    }
}

machine pong_s16(depth: u64, tag: u8, s: Size16) -> Size16 terminates? {
    let mid: Size16 = leaf_s16(0u64, tag +% 9u8, s);
    transition depth == 0u64 {
        true -> mid,
        false -> ping_s16(depth - 1u64, tag +% 13u8, mid)
    }
}

public machine main()
terminates? reaches |process_exit|::ProcessExit + |process_authority|::StandardOutput {
"#,
    );

    for (size_index, &size) in sizes.iter().enumerate() {
        let seed_a = 0x1234_5678_9ABC_DEF0u64.wrapping_add((size as u64) * 0x9E37_79B9);
        let seed_b = 0xFEDC_BA98_7654_3210u64.wrapping_add((size_index as u64) * 0xBF58_476D);
        let tag = ((size * 7 + 3) & 0xFF) as u8;
        source.push_str(&format!(
            r#"    let a_{size}: Size{size} = make_s{size}({seed_a}u64);
    let b_{size}: Size{size} = make_s{size}({seed_b}u64);
    let r1_{size}: Size{size} = chain_s{size}(2u64, a_{size}, {tag}u8);
    let r2_{size}: Size{size} = pair_s{size}(1u64, r1_{size}, {seed_a}u64, b_{size});
    let h_{size}: u64 = hash_s{size}(@r2_{size}, size_of::<Size{size}>());
    print_hex_line(h_{size});
"#
        ));
    }

    source.push_str(
        r#"    let mp16: Size16 = ping_s16(4u64, 0x16u8, make_s16(0xAAAA_BBBBu64));
    print_hex_line(hash_s16(@mp16, 160u64));
    let mp17: Size17 = ping_s17(4u64, 0x17u8, make_s17(0xCCCC_DDDDu64));
    print_hex_line(hash_s17(@mp17, 170u64));
    let mp33: Size33 = ping_s33(4u64, 0x33u8, make_s33(0xEEEE_FFFFu64));
    print_hex_line(hash_s33(@mp33, 330u64));
    |process_exit|::ProcessExit::exit_process(0)
}
"#,
    );
    source
}

fn mixed_integer_float_structs_source() -> String {
    let mut source = String::from(
        r#"use {omega}/language/core/authority/process_authority.omg;
use {omega}/language/core/float/float.omg as flt;
use {omega}/language/core/float/float_operations.omg;
use {omega}/language/core/process/process_exit.omg;
use {system}/console/console.omg;
"#,
    );
    source.push_str(HEX_PRINTER_OMEGA);
    source.push_str(
        r#"
data MixU8F32U16F64 {
    a: u8;
    b: f32;
    c: u16;
    d: f64;
}

data MixF32x3 {
    a: f32;
    b: f32;
    c: f32;
}

data MixF64I32U8 {
    a: f64;
    b: i32;
    c: u8;
}

data MixU8Arr7 {
    tag: u8;
    payload: [u8; 7];
}

data MixU64U64U8 {
    lo: u64;
    hi: u64;
    tail: u8;
}

data MixI32F32 {
    a: i32;
    b: f32;
}

data MixU64F64 {
    a: u64;
    b: f64;
}

data MixF64U64 {
    a: f64;
    b: u64;
}

data MixF64F64 {
    a: f64;
    b: f64;
}

data MixF32x4 {
    a: f32;
    b: f32;
    c: f32;
    d: f32;
}

machine hash_u8_f32_u16_f64(v: @MixU8F32U16F64) -> u64 {
    let h0: u64 = mix64(0x1111u64, v.a as u64);
    let h1: u64 = mix64(h0, |flt|::to_bits(v.b) as u64);
    let h2: u64 = mix64(h1, v.c as u64);
    mix64(h2, |flt|::to_bits(v.d))
}

machine step_u8_f32_u16_f64(depth: u64, x: MixU8F32U16F64, delta: f32) -> MixU8F32U16F64 terminates? {
    let next: MixU8F32U16F64 = MixU8F32U16F64 {
        a: x.a +% 5u8,
        b: x.b + delta,
        c: x.c +% 259u16,
        d: x.d * 1.25 + 0.5
    };
    transition depth == 0u64 {
        true -> next,
        false -> step_u8_f32_u16_f64(depth - 1u64, next, delta + 0.25f32)
    }
}

machine multi_u8_f32_u16_f64(
    depth: u64,
    s0: MixU8F32U16F64,
    k0: u64,
    s1: MixU8F32U16F64,
    f0: f64,
    s2: MixU8F32U16F64,
    s3: MixU8F32U16F64
) -> MixU8F32U16F64 terminates? {
    let combined: MixU8F32U16F64 = MixU8F32U16F64 {
        a: s0.a +% s1.a +% s2.a +% s3.a +% ((k0 & 255u64) as u8),
        b: (s0.b - s1.b) + (s2.b * 0.5f32) + s3.b,
        c: s0.c ^ s1.c +% s2.c ^ s3.c,
        d: s0.d + s1.d * 0.5 - s2.d * 0.25 + s3.d + f0
    };
    transition depth == 0u64 {
        true -> combined,
        false -> multi_u8_f32_u16_f64(depth - 1u64, combined, k0 +% 3u64, s2, f0 + 0.125, s3, s1)
    }
}

machine hash_f32x3(v: @MixF32x3) -> u64 {
    let h0: u64 = mix64(0x2222u64, |flt|::to_bits(v.a) as u64);
    let h1: u64 = mix64(h0, |flt|::to_bits(v.b) as u64);
    mix64(h1, |flt|::to_bits(v.c) as u64)
}

machine step_f32x3(
    depth: u64,
    v0: MixF32x3,
    v1: MixF32x3,
    v2: MixF32x3,
    v3: MixF32x3,
    v4: MixF32x3
) -> MixF32x3 terminates? {
    let out: MixF32x3 = MixF32x3 {
        a: v0.a + v1.b * 0.5f32 - v2.c * 0.25f32 + v3.a + v4.b,
        b: v0.b - v1.c + v2.a * 0.5f32 + v3.b - v4.c * 0.25f32,
        c: v0.c + v1.a + v2.b - v3.c * 0.5f32 + v4.a
    };
    transition depth == 0u64 {
        true -> out,
        false -> step_f32x3(depth - 1u64, out, v2, v3, v4, v1)
    }
}

machine hash_f64_i32_u8(v: @MixF64I32U8) -> u64 {
    let h0: u64 = mix64(0x3333u64, |flt|::to_bits(v.a));
    let b_bits: u32 = $(@v.b as @u32);
    let h1: u64 = mix64(h0, b_bits as u64);
    mix64(h1, v.c as u64)
}

machine step_f64_i32_u8(
    depth: u64,
    x0: MixF64I32U8,
    x1: MixF64I32U8,
    x2: MixF64I32U8,
    x3: MixF64I32U8,
    x4: MixF64I32U8,
    x5: MixF64I32U8
) -> MixF64I32U8 terminates? {
    let out: MixF64I32U8 = MixF64I32U8 {
        a: x0.a + x1.a * 0.5 - x2.a * 0.25 + x3.a + x4.a * 0.125 - x5.a,
        b: x0.b +% x1.b -% x2.b +% x3.b +% x4.b -% x5.b,
        c: (x0.c +% x1.c) ^ (x2.c +% x3.c) ^ (x4.c +% x5.c)
    };
    transition depth == 0u64 {
        true -> out,
        false -> step_f64_i32_u8(depth - 1u64, out, x2, x3, x4, x5, x1)
    }
}

machine hash_u8_arr7(v: @MixU8Arr7) -> u64 {
    let h0: u64 = mix64(0x4444u64, v.tag as u64);
    let h1: u64 = mix64(h0, v.payload[0] as u64);
    let h2: u64 = mix64(h1, v.payload[1] as u64);
    let h3: u64 = mix64(h2, v.payload[2] as u64);
    let h4: u64 = mix64(h3, v.payload[3] as u64);
    let h5: u64 = mix64(h4, v.payload[4] as u64);
    let h6: u64 = mix64(h5, v.payload[5] as u64);
    mix64(h6, v.payload[6] as u64)
}

machine step_u8_arr7(
    depth: u64,
    p0: MixU8Arr7,
    p1: MixU8Arr7,
    p2: MixU8Arr7,
    p3: MixU8Arr7,
    p4: MixU8Arr7,
    p5: MixU8Arr7,
    p6: MixU8Arr7,
    p7: MixU8Arr7
) -> MixU8Arr7 terminates? {
    let out: MixU8Arr7 = MixU8Arr7 {
        tag: p0.tag +% p1.tag ^ p2.tag +% p3.tag ^ p4.tag +% p5.tag ^ p6.tag +% p7.tag,
        payload: [
            p0.payload[0] +% p7.payload[6],
            p1.payload[1] ^ p6.payload[5],
            p2.payload[2] +% p5.payload[4],
            p3.payload[3] ^ p4.payload[3],
            p4.payload[4] +% p3.payload[2],
            p5.payload[5] ^ p2.payload[1],
            p6.payload[6] +% p1.payload[0] ^ p0.tag
        ]
    };
    transition depth == 0u64 {
        true -> out,
        false -> step_u8_arr7(depth - 1u64, out, p2, p3, p4, p5, p6, p7, p1)
    }
}

machine hash_u64_u64_u8(v: @MixU64U64U8) -> u64 {
    let h0: u64 = mix64(0x5555u64, v.lo);
    let h1: u64 = mix64(h0, v.hi);
    mix64(h1, v.tail as u64)
}

machine step_u64_u64_u8(
    depth: u64,
    a: MixU64U64U8,
    b: MixU64U64U8,
    c: MixU64U64U8
) -> MixU64U64U8 terminates? {
    let out: MixU64U64U8 = MixU64U64U8 {
        lo: (a.lo ^ b.hi) +% c.lo +% (depth *% 17u64),
        hi: (a.hi +% b.lo) ^ c.hi,
        tail: a.tail +% b.tail ^ c.tail +% 13u8
    };
    transition depth == 0u64 {
        true -> out,
        false -> step_u64_u64_u8(depth - 1u64, out, c, b)
    }
}

machine step_reg_pairs(
    depth: u64,
    a: MixI32F32,
    b: MixU64F64,
    c: MixF64U64,
    d: MixF64F64,
    e: MixF32x4
) -> MixU64F64 terminates? {
    let r_i: MixI32F32 = MixI32F32 { a: a.a +% 7i32, b: a.b + e.a };
    let r_fu: MixF64U64 = MixF64U64 { a: c.a + d.b, b: c.b +% b.a };
    let r_i_bits: u32 = $(@r_i.a as @u32);
    let out: MixU64F64 = MixU64F64 {
        a: (r_i_bits as u64) +% r_fu.b ^ (|flt|::to_bits(e.d) as u64),
        b: b.b + r_fu.a + d.a + |float_operations|::F64::from_f32(r_i.b) + |float_operations|::F64::from_f32(e.b) - |float_operations|::F64::from_f32(e.c)
    };
    transition depth == 0u64 {
        true -> out,
        false -> step_reg_pairs(depth - 1u64, r_i, out, r_fu, d, e)
    }
}

machine ret_f64_u64(depth: u64, x: MixF64U64, y: MixF64F64) -> MixF64U64 terminates? {
    let out: MixF64U64 = MixF64U64 {
        a: x.a + y.a * 0.5 - y.b * 0.25,
        b: x.b *% 3u64 +% 0x55AAu64
    };
    transition depth == 0u64 {
        true -> out,
        false -> ret_f64_u64(depth - 1u64, out, y)
    }
}

machine ret_f64_f64(depth: u64, x: MixF64F64, y: MixF64F64) -> MixF64F64 terminates? {
    let out: MixF64F64 = MixF64F64 {
        a: x.a + y.b * 0.5,
        b: x.b - y.a * 0.25 + 1.0
    };
    transition depth == 0u64 {
        true -> out,
        false -> ret_f64_f64(depth - 1u64, out, y)
    }
}

machine ret_f32x4(depth: u64, x: MixF32x4, y: MixF32x4) -> MixF32x4 terminates? {
    let out: MixF32x4 = MixF32x4 {
        a: x.a + y.d * 0.5f32,
        b: x.b - y.c * 0.25f32,
        c: x.c + y.b * 0.5f32,
        d: x.d - y.a * 0.25f32 + 1.0f32
    };
    transition depth == 0u64 {
        true -> out,
        false -> ret_f32x4(depth - 1u64, out, y)
    }
}

public machine main()
terminates? reaches |process_exit|::ProcessExit + |process_authority|::StandardOutput {
    let m0: MixU8F32U16F64 = MixU8F32U16F64 { a: 11u8, b: 1.5f32, c: 1001u16, d: 2.25 };
    let m1: MixU8F32U16F64 = MixU8F32U16F64 { a: 22u8, b: -3.25f32, c: 2002u16, d: 4.5 };
    let m2: MixU8F32U16F64 = MixU8F32U16F64 { a: 33u8, b: 7.75f32, c: 3003u16, d: -1.125 };
    let m3: MixU8F32U16F64 = MixU8F32U16F64 { a: 44u8, b: 0.125f32, c: 4004u16, d: 8.75 };
    let r_m_single: MixU8F32U16F64 = step_u8_f32_u16_f64(2u64, m0, 0.5f32);
    let r_m_multi: MixU8F32U16F64 = multi_u8_f32_u16_f64(2u64, r_m_single, 0xCAFEu64, m1, 3.5, m2, m3);
    print_hex_line(hash_u8_f32_u16_f64(@r_m_multi));

    let f3_0: MixF32x3 = MixF32x3 { a: 1.25f32, b: 2.5f32, c: -3.75f32 };
    let f3_1: MixF32x3 = MixF32x3 { a: 4.125f32, b: -5.25f32, c: 6.5f32 };
    let f3_2: MixF32x3 = MixF32x3 { a: -7.5f32, b: 8.25f32, c: 9.125f32 };
    let f3_3: MixF32x3 = MixF32x3 { a: 10.5f32, b: 11.25f32, c: -12.5f32 };
    let f3_4: MixF32x3 = MixF32x3 { a: 13.75f32, b: -14.5f32, c: 15.25f32 };
    let r_f3: MixF32x3 = step_f32x3(2u64, f3_0, f3_1, f3_2, f3_3, f3_4);
    print_hex_line(hash_f32x3(@r_f3));

    let fi0: MixF64I32U8 = MixF64I32U8 { a: 1.5, b: 101i32, c: 1u8 };
    let fi1: MixF64I32U8 = MixF64I32U8 { a: -2.25, b: -202i32, c: 2u8 };
    let fi2: MixF64I32U8 = MixF64I32U8 { a: 3.75, b: 303i32, c: 4u8 };
    let fi3: MixF64I32U8 = MixF64I32U8 { a: -4.125, b: -404i32, c: 8u8 };
    let fi4: MixF64I32U8 = MixF64I32U8 { a: 5.5, b: 505i32, c: 16u8 };
    let fi5: MixF64I32U8 = MixF64I32U8 { a: -6.25, b: -606i32, c: 32u8 };
    let r_fi: MixF64I32U8 = step_f64_i32_u8(2u64, fi0, fi1, fi2, fi3, fi4, fi5);
    print_hex_line(hash_f64_i32_u8(@r_fi));

    let p0: MixU8Arr7 = MixU8Arr7 { tag: 1u8, payload: [10u8, 11u8, 12u8, 13u8, 14u8, 15u8, 16u8] };
    let p1: MixU8Arr7 = MixU8Arr7 { tag: 2u8, payload: [20u8, 21u8, 22u8, 23u8, 24u8, 25u8, 26u8] };
    let p2: MixU8Arr7 = MixU8Arr7 { tag: 3u8, payload: [30u8, 31u8, 32u8, 33u8, 34u8, 35u8, 36u8] };
    let p3: MixU8Arr7 = MixU8Arr7 { tag: 4u8, payload: [40u8, 41u8, 42u8, 43u8, 44u8, 45u8, 46u8] };
    let p4: MixU8Arr7 = MixU8Arr7 { tag: 5u8, payload: [50u8, 51u8, 52u8, 53u8, 54u8, 55u8, 56u8] };
    let p5: MixU8Arr7 = MixU8Arr7 { tag: 6u8, payload: [60u8, 61u8, 62u8, 63u8, 64u8, 65u8, 66u8] };
    let p6: MixU8Arr7 = MixU8Arr7 { tag: 7u8, payload: [70u8, 71u8, 72u8, 73u8, 74u8, 75u8, 76u8] };
    let p7: MixU8Arr7 = MixU8Arr7 { tag: 8u8, payload: [80u8, 81u8, 82u8, 83u8, 84u8, 85u8, 86u8] };
    let r_p: MixU8Arr7 = step_u8_arr7(2u64, p0, p1, p2, p3, p4, p5, p6, p7);
    print_hex_line(hash_u8_arr7(@r_p));

    let u0: MixU64U64U8 = MixU64U64U8 { lo: 0x0123456789ABCDEFu64, hi: 0xFEDCBA9876543210u64, tail: 0x5Au8 };
    let u1: MixU64U64U8 = MixU64U64U8 { lo: 0x1122334455667788u64, hi: 0x8877665544332211u64, tail: 0xA5u8 };
    let u2: MixU64U64U8 = MixU64U64U8 { lo: 0xCAFEBABEDEADBEEFu64, hi: 0x0F1E2D3C4B5A6978u64, tail: 0x3Cu8 };
    let r_u: MixU64U64U8 = step_u64_u64_u8(2u64, u0, u1, u2);
    print_hex_line(hash_u64_u64_u8(@r_u));

    let rp_a: MixI32F32 = MixI32F32 { a: -42i32, b: 1.5f32 };
    let rp_b: MixU64F64 = MixU64F64 { a: 0x1020304050607080u64, b: 3.25 };
    let rp_c: MixF64U64 = MixF64U64 { a: -7.5, b: 0x0807060504030201u64 };
    let rp_d: MixF64F64 = MixF64F64 { a: 12.125, b: -4.75 };
    let rp_e: MixF32x4 = MixF32x4 { a: 1.0f32, b: 2.0f32, c: 3.0f32, d: 4.0f32 };
    let r_uf: MixU64F64 = step_reg_pairs(2u64, rp_a, rp_b, rp_c, rp_d, rp_e);
    print_hex_line(mix64(r_uf.a, |flt|::to_bits(r_uf.b)));

    let r_fu: MixF64U64 = ret_f64_u64(2u64, MixF64U64 { a: 2.5, b: 0x99u64 }, MixF64F64 { a: 6.0, b: 8.0 });
    print_hex_line(mix64(|flt|::to_bits(r_fu.a), r_fu.b));

    let r_ff: MixF64F64 = ret_f64_f64(2u64, MixF64F64 { a: 1.25, b: 2.75 }, MixF64F64 { a: 4.5, b: -3.25 });
    print_hex_line(mix64(|flt|::to_bits(r_ff.a), |flt|::to_bits(r_ff.b)));

    let r_f4: MixF32x4 = ret_f32x4(
        2u64,
        MixF32x4 { a: 1.5f32, b: 2.5f32, c: 3.5f32, d: 4.5f32 },
        MixF32x4 { a: -0.5f32, b: 1.25f32, c: -2.75f32, d: 3.125f32 }
    );
    let hf4_0: u64 = mix64(|flt|::to_bits(r_f4.a) as u64, |flt|::to_bits(r_f4.b) as u64);
    let hf4_1: u64 = mix64(hf4_0, |flt|::to_bits(r_f4.c) as u64);
    print_hex_line(mix64(hf4_1, |flt|::to_bits(r_f4.d) as u64));

    |process_exit|::ProcessExit::exit_process(0)
}
"#,
    );
    source
}

fn high_arity_and_alignment_source() -> String {
    let mut source = String::from(
        r#"use {omega}/language/core/authority/process_authority.omg;
use {omega}/language/core/float/float.omg as flt;
use {omega}/language/core/float/float_operations.omg;
use {omega}/language/core/process/process_exit.omg;
use {system}/console/console.omg;
use {hardware}/simd/simd.omg;
use {hardware}/simd/f32x4.omg;
"#,
    );
    source.push_str(HEX_PRINTER_OMEGA);
    source.push_str(
        r#"
data Sret33 {
    bytes: [u8; 33];
}

// Exercise 128-bit SIMD ops inside high-arity callees so any 16-byte stack
// misalignment immediately faults on x86-64 / Darwin.
machine simd_align_probe(x: f32, y: f32) -> u32 {
    let va: |simd|::Lanes<f32, 4> = |f32x4|::splat(x);
    let vb: |simd|::Lanes<f32, 4> = |f32x4|::splat(y);
    let vc: |simd|::Lanes<f32, 4> = |f32x4|::add(@va, @vb);
    let vd: |simd|::Lanes<f32, 4> = |f32x4|::mul(@vc, @va);
    |flt|::to_bits(vd.values[0])
}

// 7 integer args (SysV x86-64: 6 regs + 1 stack)
machine int7(
    a0: u64, a1: u64, a2: u64, a3: u64, a4: u64, a5: u64, a6: u64
) -> u64 terminates? {
    let acc: u64 = a0 *% 3u64 +% a1 *% 5u64 +% a2 *% 7u64 +% a3 *% 11u64
        +% a4 *% 13u64 +% a5 *% 17u64 +% a6 *% 19u64;
    let probe: u64 = simd_align_probe(1.5f32, 2.25f32) as u64;
    transition a0 == 0u64 {
        true -> mix64(acc, probe),
        false -> int7_advance(a0, a1, a2, a3, a4, a5, a6, acc)
    }

    machine int7_advance(a0: u64, a1: u64, a2: u64, a3: u64, a4: u64, a5: u64, a6: u64, acc: u64) -> u64 terminates?
        requires a0 > 0u64 { int7(a0 - 1u64, a2, a3, a4, a5, a6, mix64(acc, a1)) }
}

// 8 integer args (SysV x86-64: 6 regs + 2 stack; AAPCS64: 8 regs)
machine int8(
    a0: u64, a1: u64, a2: u64, a3: u64, a4: u64, a5: u64, a6: u64, a7: u64
) -> u64 terminates? {
    let acc: u64 = a0 *% 3u64 +% a1 *% 5u64 +% a2 *% 7u64 +% a3 *% 11u64
        +% a4 *% 13u64 +% a5 *% 17u64 +% a6 *% 19u64 +% a7 *% 23u64;
    let probe: u64 = simd_align_probe(2.5f32, 3.25f32) as u64;
    transition a0 == 0u64 {
        true -> mix64(acc, probe),
        false -> int8_advance(a0, a1, a2, a3, a4, a5, a6, a7, acc)
    }

    machine int8_advance(a0: u64, a1: u64, a2: u64, a3: u64, a4: u64, a5: u64, a6: u64, a7: u64, acc: u64) -> u64 terminates?
        requires a0 > 0u64 { int8(a0 - 1u64, a2, a3, a4, a5, a6, a7, mix64(acc, a1)) }
}

// 9 integer args (spills on every architecture)
machine int9(
    a0: u64, a1: u64, a2: u64, a3: u64, a4: u64, a5: u64, a6: u64, a7: u64, a8: u64
) -> u64 terminates? {
    let acc: u64 = a0 *% 3u64 +% a1 *% 5u64 +% a2 *% 7u64 +% a3 *% 11u64
        +% a4 *% 13u64 +% a5 *% 17u64 +% a6 *% 19u64 +% a7 *% 23u64 +% a8 *% 29u64;
    let probe: u64 = simd_align_probe(3.5f32, 4.25f32) as u64;
    transition a0 == 0u64 {
        true -> mix64(acc, probe),
        false -> int9_advance(a0, a1, a2, a3, a4, a5, a6, a7, a8, acc)
    }

    machine int9_advance(a0: u64, a1: u64, a2: u64, a3: u64, a4: u64, a5: u64, a6: u64, a7: u64, a8: u64, acc: u64) -> u64 terminates?
        requires a0 > 0u64 { int9(a0 - 1u64, a2, a3, a4, a5, a6, a7, a8, mix64(acc, a1)) }
}

// 12 integer args
machine int12(
    a0: u64, a1: u64, a2: u64, a3: u64, a4: u64, a5: u64,
    a6: u64, a7: u64, a8: u64, a9: u64, a10: u64, a11: u64
) -> u64 terminates? {
    let s0: u64 = a0 *% 3u64 +% a1 *% 5u64 +% a2 *% 7u64 +% a3 *% 11u64 +% a4 *% 13u64 +% a5 *% 17u64;
    let s1: u64 = a6 *% 19u64 +% a7 *% 23u64 +% a8 *% 29u64 +% a9 *% 31u64 +% a10 *% 37u64 +% a11 *% 41u64;
    let acc: u64 = mix64(s0, s1);
    let probe: u64 = simd_align_probe(4.5f32, 5.25f32) as u64;
    transition a0 == 0u64 {
        true -> mix64(acc, probe),
        false -> int12_advance(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, acc)
    }

    machine int12_advance(a0: u64, a1: u64, a2: u64, a3: u64, a4: u64, a5: u64, a6: u64, a7: u64, a8: u64, a9: u64, a10: u64, a11: u64, acc: u64) -> u64 terminates?
        requires a0 > 0u64 { int12(a0 - 1u64, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, mix64(acc, a1)) }
}

// 16 integer args with mixed widths (u64, u8, i16, u32, i64)
machine int16_mixed(
    a0: u64, a1: u8, a2: i16, a3: u32, a4: i64, a5: u64, a6: u8, a7: u16,
    a8: u32, a9: u64, a10: i8, a11: u16, a12: i32, a13: u64, a14: u8, a15: u64
) -> u64 terminates? {
    let h0: u64 = mix64(a0, a1 as u64);
    let h1: u64 = mix64(h0, $(@a2 as @u16) as u64);
    let h2: u64 = mix64(h1, a3 as u64);
    let h3: u64 = mix64(h2, $(@a4 as @u64));
    let h4: u64 = mix64(h3, a5);
    let h5: u64 = mix64(h4, a6 as u64);
    let h6: u64 = mix64(h5, a7 as u64);
    let h7: u64 = mix64(h6, a8 as u64);
    let h8: u64 = mix64(h7, a9);
    let h9: u64 = mix64(h8, $(@a10 as @u8) as u64);
    let h10: u64 = mix64(h9, a11 as u64);
    let h11: u64 = mix64(h10, $(@a12 as @u32) as u64);
    let h12: u64 = mix64(h11, a13);
    let h13: u64 = mix64(h12, a14 as u64);
    let acc: u64 = mix64(h13, a15);
    let probe: u64 = simd_align_probe(5.5f32, 6.25f32) as u64;
    transition a0 == 0u64 {
        true -> mix64(acc, probe),
        false -> int16_mixed(
            a0 - 1u64, a1 +% 1u8, a2 +% 3i16, a3 +% 5u32, a4 +% 7i64, a5 +% 11u64,
            a6 +% 13u8, a7 +% 17u16, a8 +% 19u32, a9 +% 23u64, a10 +% 1i8,
            a11 +% 29u16, a12 +% 31i32, a13 +% 37u64, a14 +% 41u8, acc
        )
    }
}

// 9 float args (spills past 8 XMM/V registers)
machine flt9_f64(
    f0: f64, f1: f64, f2: f64, f3: f64, f4: f64, f5: f64, f64_6: f64, f7: f64, f8: f64
) -> f64 terminates? {
    let sum: f64 = f0 * 0.5 + f1 * 1.25 - f2 * 0.75 + f3 * 1.5 - f4 * 0.25
        + f5 * 2.0 - f64_6 * 0.125 + f7 * 3.0 + f8 * 4.0;
    transition f0 <= 1.0 {
        true -> sum,
        false -> flt9_f64(f0 - 1.0, f2, f3, f4, f5, f64_6, f7, f8, sum * 0.125)
    }
}

// 10 float args (f32)
machine flt10_f32(
    f0: f32, f1: f32, f2: f32, f3: f32, f4: f32,
    f5: f32, f6: f32, f7: f32, f8: f32, f9: f32
) -> f32 terminates? {
    let sum: f32 = f0 * 0.5f32 + f1 * 1.25f32 - f2 * 0.75f32 + f3 * 1.5f32 - f4 * 0.25f32
        + f5 * 2.0f32 - f6 * 0.125f32 + f7 * 3.0f32 - f8 * 1.75f32 + f9 * 4.0f32;
    transition f0 <= 1.0f32 {
        true -> sum,
        false -> flt10_f32(f0 - 1.0f32, f2, f3, f4, f5, f6, f7, f8, f9, sum * 0.125f32)
    }
}

// 12 float args (f64)
machine flt12_f64(
    f0: f64, f1: f64, f2: f64, f3: f64, f4: f64, f5: f64,
    f6: f64, f7: f64, f8: f64, f9: f64, f10: f64, f11: f64
) -> f64 terminates? {
    let a: f64 = f0 * 0.5 + f1 * 1.25 - f2 * 0.75 + f3 * 1.5 - f4 * 0.25 + f5 * 2.0;
    let b: f64 = f6 * 0.125 - f7 * 3.0 + f8 * 1.75 - f9 * 0.5 + f10 * 2.5 + f11 * 4.0;
    let sum: f64 = a + b;
    transition f0 <= 1.0 {
        true -> sum,
        false -> flt12_f64(f0 - 1.0, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, sum * 0.125)
    }
}

// Mixed 10 int + 10 float args (grouped)
machine mix10_grouped(
    i0: u64, i1: u64, i2: u64, i3: u64, i4: u64,
    i5: u64, i6: u64, i7: u64, i8: u64, i9: u64,
    f0: f64, f1: f64, f2: f64, f3: f64, f4: f64,
    f5: f64, f6: f64, f7: f64, f8: f64, f9: f64
) -> u64 terminates? {
    let isum: u64 = i0 *% 3u64 +% i1 *% 5u64 +% i2 *% 7u64 +% i3 *% 11u64 +% i4 *% 13u64
        +% i5 *% 17u64 +% i6 *% 19u64 +% i7 *% 23u64 +% i8 *% 29u64 +% i9 *% 31u64;
    let fsum: f64 = f0 * 0.5 + f1 * 1.25 - f2 * 0.75 + f3 * 1.5 - f4 * 0.25
        + f5 * 2.0 - f6 * 0.125 + f7 * 3.0 - f8 * 1.75 + f9 * 4.0;
    let acc: u64 = mix64(isum, |flt|::to_bits(fsum));
    let probe: u64 = simd_align_probe(|float_operations|::F32::from_f64(f0), |float_operations|::F32::from_f64(f9)) as u64;
    transition i0 == 0u64 {
        true -> mix64(acc, probe),
        false -> mix10_grouped(
            i0 - 1u64, i2, i3, i4, i5, i6, i7, i8, i9, acc,
            f1, f2, f3, f4, f5, f6, f7, f8, f9, fsum * 0.125
        )
    }
}

// Mixed 10 int + 10 float args (interleaved)
machine mix10_interleaved(
    i0: u64, f0: f64, i1: u64, f1: f64, i2: u64, f2: f64, i3: u64, f3: f64, i4: u64, f4: f64,
    i5: u64, f5: f64, i6: u64, f6: f64, i7: u64, f7: f64, i8: u64, f8: f64, i9: u64, f9: f64
) -> u64 terminates? {
    let isum: u64 = i0 *% 41u64 +% i1 *% 37u64 +% i2 *% 31u64 +% i3 *% 29u64 +% i4 *% 23u64
        +% i5 *% 19u64 +% i6 *% 17u64 +% i7 *% 13u64 +% i8 *% 11u64 +% i9 *% 7u64;
    let fsum: f64 = f0 * 4.0 - f1 * 1.75 + f2 * 3.0 - f3 * 0.125 + f4 * 2.0
        - f5 * 0.25 + f6 * 1.5 - f7 * 0.75 + f8 * 1.25 + f9 * 0.5;
    let acc: u64 = mix64(isum, |flt|::to_bits(fsum));
    let probe: u64 = simd_align_probe(|float_operations|::F32::from_f64(f1), |float_operations|::F32::from_f64(f8)) as u64;
    transition i0 == 0u64 {
        true -> mix64(acc, probe),
        false -> mix10_interleaved(
            i0 - 1u64, f1, i2, f2, i3, f3, i4, f4, i5, f5,
            i6, f6, i7, f7, i8, f8, i9, f9, acc, fsum * 0.125
        )
    }
}

// Mixed 10 int + 10 float args returning a 33-byte struct via hidden `sret`
machine mix10_sret33(
    i0: u64, i1: u64, i2: u64, i3: u64, i4: u64,
    i5: u64, i6: u64, i7: u64, i8: u64, i9: u64,
    f0: f64, f1: f64, f2: f64, f3: f64, f4: f64,
    f5: f64, f6: f64, f7: f64, f8: f64, f9: f64
) -> Sret33 terminates? {
    let h: u64 = mix10_grouped(
        0u64, i1, i2, i3, i4, i5, i6, i7, i8, i9,
        f0, f1, f2, f3, f4, f5, f6, f7, f8, f9
    );
    mutable out: Sret33;
    fill(@mutable out, 0u64, mix64(h, i0));
    transition i0 == 0u64 {
        true -> out,
        false -> mix10_sret33(
            i0 - 1u64, i2, i3, i4, i5, i6, i7, i8, i9, h,
            f1, f2, f3, f4, f5, f6, f7, f8, f9, f0 * 0.5
        )
    }
    machine fill(target: @mutable Sret33, index: u64, state: u64)
    requires index <= 33u64
    terminates? {
        transition index < 33u64 {
            true -> step(target, index, state),
            false -> {}
        }
    }
    machine step(target: @mutable Sret33, index: u64, state: u64)
    requires index < 33u64
    terminates? {
        let next: u64 = mix64(state, index);
        target.bytes[index] = ((next & 255u64) as u8);
        transition { _ -> fill(target, index + 1u64, next) }
    }
}

machine hash_sret33(v: @Sret33) -> u64 terminates? {
    walk(v, 0u64, 0x3333u64)
    machine walk(v: @Sret33, index: u64, acc: u64) -> u64
    requires index <= 33u64
    terminates? {
        transition index < 33u64 {
            true -> step(v, index, acc),
            false -> acc
        }
    }
    machine step(v: @Sret33, index: u64, acc: u64) -> u64
    requires index < 33u64
    terminates? {
        walk(v, index + 1u64, mix64(acc, v.bytes[index] as u64))
    }
}

public machine main()
terminates? reaches |process_exit|::ProcessExit + |process_authority|::StandardOutput {
    print_hex_line(int7(2u64, 11u64, 22u64, 33u64, 44u64, 55u64, 66u64));
    print_hex_line(int8(2u64, 11u64, 22u64, 33u64, 44u64, 55u64, 66u64, 77u64));
    print_hex_line(int9(2u64, 11u64, 22u64, 33u64, 44u64, 55u64, 66u64, 77u64, 88u64));
    print_hex_line(int12(2u64, 11u64, 22u64, 33u64, 44u64, 55u64, 66u64, 77u64, 88u64, 99u64, 110u64, 121u64));
    print_hex_line(int16_mixed(
        2u64, 1u8, -2i16, 3u32, -4i64, 5u64, 6u8, 7u16,
        8u32, 9u64, -10i8, 11u16, -12i32, 13u64, 14u8, 15u64
    ));

    print_hex_line(|flt|::to_bits(flt9_f64(3.0, 1.5, -2.25, 3.75, -4.5, 5.125, -6.25, 7.5, -8.75)));
    print_hex_line(|flt|::to_bits(flt10_f32(
        3.0f32, 1.25f32, -2.5f32, 3.75f32, -4.125f32,
        5.5f32, -6.25f32, 7.125f32, -8.5f32, 9.75f32
    )) as u64);
    print_hex_line(|flt|::to_bits(flt12_f64(
        3.0, 1.5, -2.25, 3.75, -4.5, 5.125,
        -6.25, 7.5, -8.75, 9.25, -10.5, 11.75
    )));

    print_hex_line(mix10_grouped(
        2u64, 10u64, 20u64, 30u64, 40u64, 50u64, 60u64, 70u64, 80u64, 90u64,
        1.25, -2.5, 3.75, -4.125, 5.5, -6.25, 7.125, -8.5, 9.75, -10.25
    ));
    print_hex_line(mix10_interleaved(
        2u64, 1.25, 10u64, -2.5, 20u64, 3.75, 30u64, -4.125, 40u64, 5.5,
        50u64, -6.25, 60u64, 7.125, 70u64, -8.5, 80u64, 9.75, 90u64, -10.25
    ));

    let s33: Sret33 = mix10_sret33(
        2u64, 10u64, 20u64, 30u64, 40u64, 50u64, 60u64, 70u64, 80u64, 90u64,
        1.25, -2.5, 3.75, -4.125, 5.5, -6.25, 7.125, -8.5, 9.75, -10.25
    );
    print_hex_line(hash_sret33(@s33));

    |process_exit|::ProcessExit::exit_process(0)
}
"#,
    );
    source
}

#[test]
fn boundary_size_structs_by_value_and_nested_chains() {
    let source = generate_boundary_sizes_source();
    run_torture_program("abi_torture_boundary_sizes", &source);
}

#[test]
fn mixed_int_float_structs_register_pair_sret_and_stack() {
    let source = mixed_integer_float_structs_source();
    run_torture_program("abi_torture_mixed_structs", &source);
}

#[test]
fn high_arity_int_float_and_mixed_args_stack_alignment() {
    let source = high_arity_and_alignment_source();
    run_torture_program("abi_torture_high_arity", &source);
}
