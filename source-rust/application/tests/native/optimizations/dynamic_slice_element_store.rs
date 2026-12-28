// We verify that dynamic-slice element stores and loads (`i16`, `i32`, `f32`,
// `f64`) emit single direct instructions without runtime codec dispatch
// (`cmp #8`/`cmp #4` or byte-loop `strb`), pass `--every-validator` on
// `macos_arm64` and `linux_x86_64`, and agree between Psi and native.

#[path = "../../support/project.rs"]
mod project;

#[test]
fn dynamic_slice_element_stores_emit_single_direct_store_on_arm64_and_x86_64() {
    let source = r#"use {omega}/language/core/process/process_exit.omg;

machine store_f64(dst: @mutable [f64], i: u64, v: f64)
    requires i < dst.length
{
    dst[i] = v;
}

machine store_i16(dst: @mutable [i16], i: u64, v: i16)
    requires i < dst.length
{
    dst[i] = v;
}

machine store_i32(dst: @mutable [i32], i: u64, v: i32)
    requires i < dst.length
{
    dst[i] = v;
}

machine store_f32(dst: @mutable [f32], i: u64, v: f32)
    requires i < dst.length
{
    dst[i] = v;
}

machine load_i16(src: @[i16], i: u64) -> i16
    requires i < src.length
{
    src[i]
}

machine load_i32(src: @[i32], i: u64) -> i32
    requires i < src.length
{
    src[i]
}

machine load_f32(src: @[f32], i: u64) -> f32
    requires i < src.length
{
    src[i]
}

machine load_f64(src: @[f64], i: u64) -> f64
    requires i < src.length
{
    src[i]
}

public machine main()
reaches |process_exit|::ProcessExit {
    mutable a: [f64; 4] = [0.0, 0.0, 0.0, 0.0];
    mutable b: [i16; 4] = [0, 0, 0, 0];
    mutable c: [i32; 4] = [0, 0, 0, 0];
    mutable d: [f32; 4] = [0.0, 0.0, 0.0, 0.0];
    store_f64(@mutable a[0..4], 1, 3.5);
    store_i16(@mutable b[0..4], 1, 42);
    store_i32(@mutable c[0..4], 1, 99);
    store_f32(@mutable d[0..4], 1, 1.5);
    let ok: bool8 =
        load_i16(@b[0..4], 1) == 42i16
        && load_i32(@c[0..4], 1) == 99i32
        && load_f32(@d[0..4], 1) == 1.5f32
        && load_f64(@a[0..4], 1) == 3.5f64;
    transition ok {
        true -> |process_exit|::ProcessExit::exit_process(0),
        false -> |process_exit|::ProcessExit::exit_process(1)
    }
}
"#;
    let build = r#"use {omega}/build/dependency.omg;
use {omega}/language/core/process/process_exit.omg;
use {omega}/language/core/authority/process_authority.omg;
use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "dynamic_slice_element_store" };
    let sys: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let services: [BoundaryServiceReference; 3] = [
        Build::service::<|process_authority|::StandardInput>(builder),
        Build::service::<|process_authority|::StandardOutput>(builder),
        Build::service::<|process_exit|::ProcessExit>(builder)
    ];
    _ = |dependency|::add(builder, sys, @services[..]);
    Optimizations::enable(@mutable builder.optimizations, Optimization::SelectedPackedVectorPromotion);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
}
"#;
    let scratch = project::stage(
        "dynamic-slice-element-store",
        &[("build.omg", build), ("main.omg", source)],
    );

    // Psi execution via `omega run build.omg`
    let psi = project::omega(scratch.path(), &["run", "build.omg"]);
    let (psi_ok, psi_report) = project::status(&psi);
    assert!(psi_ok, "Psi run failed:\n{psi_report}");

    // Validate native builds on both `macos_arm64` and `linux_x86_64` with `--every-validator`.
    for (target, output_directory) in [
        ("macos_arm64", "out-macos-arm64"),
        ("linux_x86_64", "out-linux-x86_64"),
    ] {
        let output = project::omega(
            scratch.path(),
            &[
                "build",
                "--every-validator",
                "--target",
                target,
                "--build-dir",
                output_directory,
                "build.omg",
            ],
        );
        let (command_succeeded, report) = project::status(&output);
        assert!(command_succeeded, "build for {target} failed:\n{report}");
    }

    // Disassembly check on `macos_arm64` (available on macOS hosts via `objdump -d`).
    if cfg!(target_os = "macos") {
        let arm64_binary = scratch
            .path()
            .join("out-macos-arm64/dynamic_slice_element_store");
        if cfg!(target_arch = "aarch64") {
            let run = std::process::Command::new(&arm64_binary).output().unwrap();
            assert_eq!(
                run.status.code(),
                Some(0),
                "macos_arm64 native run failed: {run:?}"
            );
        }
        let disasm = std::process::Command::new("objdump")
            .args(["-d"])
            .arg(&arm64_binary)
            .output()
            .unwrap();
        assert!(disasm.status.success(), "objdump macos_arm64 failed");
        let text = String::from_utf8_lossy(&disasm.stdout);
        // Zero runtime StoreEncodedScalar/LoadEncodedScalar dispatch anywhere in the binary.
        assert!(
            !text.contains("ubfx\t"),
            "unexpected runtime codec dispatch (ubfx) in macos_arm64 disassembly:\n{text}"
        );
        assert!(
            !text.contains("strb\t"),
            "unexpected byte-loop strb in macos_arm64 disassembly:\n{text}"
        );
        // Direct single-instruction stores for i16, i32, f32, f64.
        assert!(
            text.contains("\tstrh\tw"),
            "expected direct `strh` for `[i16]` store in macos_arm64 disassembly:\n{text}"
        );
        assert!(
            text.contains("\tstr\tw"),
            "expected direct `str w` for `[i32]` store in macos_arm64 disassembly:\n{text}"
        );
        assert!(
            text.contains("\tstr\ts0"),
            "expected direct `str s0` for `[f32]` store in macos_arm64 disassembly:\n{text}"
        );
        assert!(
            text.contains("\tstr\td0"),
            "expected direct `str d0` for `[f64]` store in macos_arm64 disassembly:\n{text}"
        );

        // Also disassemble the cross-compiled `linux_x86_64` ELF binary on macOS.
        let x64_binary = scratch
            .path()
            .join("out-linux-x86_64/dynamic_slice_element_store");
        let x64_disassembly = std::process::Command::new("objdump")
            .args(["-d"])
            .arg(&x64_binary)
            .output()
            .unwrap();
        assert!(
            x64_disassembly.status.success(),
            "objdump linux_x86_64 failed"
        );
        let x64_text = String::from_utf8_lossy(&x64_disassembly.stdout);
        assert!(
            !x64_text.contains("cmpq\t$0x8"),
            "unexpected runtime codec dispatch in linux_x86_64 disassembly:\n{x64_text}"
        );
        assert!(
            x64_text.contains("\tmovw\t%si, (%rax,%rdi,2)"),
            "expected direct `movw` for `[i16]` store in linux_x86_64 disassembly:\n{x64_text}"
        );
        assert!(
            x64_text.contains("\tmovl\t%esi, (%rax,%rdi,4)"),
            "expected direct `movl` for `[i32]` store in linux_x86_64 disassembly:\n{x64_text}"
        );
        assert!(
            x64_text.contains("\tvmovd\t%xmm0, (%rax,%rdi,4)"),
            "expected direct `vmovd` for `[f32]` store in linux_x86_64 disassembly:\n{x64_text}"
        );
        assert!(
            x64_text.contains("\tvmovq\t%xmm0, (%rax)"),
            "expected direct `vmovq` for `[f64]` store in linux_x86_64 disassembly:\n{x64_text}"
        );
    } else if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        let x64_binary = scratch
            .path()
            .join("out-linux-x86_64/dynamic_slice_element_store");
        let run = std::process::Command::new(&x64_binary).output().unwrap();
        assert_eq!(
            run.status.code(),
            Some(0),
            "linux_x86_64 native run failed: {run:?}"
        );
        let x64_disassembly = std::process::Command::new("objdump")
            .args(["-d"])
            .arg(&x64_binary)
            .output()
            .unwrap();
        assert!(
            x64_disassembly.status.success(),
            "objdump linux_x86_64 failed"
        );
        let x64_text = String::from_utf8_lossy(&x64_disassembly.stdout);
        assert!(
            !x64_text.contains("cmpq\t$0x8") && !x64_text.contains("cmp\t$0x8"),
            "unexpected runtime codec dispatch in linux_x86_64 disassembly:\n{x64_text}"
        );
    }
}

#[test]
fn unoptimized_dynamic_slice_stores_avoid_runtime_codec_dispatch() {
    let source = r#"use {omega}/language/core/process/process_exit.omg;

machine store_i16(dst: @mutable [i16], i: u64, v: i16)
    requires i < dst.length
{
    dst[i] = v;
}

machine store_f64(dst: @mutable [f64], i: u64, v: f64)
    requires i < dst.length
{
    dst[i] = v;
}

public machine main()
reaches |process_exit|::ProcessExit {
    mutable b: [i16; 4] = [0, 0, 0, 0];
    mutable a: [f64; 4] = [0.0, 0.0, 0.0, 0.0];
    store_i16(@mutable b[0..4], 2, -7i16);
    store_f64(@mutable a[0..4], 3, 2.25f64);
    transition b[2] == -7i16 && a[3] == 2.25f64 {
        true -> |process_exit|::ProcessExit::exit_process(0),
        false -> |process_exit|::ProcessExit::exit_process(1)
    }
}
"#;
    let build = r#"use {omega}/build/dependency.omg;
use {omega}/language/core/process/process_exit.omg;
use {omega}/language/core/authority/process_authority.omg;
use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "dynamic_slice_element_store_unopt" };
    let sys: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let services: [BoundaryServiceReference; 3] = [
        Build::service::<|process_authority|::StandardInput>(builder),
        Build::service::<|process_authority|::StandardOutput>(builder),
        Build::service::<|process_exit|::ProcessExit>(builder)
    ];
    _ = |dependency|::add(builder, sys, @services[..]);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
}
"#;
    let scratch = project::stage(
        "dynamic-slice-element-store-unopt",
        &[("build.omg", build), ("main.omg", source)],
    );

    let psi = project::omega(scratch.path(), &["run", "build.omg"]);
    let (psi_ok, psi_report) = project::status(&psi);
    assert!(psi_ok, "Psi run failed:\n{psi_report}");

    for (target, output_directory) in [
        ("macos_arm64", "out-macos-arm64"),
        ("linux_x86_64", "out-linux-x86_64"),
    ] {
        let output = project::omega(
            scratch.path(),
            &[
                "build",
                "--every-validator",
                "--target",
                target,
                "--build-dir",
                output_directory,
                "build.omg",
            ],
        );
        let (command_succeeded, report) = project::status(&output);
        assert!(
            command_succeeded,
            "unoptimized build for {target} failed:\n{report}"
        );
    }

    if cfg!(target_os = "macos") {
        let arm64_binary = scratch
            .path()
            .join("out-macos-arm64/dynamic_slice_element_store_unopt");
        if cfg!(target_arch = "aarch64") {
            let run = std::process::Command::new(&arm64_binary).output().unwrap();
            assert_eq!(run.status.code(), Some(0));
        }
        let disasm = std::process::Command::new("objdump")
            .args(["-d"])
            .arg(&arm64_binary)
            .output()
            .unwrap();
        assert!(disasm.status.success());
        let text = String::from_utf8_lossy(&disasm.stdout);
        assert!(
            !text.contains("ubfx\t") && !text.contains("strb\t"),
            "unexpected runtime codec dispatch in unoptimized macos_arm64 disassembly:\n{text}"
        );
    }
}
