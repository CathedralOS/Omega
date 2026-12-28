// We verify that dynamic-slice element stores and loads (`i16`, `i32`, `f32`,
// `f64`) emit single direct instructions without runtime codec dispatch
// (`cmp #8`/`cmp #4` or byte-loop `strb`), pass `--every-validator` on
// `macos_arm64` and `linux_x86_64`, and agree between Psi and native.

#[path = "../../support/build_manifest.rs"]
mod build_manifest;
#[path = "../../support/native_binary.rs"]
mod native_binary;
#[path = "../../support/project.rs"]
mod project;

fn run_dynamic_slice_store_case(
    product_name: &str,
    source: &str,
    enabled_optimizations: &[&str],
) -> platform_custody::temporary_directory::TemporaryDirectory {
    let manifest = build_manifest::system_services_application_manifest(
        product_name,
        "|app|::main",
        build_manifest::ALL_HOSTED_TARGETS,
        &[],
        enabled_optimizations,
        &[],
        "",
    );
    let scratch_directory = project::stage(
        &product_name.replace('_', "-"),
        &[("build.omg", manifest.as_str()), ("main.omg", source)],
    );
    project::assert_omega_succeeds(scratch_directory.path(), &["run", "build.omg"]);
    for (target_name, output_directory) in [
        ("macos_arm64", "out-macos-arm64"),
        ("linux_x86_64", "out-linux-x86_64"),
    ] {
        project::assert_omega_succeeds(
            scratch_directory.path(),
            &[
                "build",
                "--every-validator",
                "--target",
                target_name,
                "--build-dir",
                output_directory,
                "build.omg",
            ],
        );
    }
    scratch_directory
}

fn disassemble_objdump_default(binary_path: &std::path::Path) -> String {
    let output = std::process::Command::new("objdump")
        .args(["-d"])
        .arg(binary_path)
        .stdin(std::process::Stdio::null())
        .output()
        .expect("objdump runs");
    assert!(
        output.status.success(),
        "objdump failed on {}: {output:?}",
        binary_path.display()
    );
    String::from_utf8_lossy(&output.stdout).into_owned()
}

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
    let scratch_directory = run_dynamic_slice_store_case(
        "dynamic_slice_element_store",
        source,
        &["SelectedPackedVectorPromotion"],
    );

    if cfg!(target_os = "macos") {
        let arm64_binary = scratch_directory
            .path()
            .join("out-macos-arm64/dynamic_slice_element_store");
        if cfg!(target_arch = "aarch64") {
            project::assert_executable_exit(&arm64_binary, 0, "macos_arm64 native run");
        }
        let arm64_disassembly = disassemble_objdump_default(&arm64_binary);
        native_binary::assert_disassembly_lacks_all(
            &arm64_disassembly,
            &["ubfx\t", "strb\t"],
            "macos_arm64 disassembly",
        );
        native_binary::assert_disassembly_contains_all(
            &arm64_disassembly,
            &["\tstrh\tw", "\tstr\tw", "\tstr\ts0", "\tstr\td0"],
            "macos_arm64 direct stores",
        );

        let x86_64_disassembly = disassemble_objdump_default(
            &scratch_directory
                .path()
                .join("out-linux-x86_64/dynamic_slice_element_store"),
        );
        native_binary::assert_disassembly_lacks_all(
            &x86_64_disassembly,
            &["cmpq\t$0x8"],
            "linux_x86_64 disassembly",
        );
        native_binary::assert_disassembly_contains_all(
            &x86_64_disassembly,
            &[
                "\tmovw\t%si, (%rax,%rdi,2)",
                "\tmovl\t%esi, (%rax,%rdi,4)",
                "\tvmovd\t%xmm0, (%rax,%rdi,4)",
                "\tvmovq\t%xmm0, (%rax)",
            ],
            "linux_x86_64 direct stores",
        );
    } else if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        let x86_64_binary = scratch_directory
            .path()
            .join("out-linux-x86_64/dynamic_slice_element_store");
        project::assert_executable_exit(&x86_64_binary, 0, "linux_x86_64 native run");
        let x86_64_disassembly = disassemble_objdump_default(&x86_64_binary);
        native_binary::assert_disassembly_lacks_all(
            &x86_64_disassembly,
            &["cmpq\t$0x8", "cmp\t$0x8"],
            "linux_x86_64 disassembly",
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
    let scratch_directory =
        run_dynamic_slice_store_case("dynamic_slice_element_store_unopt", source, &[]);

    if cfg!(target_os = "macos") {
        let arm64_binary = scratch_directory
            .path()
            .join("out-macos-arm64/dynamic_slice_element_store_unopt");
        if cfg!(target_arch = "aarch64") {
            project::assert_executable_exit(&arm64_binary, 0, "macos_arm64 unoptimized native run");
        }
        let arm64_disassembly = disassemble_objdump_default(&arm64_binary);
        native_binary::assert_disassembly_lacks_all(
            &arm64_disassembly,
            &["ubfx\t", "strb\t"],
            "unoptimized macos_arm64 disassembly",
        );
    }
}
