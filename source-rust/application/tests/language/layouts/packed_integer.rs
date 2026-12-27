// We verify packed integer, float, mask, and architecture-specific SIMD operations across Psi
// interpretation, native execution (with and without vector promotion/inlining), cross-target
// builds, and disassembly checks.

#[path = "../../support/observations.rs"]
mod observations;
#[path = "../../support/mod.rs"]
mod support;

use platform_custody::temporary_directory::TemporaryDirectory;
use std::fs;

/// Exercise the default policy and explicitly selected packed rewrites.
const SELECTIONS: &[&[&str]] = &[
    &[],
    &[
        "SelectedAcyclicCallInlining",
        "SelectedPackedVectorPromotion",
    ],
];

fn assert_silent_return_under_each_selection(source: &str) {
    for selected in SELECTIONS {
        observations::assert_silent_return(
            || selected_project_source(source, selected),
            &["build.omg"],
        );
    }
}

fn disassemble_linux_x86_64(binary: &std::path::Path) -> String {
    let bytes = fs::read(binary).unwrap();
    assert_eq!(&bytes[..6], b"\x7fELF\x02\x01");
    let first_program_header_offset =
        u64::from_le_bytes(bytes[32..40].try_into().unwrap()) as usize;
    let segment = &bytes[first_program_header_offset..first_program_header_offset + 56];
    let segment_type = u32::from_le_bytes(segment[0..4].try_into().unwrap());
    let segment_flags = u32::from_le_bytes(segment[4..8].try_into().unwrap());
    let segment_offset = u64::from_le_bytes(segment[8..16].try_into().unwrap());
    let segment_size = u64::from_le_bytes(segment[32..40].try_into().unwrap());
    assert_eq!(segment_type, 1);
    assert_ne!(segment_flags & 1, 0);
    assert_eq!(segment_offset, 0);

    // Omega's static ELF has no section table. Its first load segment includes
    // the headers and padding up to the 4 KiB text offset.
    let disassembler_output = std::process::Command::new("objdump")
        .args(["-D", "-b", "binary", "-m", "i386:x86-64", "-M", "intel"])
        .arg("--start-address=0x1000")
        .arg(format!("--stop-address={segment_size:#x}"))
        .arg(binary)
        .output()
        .unwrap();
    assert!(
        disassembler_output.status.success(),
        "{disassembler_output:?}"
    );
    String::from_utf8(disassembler_output.stdout).unwrap()
}

fn project_source(source: &str) -> TemporaryDirectory {
    selected_project_source(source, &[])
}

fn selected_project_source(source: &str, selected: &[&str]) -> TemporaryDirectory {
    let root = support::repository_root();
    let fixture = root.join("source-rust/application/tests/fixtures/simd/positive/wrapping_add");
    let scratch = TemporaryDirectory::create("packed-integer", false).unwrap();
    fs::write(scratch.path().join("main.omg"), source).unwrap();
    let build = fs::read_to_string(fixture.join("build.omg")).unwrap();
    let library = root
        .join("source/library/hardware")
        .to_string_lossy()
        .replace('\\', "/");
    let enabled: String = selected
        .iter()
        .map(|name| {
            format!(
                "    Optimizations::enable(@mutable builder.optimizations, Optimization::{name});\n"
            )
        })
        .collect();
    let build = build
        .replace("../../../../../../../source/library/hardware", &library)
        .replacen("    Build::bind(", &format!("{enabled}    Build::bind("), 1);
    fs::write(scratch.path().join("build.omg"), build).unwrap();
    scratch
}

fn fixture_source(short_input: bool) -> String {
    let root = support::repository_root();
    let fixture = root.join("source-rust/application/tests/fixtures/simd/positive/wrapping_add");
    let source = fs::read_to_string(fixture.join("main.omg")).unwrap();
    if short_input {
        let short = source
            .replace("left: [i16; 8]", "left: [i16; 7]")
            .replace("5i16, -6i16];", "5i16];");
        assert_ne!(source, short);
        short
    } else {
        source
    }
}

fn project(short_input: bool) -> TemporaryDirectory {
    project_source(&fixture_source(short_input))
}

#[test]
fn counted_integer_maps_follow_x86_deployment() {
    const BUILD: &str = include_str!("../../fixtures/simd/positive/auto_vectorize_x86/build.omg");
    const SOURCE: &str = include_str!("../../fixtures/simd/positive/auto_vectorize_x86/main.omg");
    for wide in [false, true] {
        let scratch = observations::project::stage(
            "counted-integer-maps",
            &[("build.omg", BUILD), ("main.omg", SOURCE)],
        );
        let profile: &[&str] = if wide { &["--profile", "avx2"] } else { &[] };
        let mut build = vec![
            "build",
            "--offline",
            "--every-validator",
            "--build-dir",
            "images",
        ];
        build.extend_from_slice(profile);
        for target in ["linux_x86_64", "macos_x86_64", "windows_x86_64"] {
            build.extend(["--target", target]);
        }
        let (output, report) = observations::run(&scratch, &build, &["build.omg"]);
        assert!(output.status.success(), "{report}");

        #[cfg(all(target_arch = "x86_64", target_os = "linux"))]
        {
            let assembly = disassemble_linux_x86_64(
                &scratch.path().join("images/linux_x86_64/x86_integer_maps"),
            );
            let expected: &[&str] = if wide {
                &[
                    "vpbroadcastd",
                    "vpbroadcastw",
                    "vpbroadcastb",
                    "vpmulld",
                    "vpmullw",
                    "vpaddb",
                    "vpslld",
                    "vpsrad",
                    "vpackssdw",
                    "vpermq",
                    "vpsllw",
                ]
            } else {
                &[
                    "pshufd", "pmulld", "pmullw", "paddb", "pslld", "psrad", "psllw",
                ]
            };
            for &mnemonic in expected {
                // AVX releases the destructive SSE tie on the uniform shift,
                // while the narrowed result still occupies an XMM register.
                let register = if wide && mnemonic != "vpsllw" {
                    "ymm"
                } else {
                    "xmm"
                };
                assert!(
                    assembly.lines().any(|line| {
                        line.contains(register)
                            && line.split_ascii_whitespace().any(|token| token == mnemonic)
                    }),
                    "missing {mnemonic} with {register} operands in {assembly}"
                );
            }
        }
        #[cfg(target_arch = "x86_64")]
        let native = if wide {
            std::is_x86_feature_detected!("avx2")
        } else {
            std::is_x86_feature_detected!("sse4.1")
        };
        #[cfg(not(target_arch = "x86_64"))]
        let native = false;
        let host = format!("{}_x86_64", std::env::consts::OS);
        let mut tests = if native {
            vec!["build", "--compare-tests", "--target", host.as_str()]
        } else {
            vec!["run", "--tests", "--target", "linux_x86_64"]
        };
        tests.extend_from_slice(profile);
        let (output, report) = observations::run(&scratch, &tests, &["build.omg"]);
        assert!(output.status.success(), "{report}");
        let expected = if native {
            "native/Psi comparison agrees"
        } else {
            "passed on Psi interpreter"
        };
        for name in ["maps_and_tails", "shifted_stores"] {
            assert!(
                report
                    .lines()
                    .any(|line| line.contains(name) && line.contains(expected)),
                "{report}"
            );
        }
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn packed_rows_keep_resident_and_copied_slice_descriptors() {
    const BUILD: &str =
        include_str!("../../fixtures/simd/positive/resident_descriptor_edges/build.omg");
    const SOURCE: &str =
        include_str!("../../fixtures/simd/positive/resident_descriptor_edges/main.omg");
    let stage = || {
        observations::project::stage(
            "resident-descriptor-edges",
            &[("build.omg", BUILD), ("main.omg", SOURCE)],
        )
    };
    let scratch = stage();
    observations::assert_silent_return(stage, &["--target", "linux_x86_64", "build.omg"]);

    let (emitted, report) = observations::run(
        &scratch,
        &[
            "--target",
            "linux_x86_64",
            "--emit-psi",
            "descriptor-edges.psi",
        ],
        &["build.omg"],
    );
    assert!(emitted.status.success(), "{report}");
    let (replayed, report) = observations::run(
        &scratch,
        &["run", "--target", "linux_x86_64"],
        &["descriptor-edges.psi"],
    );
    assert!(replayed.status.success(), "{report}");
    assert!(
        replayed.stdout.is_empty() && replayed.stderr.is_empty(),
        "{report}"
    );
}

#[test]
fn cache_memory_hints_require_native_execution_and_streaming_stores_agree() {
    let source = include_str!("../../fixtures/simd/positive/cache_memory_hints/main.omg");
    for selected in SELECTIONS {
        let scratch = selected_project_source(source, selected);
        let (interpreted, report) = observations::run(&scratch, &["run"], &["build.omg"]);
        assert!(!interpreted.status.success(), "{report}");
        assert!(
            report.contains("native synchronization admission refused")
                && report.contains("tag 141"),
            "{report}"
        );
        let native = observations::project::build_and_run(scratch.path(), &["build.omg"]);
        assert!(
            native.status.success() && native.stdout.is_empty() && native.stderr.is_empty(),
            "{native:?}"
        );

        // Reached processor hints are native-only. Exercise the identical
        // store checks through a second entry that doesn't reach the hints.
        observations::assert_silent_return(
            || {
                let project = selected_project_source(source, selected);
                let path = project.path().join("build.omg");
                let plan = fs::read_to_string(&path).unwrap();
                fs::write(
                    path,
                    plan.replace("|app|::main", "|app|::check_streaming_stores"),
                )
                .unwrap();
                project
            },
            &["build.omg"],
        );
    }
}

#[test]
fn dependent_additions_wrap_each_lane() {
    assert_silent_return_under_each_selection(&fixture_source(false));
}

#[test]
fn byte_xor_and_carryless_fold_match_all_sixteen_bytes() {
    let source = r#"
use {hardware}/x86_64/pclmulqdq.omg as x86_pclmulqdq;
use {hardware}/x86_64/sse2.omg as x86_sse2;
use {hardware}/x86_64/x86_64.omg as x86;

use {omega}/language/core/hardware/x86_64.omg as cpu;

public machine main() crashes? Trap {
    match |cpu|::cpu_supports(|cpu|::Feature::Pclmulqdq) {
        true -> exercise(),
        false -> unavailable()
    };
    machine unavailable() {}
}

machine exercise()
    requires |cpu|::cpu_supports(|cpu|::Feature::Pclmulqdq)
    crashes? Trap
{
    let left: [u8; 16] = [129u8, 162u8, 54u8, 196u8, 2u8, 215u8, 165u8, 193u8, 243u8, 194u8, 153u8, 100u8, 192u8, 203u8, 105u8, 128u8];
    let right: [u8; 16] = [113u8, 8u8, 52u8, 18u8, 73u8, 61u8, 176u8, 227u8, 69u8, 193u8, 35u8, 171u8, 119u8, 176u8, 21u8, 252u8];
    let a: |x86|::M128i = |x86|::mm_load_si128(@left);
    let b: |x86|::M128i = |x86|::mm_load_si128(@right);
    let xor: |x86|::M128i = |x86_sse2|::mm_xor_si128(@a, @b);
    let fold: |x86|::M128i = |x86_pclmulqdq|::mm_clmul_fold_si128(@a, @b);
    mutable x: [u8; 16];
    mutable product: [u8; 16];
    |x86|::mm_store_si128(@mutable x, @xor);
    |x86|::mm_store_si128(@mutable product, @fold);
    transition x[0] == 240u8 && x[1] == 170u8 && x[2] == 2u8 && x[3] == 214u8
               && x[4] == 75u8 && x[5] == 234u8 && x[6] == 21u8 && x[7] == 34u8
               && x[8] == 182u8 && x[9] == 3u8 && x[10] == 186u8 && x[11] == 207u8
               && x[12] == 183u8 && x[13] == 123u8 && x[14] == 124u8 && x[15] == 124u8
               && product[0] == 14u8 && product[1] == 180u8 && product[2] == 252u8 && product[3] == 245u8
               && product[4] == 92u8 && product[5] == 197u8 && product[6] == 135u8 && product[7] == 1u8
               && product[8] == 49u8 && product[9] == 205u8 && product[10] == 157u8 && product[11] == 48u8
               && product[12] == 245u8 && product[13] == 35u8 && product[14] == 148u8 && product[15] == 55u8 {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_silent_return_under_each_selection(source);
}

#[test]
fn u8x16_wrapping_addition_matches_psi_and_native() {
    let source = r#"
use {hardware}/simd/simd.omg as simd;
use {hardware}/simd/u8x16.omg as u8x16;

public machine main() crashes? Trap {
    let left: [u8; 16] = [255u8, 200u8, 0u8, 127u8, 128u8, 10u8, 250u8, 1u8, 99u8, 254u8, 42u8, 16u8, 240u8, 3u8, 120u8, 200u8];
    let right: [u8; 16] = [1u8, 100u8, 0u8, 1u8, 128u8, 245u8, 10u8, 255u8, 157u8, 3u8, 214u8, 240u8, 20u8, 252u8, 136u8, 56u8];
    let a: |simd|::Lanes<u8, 16> = |u8x16|::load(@left);
    let b: |simd|::Lanes<u8, 16> = |u8x16|::load(@right);
    let sum: |simd|::Lanes<u8, 16> = |u8x16|::wrapping_add(@a, @b);
    mutable out: [u8; 16];
    |u8x16|::store(@mutable out, @sum);
    transition out[0] == 0u8 && out[1] == 44u8 && out[2] == 0u8 && out[3] == 128u8 &&
               out[4] == 0u8 && out[5] == 255u8 && out[6] == 4u8 && out[7] == 0u8 &&
               out[8] == 0u8 && out[9] == 1u8 && out[10] == 0u8 && out[11] == 0u8 &&
               out[12] == 4u8 && out[13] == 255u8 && out[14] == 0u8 && out[15] == 0u8 {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_silent_return_under_each_selection(source);
}

/// A packed sum computed in a helper machine survives when the helper is
/// inlined and the sum is copied through more than one stack slot before it
/// is stored and read.
#[test]
fn u8x16_wrapping_addition_in_a_helper_reaches_its_caller() {
    let source = r#"
use {hardware}/simd/simd.omg as simd;
use {hardware}/simd/u8x16.omg as u8x16;

machine sum() -> u64 {
    let x: [u8; 16] = [1u8, 2u8, 3u8, 4u8, 5u8, 6u8, 7u8, 8u8, 9u8, 10u8, 11u8, 12u8, 13u8, 14u8, 15u8, 16u8];
    let y: [u8; 16] = [17u8, 18u8, 19u8, 20u8, 21u8, 22u8, 23u8, 24u8, 25u8, 26u8, 27u8, 28u8, 29u8, 30u8, 31u8, 32u8];
    let a: |simd|::Lanes<u8, 16> = |u8x16|::load(@x);
    let b: |simd|::Lanes<u8, 16> = |u8x16|::load(@y);
    let s: |simd|::Lanes<u8, 16> = |u8x16|::wrapping_add(@a, @b);
    mutable out: [u8; 16];
    |u8x16|::store(@mutable out, @s);
    (out[0] as u64) + (out[15] as u64)
}

public machine main() crashes? Trap {
    match sum() == 66u64 {
        true -> done(),
        false -> wrong()
    };
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_silent_return_under_each_selection(source);
}

/// Windows of a view cast to `@[u8; 16]` load as lanes, on Psi and in native
/// code, and the cast reference still reads elements directly.
#[test]
fn u8x16_loads_windows_of_a_view() {
    let source = r#"
use {hardware}/simd/simd.omg as simd;
use {hardware}/simd/u8x16.omg as u8x16;

machine sum(row: @[u8]) -> u64 requires row.length >= 33 {
    let a: @[u8; 16] = @row[1..17] as @[u8; 16];
    let b: @[u8; 16] = @row[17..33] as @[u8; 16];
    let va: |simd|::Lanes<u8, 16> = |u8x16|::load(a);
    let vb: |simd|::Lanes<u8, 16> = |u8x16|::load(b);
    let s: |simd|::Lanes<u8, 16> = |u8x16|::wrapping_add(@va, @vb);
    (s.values[0] as u64) + (s.values[15] as u64) + (a[2] as u64)
}
public machine main() crashes? Trap {
    let data: [u8; 40] = [0u8, 1u8, 2u8, 3u8, 4u8, 5u8, 6u8, 7u8, 8u8, 9u8, 10u8, 11u8, 12u8, 13u8, 14u8, 15u8, 16u8, 17u8, 18u8, 19u8, 20u8, 21u8, 22u8, 23u8, 24u8, 25u8, 26u8, 27u8, 28u8, 29u8, 30u8, 31u8, 32u8, 33u8, 34u8, 35u8, 36u8, 37u8, 38u8, 39u8];
    let w: u64 = sum(@data as @[u8]);
    transition w == 69u64 { true -> done(), false -> wrong() }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_silent_return_under_each_selection(source);
}

/// Lanes loaded from windows of shared views add and store into a window of
/// a mutable view, the shape of PNG's Up filter, on Psi and in native code.
#[test]
fn u8x16_stores_into_a_window_of_a_mutable_view() {
    let source = r#"
use {hardware}/simd/simd.omg as simd;
use {hardware}/simd/u8x16.omg as u8x16;

machine up(out: @mutable [u8], raw: @[u8], prior: @[u8]) requires out.length >= 20 && raw.length >= 20 && prior.length >= 20 {
    let x: @[u8; 16] = @raw[2..18] as @[u8; 16];
    let y: @[u8; 16] = @prior[2..18] as @[u8; 16];
    let a: |simd|::Lanes<u8, 16> = |u8x16|::load(x);
    let b: |simd|::Lanes<u8, 16> = |u8x16|::load(y);
    let s: |simd|::Lanes<u8, 16> = |u8x16|::wrapping_add(@a, @b);
    let lane: @mutable [u8; 16] = @mutable out[4..20] as @mutable [u8; 16];
    |u8x16|::store(lane, @s);
}

public machine main() crashes? Trap {
    let raw: [u8; 20] = [0u8, 1u8, 2u8, 3u8, 4u8, 5u8, 6u8, 7u8, 8u8, 9u8, 10u8, 11u8, 12u8, 13u8, 14u8, 15u8, 16u8, 17u8, 18u8, 19u8];
    let prior: [u8; 20] = [250u8, 250u8, 250u8, 250u8, 250u8, 250u8, 250u8, 250u8, 250u8, 250u8, 250u8, 250u8, 250u8, 250u8, 250u8, 250u8, 250u8, 250u8, 250u8, 250u8];
    mutable out: [u8; 20] = [7u8, 7u8, 7u8, 7u8, 7u8, 7u8, 7u8, 7u8, 7u8, 7u8, 7u8, 7u8, 7u8, 7u8, 7u8, 7u8, 7u8, 7u8, 7u8, 7u8];
    up(@mutable out[..], @raw[..], @prior[..]);
    transition out[3] == 7u8 && out[4] == 252u8 && out[9] == 1u8 && out[19] == 11u8 {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    observations::assert_silent_return(|| project_source(source), &["build.omg"]);
}

#[test]
fn i16x8_abs_min_cmpgt_and_bitops_match_psi_and_native() {
    let source = r#"
use {hardware}/simd/simd.omg as simd;
use {hardware}/simd/i16x8.omg as i16x8;

public machine main() crashes? Trap {
    let a_arr: [i16; 8] = [-32768i16, -5i16, 0i16, 7i16, -1i16, 32767i16, -256i16, 255i16];
    let b_arr: [i16; 8] = [10i16, -10i16, 0i16, 12i16, 5i16, -1i16, -300i16, 255i16];
    let mask_arr: [i16; 8] = [-1i16, 0i16, 255i16, 15i16, -256i16, 255i16, -1i16, 0i16];
    let val_arr: [i16; 8] = [42i16, 42i16, 4660i16, 4660i16, 4660i16, 255i16, -123i16, -123i16];

    let a: |simd|::Lanes<i16, 8> = |i16x8|::load(@a_arr);
    let b: |simd|::Lanes<i16, 8> = |i16x8|::load(@b_arr);
    let mask: |simd|::Lanes<i16, 8> = |i16x8|::load(@mask_arr);
    let val: |simd|::Lanes<i16, 8> = |i16x8|::load(@val_arr);

    let abs_v: |simd|::Lanes<i16, 8> = |i16x8|::wrapping_abs(@a);
    let min_v: |simd|::Lanes<i16, 8> = |i16x8|::min(@a, @b);
    let cmp_v: |simd|::Lanes<i16, 8> = |i16x8|::gt_mask(@a, @b);
    let and_v: |simd|::Lanes<i16, 8> = |i16x8|::bit_and(@mask, @val);
    let andn_v: |simd|::Lanes<i16, 8> = |i16x8|::bit_and_not(@mask, @val);

    mutable out_abs: [i16; 8];
    mutable out_min: [i16; 8];
    mutable out_cmp: [i16; 8];
    mutable out_and: [i16; 8];
    mutable out_andn: [i16; 8];

    |i16x8|::store(@mutable out_abs, @abs_v);
    |i16x8|::store(@mutable out_min, @min_v);
    |i16x8|::store(@mutable out_cmp, @cmp_v);
    |i16x8|::store(@mutable out_and, @and_v);
    |i16x8|::store(@mutable out_andn, @andn_v);

    let ok_abs: bool8 = out_abs[0] == -32768i16 && out_abs[1] == 5i16 && out_abs[2] == 0i16 && out_abs[3] == 7i16 &&
                       out_abs[4] == 1i16 && out_abs[5] == 32767i16 && out_abs[6] == 256i16 && out_abs[7] == 255i16;
    let ok_min: bool8 = out_min[0] == -32768i16 && out_min[1] == -10i16 && out_min[2] == 0i16 && out_min[3] == 7i16 &&
                       out_min[4] == -1i16 && out_min[5] == -1i16 && out_min[6] == -300i16 && out_min[7] == 255i16;
    let ok_cmp: bool8 = out_cmp[0] == 0i16 && out_cmp[1] == -1i16 && out_cmp[2] == 0i16 && out_cmp[3] == 0i16 &&
                       out_cmp[4] == 0i16 && out_cmp[5] == -1i16 && out_cmp[6] == -1i16 && out_cmp[7] == 0i16;
    let ok_and: bool8 = out_and[0] == 42i16 && out_and[1] == 0i16 && out_and[2] == 52i16 && out_and[3] == 4i16 &&
                       out_and[4] == 4608i16 && out_and[5] == 255i16 && out_and[6] == -123i16 && out_and[7] == 0i16;
    let ok_andn: bool8 = out_andn[0] == 0i16 && out_andn[1] == 42i16 && out_andn[2] == 4608i16 && out_andn[3] == 4656i16 &&
                        out_andn[4] == 52i16 && out_andn[5] == 0i16 && out_andn[6] == 0i16 && out_andn[7] == -123i16;

    transition ok_abs && ok_min && ok_cmp && ok_and && ok_andn {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_silent_return_under_each_selection(source);
}

#[test]
fn loading_eight_lanes_requires_eight_elements() {
    let (output, report) = observations::run(&project(true), &["run"], &["build.omg"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("expects an array with 8 elements but the supplied array has 7"),
        "{report}"
    );
}

// Every SIMD library operation built from more than one instruction, or from
// an instruction whose lane order matters, is checked lane by lane against a
// scalar reference computed here in Rust, on both Psi and native.
fn i16_array(values: &[i16]) -> String {
    let lanes: Vec<String> = values.iter().map(|value| format!("{value}i16")).collect();
    format!("[{}]", lanes.join(", "))
}

fn u8_array(values: &[u8]) -> String {
    let lanes: Vec<String> = values.iter().map(|value| format!("{value}u8")).collect();
    format!("[{}]", lanes.join(", "))
}

fn lane_checks(name: &str, place: &str, suffix: &str, expected: &[String]) -> String {
    let checks: Vec<String> = expected
        .iter()
        .enumerate()
        .map(|(lane, value)| format!("{place}[{lane}] == {value}{suffix}"))
        .collect();
    format!("    let {name}: bool8 = {};\n", checks.join(" && "))
}

fn i16_checks(name: &str, place: &str, expected: &[i16]) -> String {
    let values: Vec<String> = expected.iter().map(i16::to_string).collect();
    lane_checks(name, place, "i16", &values)
}

fn narrow(value: i16) -> u8 {
    value.clamp(0, 255) as u8
}

fn transpose(rows: &[[i16; 8]; 4], half: usize) -> [[i16; 4]; 4] {
    std::array::from_fn(|column| std::array::from_fn(|row| rows[row][half * 4 + column]))
}

#[test]
fn every_lane_of_the_simd_library_matches_a_scalar_reference_on_psi_and_native() {
    let left_lanes: [i16; 8] = [-3, 100, -32768, 7, 32767, -1, 3, -4];
    let right_lanes: [i16; 8] = [1, -100, 1, -8, 1, 32767, -32768, 4];
    let eight_bytes: [u8; 8] = [0, 128, 255, 1, 2, 127, 4, 200];
    let four_bytes: [u8; 4] = [10, 200, 255, 0];
    let clamping_inputs: [i16; 8] = [-1, 0, 127, 255, 256, 32767, -32768, 42];
    let four_words: [i16; 4] = [-10, 20, 300, -400];
    let rows: [[i16; 8]; 4] =
        std::array::from_fn(|row| std::array::from_fn(|lane| (row * 10 + lane) as i16 - 17));

    let expected_difference: Vec<i16> = (0..8)
        .map(|lane| left_lanes[lane].wrapping_sub(right_lanes[lane]))
        .collect();
    let expected_sum: Vec<i16> = (0..8)
        .map(|lane| left_lanes[lane].wrapping_add(right_lanes[lane]))
        .collect();
    let shifted_by_one: Vec<i16> = left_lanes.iter().map(|value| value >> 1).collect();
    let shifted_by_fifteen: Vec<i16> = left_lanes.iter().map(|value| value >> 15).collect();
    let eight_widened_bytes: Vec<i16> = eight_bytes.iter().map(|&value| i16::from(value)).collect();
    let four_widened_bytes: Vec<i16> = (0..8)
        .map(|lane| four_bytes.get(lane).map_or(0, |&value| i16::from(value)))
        .collect();
    let eight_narrowed_words: Vec<String> = clamping_inputs
        .iter()
        .map(|&value| narrow(value).to_string())
        .collect();
    let four_narrowed_words: Vec<String> = clamping_inputs[..4]
        .iter()
        .map(|&value| narrow(value).to_string())
        .collect();
    let lower_words: Vec<i16> = (0..8)
        .map(|lane| four_words.get(lane).copied().unwrap_or(0))
        .collect();
    let concatenated_low_halves: Vec<i16> = left_lanes[..4]
        .iter()
        .chain(&right_lanes[..4])
        .copied()
        .collect();
    let duplicated_high_half: Vec<i16> = left_lanes[4..]
        .iter()
        .chain(&left_lanes[4..])
        .copied()
        .collect();
    let transposed_low_half = transpose(&rows, 0);
    let transposed_high_half = transpose(&rows, 1);

    // One program keeps all 21 packed results live until its final
    // transition, so native register allocation must spill the frame
    // addresses its packed stores establish.
    let mut groups: Vec<Vec<(String, String)>> = vec![
        vec![
            (
                "ok_sub".into(),
                i16_checks("ok_sub", "sub.values", &expected_difference),
            ),
            (
                "ok_add".into(),
                i16_checks("ok_add", "add.values", &expected_sum),
            ),
            (
                "ok_shift1".into(),
                i16_checks("ok_shift1", "shift1.values", &shifted_by_one),
            ),
            (
                "ok_shift15".into(),
                i16_checks("ok_shift15", "shift15.values", &shifted_by_fifteen),
            ),
            (
                "ok_widen8".into(),
                i16_checks("ok_widen8", "widen8.values", &eight_widened_bytes),
            ),
            (
                "ok_widen4".into(),
                i16_checks("ok_widen4", "widen4.values", &four_widened_bytes),
            ),
        ],
        vec![
            (
                "ok_narrow8".into(),
                lane_checks("ok_narrow8", "narrow8", "u8", &eight_narrowed_words),
            ),
            (
                "ok_narrow4".into(),
                lane_checks("ok_narrow4", "narrow4", "u8", &four_narrowed_words),
            ),
            (
                "ok_low4".into(),
                i16_checks("ok_low4", "low4.values", &lower_words),
            ),
            (
                "ok_concat".into(),
                i16_checks("ok_concat", "concat.values", &concatenated_low_halves),
            ),
            (
                "ok_high".into(),
                i16_checks("ok_high", "high.values", &duplicated_high_half),
            ),
        ],
        Vec::new(),
    ];
    for row in 0..4 {
        // The single transpose repeats its four lanes in the upper half; the
        // pair transposes the upper four columns into the upper half.
        let single_transpose_lanes: Vec<i16> = transposed_low_half[row]
            .iter()
            .chain(&transposed_low_half[row])
            .copied()
            .collect();
        let paired_transpose_lanes: Vec<i16> = transposed_low_half[row]
            .iter()
            .chain(&transposed_high_half[row])
            .copied()
            .collect();
        let (single_check_name, paired_check_name) = (format!("ok_t{row}"), format!("ok_p{row}"));
        groups[2].push((
            single_check_name.clone(),
            i16_checks(
                &single_check_name,
                &format!("t.row{row}.values"),
                &single_transpose_lanes,
            ),
        ));
        groups[2].push((
            paired_check_name.clone(),
            i16_checks(
                &paired_check_name,
                &format!("p.row{row}.values"),
                &paired_transpose_lanes,
            ),
        ));
    }

    {
        let group: Vec<(String, String)> = groups.into_iter().flatten().collect();
        let checks: String = group.iter().map(|(_, check)| check.as_str()).collect();
        let verdicts: Vec<&str> = group.iter().map(|(name, _)| name.as_str()).collect();
        let source = format!(
            r#"
use {{hardware}}/simd/simd.omg as simd;
use {{hardware}}/simd/i16x8.omg as i16x8;
use {{hardware}}/simd/transpose.omg as transpose;

public machine main() crashes? Trap {{
    let a_arr: [i16; 8] = {a};
    let b_arr: [i16; 8] = {b};
    let a: |simd|::Lanes<i16, 8> = |i16x8|::load(@a_arr);
    let b: |simd|::Lanes<i16, 8> = |i16x8|::load(@b_arr);
    let sub: |simd|::Lanes<i16, 8> = |i16x8|::wrapping_sub(@a, @b);
    let add: |simd|::Lanes<i16, 8> = |i16x8|::wrapping_add(@a, @b);
    let shift1: |simd|::Lanes<i16, 8> = |i16x8|::shift_right_arithmetic::<1>(@a);
    let shift15: |simd|::Lanes<i16, 8> = |i16x8|::shift_right_arithmetic::<15>(@a);
    let bytes8: [u8; 8] = {bytes8};
    let widen8: |simd|::Lanes<i16, 8> = |i16x8|::widen_u8x8(@bytes8);
    let bytes4: [u8; 4] = {bytes4};
    let widen4: |simd|::Lanes<i16, 8> = |i16x8|::widen_u8x4(@bytes4);
    let clip_arr: [i16; 8] = {clip};
    let clip: |simd|::Lanes<i16, 8> = |i16x8|::load(@clip_arr);
    let narrow8: [u8; 8] = |i16x8|::saturating_narrow_u8x8(@clip);
    let narrow4: [u8; 4] = |i16x8|::saturating_narrow_u8x4(@clip);
    let quad: [i16; 4] = {quad};
    let low4: |simd|::Lanes<i16, 8> = |i16x8|::load_low4(@quad);
    let concat: |simd|::Lanes<i16, 8> = |i16x8|::concat_low4(@a, @b);
    let high: |simd|::Lanes<i16, 8> = |i16x8|::high4(@a);
    let r0: [i16; 8] = {r0};
    let r1: [i16; 8] = {r1};
    let r2: [i16; 8] = {r2};
    let r3: [i16; 8] = {r3};
    let rows: |simd|::Rows4x4 = |simd|::Rows4x4 {{
        row0: |i16x8|::load(@r0), row1: |i16x8|::load(@r1),
        row2: |i16x8|::load(@r2), row3: |i16x8|::load(@r3)
    }};
    let t: |simd|::Rows4x4 = |transpose|::transpose4x4(@rows);
    let p: |simd|::Rows4x4 = |transpose|::transpose4x4_pair(@rows);
{checks}    transition {verdict} {{
        true -> done(),
        false -> wrong()
    }}
    machine done() {{}}
    machine wrong() crashes Trap {{ crash Trap; }}
}}
"#,
            a = i16_array(&left_lanes),
            b = i16_array(&right_lanes),
            bytes8 = u8_array(&eight_bytes),
            bytes4 = u8_array(&four_bytes),
            clip = i16_array(&clamping_inputs),
            quad = i16_array(&four_words),
            r0 = i16_array(&rows[0]),
            r1 = i16_array(&rows[1]),
            r2 = i16_array(&rows[2]),
            r3 = i16_array(&rows[3]),
            verdict = verdicts.join(" && "),
        );
        assert_silent_return_under_each_selection(&source);
    }
}

// A Build check and a native build both accept the SIMD library machine
// reached by main across x86-64 and AArch64 targets.
#[test]
fn packed_instruction_catalog_target_applies_to_checks_and_native_builds() {
    let scratch = project(false);
    let build = scratch.path().join("build.omg");
    let source = fs::read_to_string(&build).unwrap();
    for target in ["linux_x86_64", "linux_arm64"] {
        let build_source = source
            .lines()
            .filter(|line| !line.contains("Build::bind(") || line.contains(target))
            .collect::<Vec<_>>()
            .join("\n");
        fs::write(&build, build_source).unwrap();
        let (output, report) =
            observations::run(&scratch, &["--check", "--target", target], &["build.omg"]);
        assert!(output.status.success(), "{target} --check: {report}");
        let (output, report) =
            observations::run(&scratch, &["build", "--target", target], &["build.omg"]);
        assert!(output.status.success(), "{target} build: {report}");
    }
}

// The instruction contracts are reached only through `asm`; importing the
// file as ordinary core API is refused.
#[test]
fn packed_instruction_contracts_are_not_importable() {
    let source = r#"
use {omega}/language/core/hardware/assembly_packed_integer.omg as packed;

public machine main() {}
"#;
    let (output, report) = observations::run(&project_source(source), &["run"], &["build.omg"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("cannot import `assembly_packed_integer.omg`; write checked assembly instructions in an `asm machine` instead"),
        "{report}"
    );
}

#[test]
fn f32x4_arithmetic_and_fma_match_psi_and_native() {
    let source = r#"
use {hardware}/simd/simd.omg as simd;
use {hardware}/simd/f32x4.omg as f32x4;

public machine main() crashes? Trap {
    let va_arr: [f32; 4] = [1.5f32, -2.25f32, 3.0f32, 16777217.0f32];
    let vb_arr: [f32; 4] = [2.0f32, 4.0f32, -0.5f32, 1.0f32];
    let vc_arr: [f32; 4] = [0.25f32, 10.0f32, 1.5f32, -16777216.0f32];

    let va: |simd|::Lanes<f32, 4> = |f32x4|::load(@va_arr);
    let vb: |simd|::Lanes<f32, 4> = |f32x4|::load(@vb_arr);
    let vc: |simd|::Lanes<f32, 4> = |f32x4|::load(@vc_arr);

    let sum: |simd|::Lanes<f32, 4> = |f32x4|::add(@va, @vb);
    let diff: |simd|::Lanes<f32, 4> = |f32x4|::sub(@va, @vb);
    let prod: |simd|::Lanes<f32, 4> = |f32x4|::mul(@va, @vb);
    let acc1: |simd|::Lanes<f32, 4> = |f32x4|::fma(@va, @vb, @vc);
    let acc2: |simd|::Lanes<f32, 4> = |f32x4|::fma(@vb, @vb, @acc1);

    mutable out_sum: [f32; 4];
    mutable out_diff: [f32; 4];
    mutable out_prod: [f32; 4];
    mutable out_acc1: [f32; 4];
    mutable out_acc2: [f32; 4];
    |f32x4|::store(@mutable out_sum, @sum);
    |f32x4|::store(@mutable out_diff, @diff);
    |f32x4|::store(@mutable out_prod, @prod);
    |f32x4|::store(@mutable out_acc1, @acc1);
    |f32x4|::store(@mutable out_acc2, @acc2);

    // Also test single-rounding IEEE-754 FMA: (1 + 2^-12) * (1 - 2^-12) - 1 = -2^-24,
    // which separate mul + sub rounds to 0.0f32.
    let fma_a_arr: [f32; 4] = [1.000244140625f32, 1.000244140625f32, 1.000244140625f32, 1.000244140625f32];
    let fma_b_arr: [f32; 4] = [0.999755859375f32, 0.999755859375f32, 0.999755859375f32, 0.999755859375f32];
    let fma_c_arr: [f32; 4] = [-1.0f32, -1.0f32, -1.0f32, -1.0f32];
    let fa: |simd|::Lanes<f32, 4> = |f32x4|::load(@fma_a_arr);
    let fb: |simd|::Lanes<f32, 4> = |f32x4|::load(@fma_b_arr);
    let fc: |simd|::Lanes<f32, 4> = |f32x4|::load(@fma_c_arr);
    let fma_exact: |simd|::Lanes<f32, 4> = |f32x4|::fma(@fa, @fb, @fc);
    mutable out_exact: [f32; 4];
    |f32x4|::store(@mutable out_exact, @fma_exact);

    let ok_basic: bool8 =
        out_sum[0] == 3.5f32 && out_sum[1] == 1.75f32 && out_sum[2] == 2.5f32 &&
        out_diff[0] == -0.5f32 && out_diff[1] == -6.25f32 && out_diff[2] == 3.5f32 &&
        out_prod[0] == 3.0f32 && out_prod[1] == -9.0f32 && out_prod[2] == -1.5f32 &&
        out_acc1[0] == 3.25f32 && out_acc1[1] == 1.0f32 && out_acc1[2] == 0.0f32 &&
        out_acc2[0] == 7.25f32 && out_acc2[1] == 17.0f32 && out_acc2[2] == 0.25f32;
    let ok_fma_exact: bool8 =
        out_exact[0] == -0.000000059604644775390625f32 &&
        out_exact[1] == -0.000000059604644775390625f32 &&
        out_exact[2] == -0.000000059604644775390625f32 &&
        out_exact[3] == -0.000000059604644775390625f32;
    transition ok_basic && ok_fma_exact {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_silent_return_under_each_selection(source);
}

#[test]
fn f32x4_builds_for_x86_64_and_aarch64_with_vector_promotion() {
    let source = r#"
use {hardware}/simd/simd.omg as simd;
use {hardware}/simd/f32x4.omg as f32x4;

public machine main() crashes? Trap {
    let a: [f32; 4] = [1.0f32, 2.0f32, 3.0f32, 4.0f32];
    let b: [f32; 4] = [5.0f32, 6.0f32, 7.0f32, 8.0f32];
    let c: [f32; 4] = [9.0f32, 10.0f32, 11.0f32, 12.0f32];
    let la: |simd|::Lanes<f32, 4> = |f32x4|::load(@a);
    let lb: |simd|::Lanes<f32, 4> = |f32x4|::load(@b);
    let lc: |simd|::Lanes<f32, 4> = |f32x4|::load(@c);
    let r: |simd|::Lanes<f32, 4> = |f32x4|::fma(@la, @lb, @lc);
    mutable out: [f32; 4];
    |f32x4|::store(@mutable out, @r);
}
"#;
    for selected in SELECTIONS {
        let scratch = selected_project_source(source, selected);
        let build = scratch.path().join("build.omg");
        let base = fs::read_to_string(&build).unwrap();
        for target in ["linux_x86_64", "linux_arm64"] {
            let build_source = base
                .lines()
                .filter(|line| !line.contains("Build::bind(") || line.contains(target))
                .collect::<Vec<_>>()
                .join("\n");
            fs::write(&build, build_source).unwrap();
            let (output, report) =
                observations::run(&scratch, &["build", "--target", target], &["build.omg"]);
            assert!(
                output.status.success(),
                "{target} build ({selected:?}): {report}"
            );
        }
    }
}

#[test]
fn u8x16_eq_gt_signed_bit_and_movemask_match_psi_and_native() {
    let source = r#"
use {hardware}/x86_64/sse2.omg as x86_sse2;
use {hardware}/x86_64/x86_64.omg as x86;

public machine main() crashes? Trap {
    // 1. mm_cmpeq_epi8 + mm_movemask_epi8: match ASCII space (0x20) across a 16-byte chunk.
    // Spaces at lanes 0, 5, 11, 15 -> mask = (1<<0)|(1<<5)|(1<<11)|(1<<15) = 0x8821 = 34849u32.
    let chunk: [u8; 16] = [
        32u8, 97u8, 98u8, 99u8, 100u8, 32u8, 120u8, 121u8,
        122u8, 48u8, 57u8, 32u8, 65u8, 90u8, 95u8, 32u8
    ];
    let spaces: [u8; 16] = [
        32u8, 32u8, 32u8, 32u8, 32u8, 32u8, 32u8, 32u8,
        32u8, 32u8, 32u8, 32u8, 32u8, 32u8, 32u8, 32u8
    ];
    let vc: |x86|::M128i = |x86|::mm_load_si128(@chunk);
    let vs: |x86|::M128i = |x86|::mm_load_si128(@spaces);
    let eq_spaces: |x86|::M128i = |x86_sse2|::mm_cmpeq_epi8(@vc, @vs);
    mutable eq_out: [u8; 16];
    |x86|::mm_store_si128(@mutable eq_out, @eq_spaces);
    let space_mask: u32 = |x86_sse2|::mm_movemask_epi8(@eq_spaces);

    // 2. mm_cmpgt_epi8: test signed 8-bit boundary (0x7F=127 > 0x80=-128 -> 0xFF;
    //    0x80=-128 > 0x7F=127 -> 0x00; 0xFF=-1 > 0x80=-128 -> 0xFF; 0x00=0 > 0xFF=-1 -> 0xFF;
    //    equal lanes -> 0x00).
    let left_s: [u8; 16] = [
        127u8, 128u8, 255u8, 0u8, 127u8, 128u8, 10u8, 10u8,
        65u8, 90u8, 97u8, 122u8, 200u8, 129u8, 1u8, 255u8
    ];
    let right_s: [u8; 16] = [
        128u8, 127u8, 128u8, 255u8, 127u8, 128u8, 9u8, 11u8,
        64u8, 91u8, 96u8, 123u8, 199u8, 130u8, 0u8, 0u8
    ];
    // Signed GT per lane:
    // 0: 127 > -128 => T (bit 0)
    // 1: -128 > 127 => F
    // 2: -1 > -128 => T (bit 2)
    // 3: 0 > -1 => T (bit 3)
    // 4: 127 > 127 => F
    // 5: -128 > -128 => F
    // 6: 10 > 9 => T (bit 6)
    // 7: 10 > 11 => F
    // 8: 65 > 64 => T (bit 8)
    // 9: 90 > 91 => F
    // 10: 97 > 96 => T (bit 10)
    // 11: 122 > 123 => F
    // 12: -56 > -57 => T (bit 12)
    // 13: -127 > -126 => F
    // 14: 1 > 0 => T (bit 14)
    // 15: -1 > 0 => F
    // Expected movemask = 0x554D = 21837u32.
    let vl: |x86|::M128i = |x86|::mm_load_si128(@left_s);
    let vr: |x86|::M128i = |x86|::mm_load_si128(@right_s);
    let gt_res: |x86|::M128i = |x86_sse2|::mm_cmpgt_epi8(@vl, @vr);
    mutable gt_out: [u8; 16];
    |x86|::mm_store_si128(@mutable gt_out, @gt_res);
    let gt_mask: u32 = |x86_sse2|::mm_movemask_epi8(@gt_res);

    // 3. mm_and_si128 + mm_cmpgt_epi8: classify lowercase ASCII ('a'..'z' = 97..=122)
    //    via (chunk > 96) & (123 > chunk).
    //    In `chunk`, lowercase letters are at lanes 1, 2, 3, 4, 6, 7, 8 -> mask = 0x01DE = 478u32.
    let lo_bound: [u8; 16] = [
        96u8, 96u8, 96u8, 96u8, 96u8, 96u8, 96u8, 96u8,
        96u8, 96u8, 96u8, 96u8, 96u8, 96u8, 96u8, 96u8
    ];
    let hi_bound: [u8; 16] = [
        123u8, 123u8, 123u8, 123u8, 123u8, 123u8, 123u8, 123u8,
        123u8, 123u8, 123u8, 123u8, 123u8, 123u8, 123u8, 123u8
    ];
    let vlo: |x86|::M128i = |x86|::mm_load_si128(@lo_bound);
    let vhi: |x86|::M128i = |x86|::mm_load_si128(@hi_bound);
    let gt_lo: |x86|::M128i = |x86_sse2|::mm_cmpgt_epi8(@vc, @vlo);
    let lt_hi: |x86|::M128i = |x86_sse2|::mm_cmpgt_epi8(@vhi, @vc);
    let is_lower: |x86|::M128i = |x86_sse2|::mm_and_si128(@gt_lo, @lt_hi);
    let lower_mask: u32 = |x86_sse2|::mm_movemask_epi8(@is_lower);

    // 4. movemask edge cases: all-0, all-FF, lane 0 only, lane 15 only.
    let zeros: [u8; 16] = [0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8];
    let ones: [u8; 16] = [255u8, 255u8, 255u8, 255u8, 255u8, 255u8, 255u8, 255u8, 255u8, 255u8, 255u8, 255u8, 255u8, 255u8, 255u8, 255u8];
    let lane0: [u8; 16] = [128u8, 127u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 127u8];
    let lane15: [u8; 16] = [127u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 128u8];
    let vz: |x86|::M128i = |x86|::mm_load_si128(@zeros);
    let vo: |x86|::M128i = |x86|::mm_load_si128(@ones);
    let v0: |x86|::M128i = |x86|::mm_load_si128(@lane0);
    let v15: |x86|::M128i = |x86|::mm_load_si128(@lane15);
    let mz: u32 = |x86_sse2|::mm_movemask_epi8(@vz);
    let mo: u32 = |x86_sse2|::mm_movemask_epi8(@vo);
    let m0: u32 = |x86_sse2|::mm_movemask_epi8(@v0);
    let m15: u32 = |x86_sse2|::mm_movemask_epi8(@v15);

    transition eq_out[0] == 255u8 && eq_out[1] == 0u8 && eq_out[5] == 255u8 && eq_out[15] == 255u8 &&
               space_mask == 34849u32 &&
               gt_out[0] == 255u8 && gt_out[1] == 0u8 && gt_out[2] == 255u8 && gt_out[3] == 255u8 &&
               gt_mask == 21837u32 &&
               lower_mask == 478u32 &&
               mz == 0u32 && mo == 65535u32 && m0 == 1u32 && m15 == 32768u32 {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_silent_return_under_each_selection(source);

    // Also verify cross-compilation to linux_x86_64 and linux_arm64 under both selections.
    for selected in SELECTIONS {
        let scratch = selected_project_source(source, selected);
        let build = scratch.path().join("build.omg");
        let base = fs::read_to_string(&build).unwrap();
        for target in ["linux_x86_64", "linux_arm64"] {
            let build_source = base
                .lines()
                .filter(|line| !line.contains("Build::bind(") || line.contains(target))
                .collect::<Vec<_>>()
                .join("\n");
            fs::write(&build, build_source).unwrap();
            let (output, report) =
                observations::run(&scratch, &["build", "--target", target], &["build.omg"]);
            assert!(
                output.status.success(),
                "{target} build ({selected:?}): {report}"
            );
        }
    }
}

#[test]
fn u32x4_shift_and_bitwise_ops_match_psi_and_native() {
    let a: [u32; 4] = [0x6a09_e667, 0xbb67_ae85, 0x3c6e_f372, 0xa54f_f53a];
    let b: [u32; 4] = [0x510e_527f, 0x9b05_688c, 0x1f83_d9ab, 0x5be0_cd19];
    let c: [u32; 4] = [0x428a_2f98, 0x7137_4491, 0xb5c0_fbcf, 0xe9b5_dba5];

    let shl0: [u32; 4] = a;
    let shr0: [u32; 4] = a;
    let shl31: [u32; 4] = a.map(|x| x << 31);
    let shr31: [u32; 4] = a.map(|x| x >> 31);
    let and_ab: [u32; 4] = std::array::from_fn(|i| a[i] & b[i]);
    let andn_ab: [u32; 4] = std::array::from_fn(|i| (!a[i]) & b[i]);
    let andn_ba: [u32; 4] = std::array::from_fn(|i| (!b[i]) & a[i]);
    let xor_ab: [u32; 4] = std::array::from_fn(|i| a[i] ^ b[i]);
    let or_ab: [u32; 4] = std::array::from_fn(|i| a[i] | b[i]);

    // Mini SHA-256 primitives across 4 lanes:
    // rotr32(x, 7) = (x >> 7) | (x << 25)
    // Sigma0(a) = rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22)
    // Ch(a, b, c) = (a & b) ^ (!a & c)
    // Maj(a, b, c) = (a & b) ^ (a & c) ^ (b & c)
    // round = Sigma0(a) ^ Ch(a, b, c) ^ Maj(a, b, c)
    let sha_round: [u32; 4] = std::array::from_fn(|i| {
        let s0 = a[i].rotate_right(2) ^ a[i].rotate_right(13) ^ a[i].rotate_right(22);
        let ch = (a[i] & b[i]) ^ ((!a[i]) & c[i]);
        let maj = (a[i] & b[i]) ^ (a[i] & c[i]) ^ (b[i] & c[i]);
        s0 ^ ch ^ maj
    });

    let fmt_u32x4 = |v: [u32; 4]| format!("[{}u32, {}u32, {}u32, {}u32]", v[0], v[1], v[2], v[3]);
    let fmt_eq = |name: &str, v: [u32; 4]| {
        format!(
            "{name}[0] == {}u32 && {name}[1] == {}u32 && {name}[2] == {}u32 && {name}[3] == {}u32",
            v[0], v[1], v[2], v[3]
        )
    };

    let source = format!(
        r#"
use {{hardware}}/simd/simd.omg as simd;
use {{hardware}}/simd/u32x4.omg as u32x4;

public machine rotr<const R: u64, const L: u64>(x: @|simd|::Lanes<u32, 4>) -> |simd|::Lanes<u32, 4>
requires R < 32u64
requires L < 32u64 {{
    let hi: |simd|::Lanes<u32, 4> = |u32x4|::shift_right::<R>(x);
    let lo: |simd|::Lanes<u32, 4> = |u32x4|::shift_left::<L>(x);
    |u32x4|::bit_or(@hi, @lo)
}}

public machine main() crashes? Trap {{
    let a_arr: [u32; 4] = {a_lit};
    let b_arr: [u32; 4] = {b_lit};
    let c_arr: [u32; 4] = {c_lit};
    let va: |simd|::Lanes<u32, 4> = |u32x4|::load(@a_arr);
    let vb: |simd|::Lanes<u32, 4> = |u32x4|::load(@b_arr);
    let vc: |simd|::Lanes<u32, 4> = |u32x4|::load(@c_arr);

    // Edge-case shift counts 0 and 31 (including high-bit logical right shift).
    let v_shl0: |simd|::Lanes<u32, 4> = |u32x4|::shift_left::<0u64>(@va);
    let v_shr0: |simd|::Lanes<u32, 4> = |u32x4|::shift_right::<0u64>(@va);
    let v_shl31: |simd|::Lanes<u32, 4> = |u32x4|::shift_left::<31u64>(@va);
    let v_shr31: |simd|::Lanes<u32, 4> = |u32x4|::shift_right::<31u64>(@va);
    mutable out_shl0: [u32; 4];
    mutable out_shr0: [u32; 4];
    mutable out_shl31: [u32; 4];
    mutable out_shr31: [u32; 4];
    |u32x4|::store(@mutable out_shl0, @v_shl0);
    |u32x4|::store(@mutable out_shr0, @v_shr0);
    |u32x4|::store(@mutable out_shl31, @v_shl31);
    |u32x4|::store(@mutable out_shr31, @v_shr31);

    // Direct bitwise ops (including asymmetric bit_and_not operand order check).
    let v_and: |simd|::Lanes<u32, 4> = |u32x4|::bit_and(@va, @vb);
    let v_andn_ab: |simd|::Lanes<u32, 4> = |u32x4|::bit_and_not(@va, @vb);
    let v_andn_ba: |simd|::Lanes<u32, 4> = |u32x4|::bit_and_not(@vb, @va);
    let v_xor: |simd|::Lanes<u32, 4> = |u32x4|::bit_xor(@va, @vb);
    let v_or: |simd|::Lanes<u32, 4> = |u32x4|::bit_or(@va, @vb);
    mutable out_and: [u32; 4];
    mutable out_andn_ab: [u32; 4];
    mutable out_andn_ba: [u32; 4];
    mutable out_xor: [u32; 4];
    mutable out_or: [u32; 4];
    |u32x4|::store(@mutable out_and, @v_and);
    |u32x4|::store(@mutable out_andn_ab, @v_andn_ab);
    |u32x4|::store(@mutable out_andn_ba, @v_andn_ba);
    |u32x4|::store(@mutable out_xor, @v_xor);
    |u32x4|::store(@mutable out_or, @v_or);

    // Mini SHA-256 round expression: Sigma0(a) ^ Ch(a, b, c) ^ Maj(a, b, c).
    let r2: |simd|::Lanes<u32, 4> = rotr::<2u64, 30u64>(@va);
    let r13: |simd|::Lanes<u32, 4> = rotr::<13u64, 19u64>(@va);
    let r22: |simd|::Lanes<u32, 4> = rotr::<22u64, 10u64>(@va);
    let s0_tmp: |simd|::Lanes<u32, 4> = |u32x4|::bit_xor(@r2, @r13);
    let s0: |simd|::Lanes<u32, 4> = |u32x4|::bit_xor(@s0_tmp, @r22);

    let ab: |simd|::Lanes<u32, 4> = |u32x4|::bit_and(@va, @vb);
    let not_a_c: |simd|::Lanes<u32, 4> = |u32x4|::bit_and_not(@va, @vc);
    let ch: |simd|::Lanes<u32, 4> = |u32x4|::bit_xor(@ab, @not_a_c);

    let ac: |simd|::Lanes<u32, 4> = |u32x4|::bit_and(@va, @vc);
    let bc: |simd|::Lanes<u32, 4> = |u32x4|::bit_and(@vb, @vc);
    let maj_tmp: |simd|::Lanes<u32, 4> = |u32x4|::bit_xor(@ab, @ac);
    let maj: |simd|::Lanes<u32, 4> = |u32x4|::bit_xor(@maj_tmp, @bc);

    let round_tmp: |simd|::Lanes<u32, 4> = |u32x4|::bit_xor(@s0, @ch);
    let round: |simd|::Lanes<u32, 4> = |u32x4|::bit_xor(@round_tmp, @maj);
    mutable out_round: [u32; 4];
    |u32x4|::store(@mutable out_round, @round);

    transition {eq_shl0} && {eq_shr0} && {eq_shl31} && {eq_shr31} &&
               {eq_and} && {eq_andn_ab} && {eq_andn_ba} && {eq_xor} && {eq_or} &&
               {eq_round} {{
        true -> done(),
        false -> wrong()
    }}
    machine done() {{}}
    machine wrong() crashes Trap {{ crash Trap; }}
}}
"#,
        a_lit = fmt_u32x4(a),
        b_lit = fmt_u32x4(b),
        c_lit = fmt_u32x4(c),
        eq_shl0 = fmt_eq("out_shl0", shl0),
        eq_shr0 = fmt_eq("out_shr0", shr0),
        eq_shl31 = fmt_eq("out_shl31", shl31),
        eq_shr31 = fmt_eq("out_shr31", shr31),
        eq_and = fmt_eq("out_and", and_ab),
        eq_andn_ab = fmt_eq("out_andn_ab", andn_ab),
        eq_andn_ba = fmt_eq("out_andn_ba", andn_ba),
        eq_xor = fmt_eq("out_xor", xor_ab),
        eq_or = fmt_eq("out_or", or_ab),
        eq_round = fmt_eq("out_round", sha_round),
    );
    assert_silent_return_under_each_selection(&source);

    // Also verify cross-compilation to linux_x86_64 and linux_arm64 under both selections.
    for selected in SELECTIONS {
        let scratch = selected_project_source(&source, selected);
        let build = scratch.path().join("build.omg");
        let base = fs::read_to_string(&build).unwrap();
        for target in ["linux_x86_64", "linux_arm64"] {
            let build_source = base
                .lines()
                .filter(|line| !line.contains("Build::bind(") || line.contains(target))
                .collect::<Vec<_>>()
                .join("\n");
            fs::write(&build, build_source).unwrap();
            let (output, report) =
                observations::run(&scratch, &["build", "--target", target], &["build.omg"]);
            assert!(
                output.status.success(),
                "{target} build ({selected:?}): {report}"
            );
        }
    }
}

#[test]
fn signed_dword_shifts_preserve_sign_and_round_down() {
    let lanes = [i32::MIN, -3, 3, i32::MAX];
    let input = lanes
        .map(|lane_value| format!("{lane_value}i32"))
        .join(", ");
    let mut operations = String::new();
    let mut checks = Vec::new();
    for count in [0, 1, 7, 9, 31] {
        operations.push_str(&format!(
            "let r{count}: |simd|::Lanes<i32, 4> = |words|::shift_right_arithmetic::<{count}u64>(@input);\n"
        ));
        for (lane_index, value) in lanes.iter().enumerate() {
            checks.push(format!(
                "r{count}.values[{lane_index}] == {}i32",
                value >> count
            ));
        }
    }
    let checks = checks.join(" && ");
    assert_silent_return_under_each_selection(&format!(
        r#"
use {{hardware}}/simd/i32x4.omg as words;
use {{hardware}}/simd/simd.omg as simd;
public machine main() crashes? Trap {{
    let input: |simd|::Lanes<i32, 4> = |simd|::Lanes {{ values: [{input}] }};
    {operations}
    transition {checks} {{ true -> done(), false -> wrong() }}
    machine done() {{}}
    machine wrong() crashes Trap {{ crash Trap; }}
}}
"#
    ));
}

#[test]
fn signed_dword_products_wrap_independently() {
    let left = [i32::MIN, i32::MAX, -65537, 12345];
    let right = [-1, 2, 65537, -7];
    let literals = |lanes: [i32; 4]| {
        lanes
            .map(|lane_value| format!("{lane_value}i32"))
            .join(", ")
    };
    let checks = left
        .iter()
        .zip(right)
        .enumerate()
        .map(|(lane_index, (left_value, right_value))| {
            format!(
                "product.values[{lane_index}] == {}i32",
                left_value.wrapping_mul(right_value)
            )
        })
        .collect::<Vec<_>>()
        .join(" && ");
    let source = format!(
        r#"
use {{hardware}}/simd/i32x4.omg as words;
use {{hardware}}/simd/simd.omg as simd;
public machine main() crashes? Trap {{
    let a: |simd|::Lanes<i32, 4> = |simd|::Lanes {{ values: [{}] }};
    let b: |simd|::Lanes<i32, 4> = |simd|::Lanes {{ values: [{}] }};
    let product: |simd|::Lanes<i32, 4> = |words|::wrapping_mul(@a, @b);
    transition {checks} {{ true -> done(), false -> wrong() }}
    machine done() {{}}
    machine wrong() crashes Trap {{ crash Trap; }}
}}
"#,
        literals(left),
        literals(right)
    );
    assert_silent_return_under_each_selection(&source);
}

#[test]
fn signed_dword_subtractions_wrap_independently() {
    let left = [7i32, -11, i32::MAX, i32::MIN + 1];
    let right = [9, -20, -1, 2];
    let literals = |lanes: [i32; 4]| {
        lanes
            .map(|lane_value| format!("{lane_value}i32"))
            .join(", ")
    };
    let checks = left
        .iter()
        .zip(right)
        .enumerate()
        .map(|(lane_index, (left_value, right_value))| {
            format!(
                "difference.values[{lane_index}] == {}i32",
                left_value.wrapping_sub(right_value)
            )
        })
        .collect::<Vec<_>>()
        .join(" && ");
    let source = format!(
        r#"
use {{hardware}}/simd/i32x4.omg as words;
use {{hardware}}/simd/simd.omg as simd;
public machine main() crashes? Trap {{
    let a: |simd|::Lanes<i32, 4> = |simd|::Lanes {{ values: [{}] }};
    let b: |simd|::Lanes<i32, 4> = |simd|::Lanes {{ values: [{}] }};
    let difference: |simd|::Lanes<i32, 4> = |words|::wrapping_sub(@a, @b);
    transition {checks} {{ true -> done(), false -> wrong() }}
    machine done() {{}}
    machine wrong() crashes Trap {{ crash Trap; }}
}}
"#,
        literals(left),
        literals(right)
    );
    assert_silent_return_under_each_selection(&source);
}

#[test]
fn unsigned_dot_product_groups_four_full_range_byte_products() {
    assert_silent_return_under_each_selection(
        r#"
use {hardware}/aarch64/aarch64.omg as neon;
use {hardware}/aarch64/dotprod.omg as neon_dotprod;


use {omega}/language/core/hardware/aarch64.omg as cpu;
use {hardware}/simd/simd.omg;
use {hardware}/simd/u32x4.omg;

machine dot_product(acc: @|neon|::Uint32x4, left: @|neon|::Uint8x16, right: @|neon|::Uint8x16) -> |neon|::Uint32x4 {
    let outcome: |neon|::Uint32x4 = match |cpu|::cpu_supports(|cpu|::Feature::DotProd) {
        true -> |neon_dotprod|::vdotq_u32(acc, left, right),
        false -> portable(acc, left, right)
    };
    outcome
    machine portable(acc: @|neon|::Uint32x4, left: @|neon|::Uint8x16, right: @|neon|::Uint8x16) -> |neon|::Uint32x4 {
        let initial: |simd|::Lanes<u32, 4> = |simd|::Lanes { values: acc.lanes };
        let result: |simd|::Lanes<u32, 4> = |u32x4|::dot_add_u8x16(@initial, @left.lanes, @right.lanes);
        |neon|::Uint32x4 { lanes: result.values }
    }
}

public machine main() crashes? Trap {
    let a: [u8; 16] = [255u8, 255u8, 255u8, 255u8, 255u8, 0u8, 128u8, 1u8, 1u8, 2u8, 3u8, 4u8, 7u8, 11u8, 13u8, 17u8];
    let b: [u8; 16] = [255u8, 255u8, 255u8, 255u8, 128u8, 255u8, 127u8, 254u8, 64u8, 63u8, 62u8, 61u8, 1u8, 1u8, 1u8, 1u8];
    let z: [u32; 4] = [0u32, 0u32, 0u32, 0u32];
    let left: |neon|::Uint8x16 = |neon|::vld1q_u8_array(@a);
    let right: |neon|::Uint8x16 = |neon|::vld1q_u8_array(@b);
    let zero: |neon|::Uint32x4 = |neon|::vld1q_u32_array(@z);
    let dots: |neon|::Uint32x4 = dot_product(@zero, @left, @right);
    mutable lanes: [u32; 4];
    |neon|::vst1q_u32_array(@mutable lanes, @dots);
    transition lanes[0u64] == 260100u32 && lanes[1u64] == 49150u32 && lanes[2u64] == 620u32 && lanes[3u64] == 48u32 {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#,
    );
}

#[test]
fn byte_table_lookup_clears_every_out_of_range_class() {
    assert_silent_return_under_each_selection(
        r#"
use {hardware}/simd/simd.omg as simd;
use {hardware}/simd/u8x16.omg as u8x16;

public machine main() crashes? Trap {
    let table: [u8; 16] = [3u8, 20u8, 37u8, 54u8, 71u8, 88u8, 105u8, 122u8, 139u8, 156u8, 173u8, 190u8, 207u8, 224u8, 241u8, 2u8];
    let indices: [u8; 16] = [0u8, 15u8, 16u8, 17u8, 31u8, 32u8, 63u8, 64u8, 127u8, 128u8, 129u8, 239u8, 240u8, 255u8, 9u8, 1u8];
    let values: |simd|::Lanes<u8, 16> = |u8x16|::load(@table);
    let selectors: |simd|::Lanes<u8, 16> = |u8x16|::load(@indices);
    let result: |simd|::Lanes<u8, 16> = |u8x16|::shuffle_bytes(@values, @selectors);
    mutable out: [u8; 16];
    |u8x16|::store(@mutable out, @result);
    transition out[0] == 3u8 && out[1] == 2u8 && out[2] == 0u8 && out[3] == 0u8 &&
               out[4] == 0u8 && out[5] == 0u8 && out[6] == 0u8 && out[7] == 0u8 &&
               out[8] == 0u8 && out[9] == 0u8 && out[10] == 0u8 && out[11] == 0u8 &&
               out[12] == 0u8 && out[13] == 0u8 && out[14] == 156u8 && out[15] == 20u8 {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#,
    );
}

#[test]
fn signed_width_changes_match_scalar_lanes() {
    let mut source = String::from(
        r#"
use {hardware}/simd/simd.omg as simd;
use {hardware}/simd/i16x8.omg as words;
use {hardware}/simd/i32x4.omg as dwords;

public machine main() crashes? Trap {
    let short: [i16; 4] = [-32768i16, -1i16, 0i16, 32767i16];
    let octets: [u8; 4] = [0u8, 127u8, 128u8, 255u8];
    let a: |simd|::Lanes<i32, 4> = |simd|::Lanes { values: [-2147483648i32, -3i32, 3i32, 2147483647i32] };
    let b: |simd|::Lanes<i32, 4> = |simd|::Lanes { values: [-32769i32, -32768i32, 32767i32, 32768i32] };
    let wide: |simd|::Lanes<i32, 4> = |dwords|::widen_i16x4(@short);
    let dup: |simd|::Lanes<i16, 8> = |words|::widen_dup_u8x4(@octets);
    let pair: |simd|::Lanes<i16, 8> = |dwords|::pack_pair_i16x8(@a, @b);
    let low: |simd|::Lanes<i32, 4> = |dwords|::widen_low_i16x8(@pair);
    let high: |simd|::Lanes<i32, 4> = |dwords|::widen_high_i16x8(@pair);
    let narrow: [i16; 4] = |dwords|::saturating_narrow_i16x4(@b);
    let bytes: |simd|::Lanes<u8, 16> = |words|::saturating_narrow_pair_u8x16(@pair, @dup);
"#,
    );
    let extreme_inputs = [i32::MIN, -3, 3, i32::MAX];
    let narrowing_inputs = [-32769i32, -32768, 32767, 32768];
    let clamp_to_signed_word = |lane_value: i32| lane_value.clamp(i16::MIN.into(), i16::MAX.into());
    let narrowed_pair: Vec<_> = extreme_inputs
        .into_iter()
        .chain(narrowing_inputs)
        .map(clamp_to_signed_word)
        .collect();
    let duplicated_lanes = [0, 127, 128, 255]
        .into_iter()
        .flat_map(|lane_value| [lane_value, lane_value])
        .collect::<Vec<_>>();
    let mut checks = Vec::new();
    let mut check_lanes = |name: &str, type_suffix: &str, lanes: &[i32]| {
        for (lane_index, value) in lanes.iter().enumerate() {
            checks.push(format!("{name}[{lane_index}] == {value}{type_suffix}"));
        }
    };
    check_lanes("wide.values", "i32", &[-32768, -1, 0, 32767]);
    check_lanes("dup.values", "i16", &duplicated_lanes);
    check_lanes("pair.values", "i16", &narrowed_pair);
    check_lanes("low.values", "i32", &narrowed_pair[..4]);
    check_lanes("high.values", "i32", &narrowed_pair[4..]);
    check_lanes("narrow", "i16", &narrowing_inputs.map(clamp_to_signed_word));
    let bytes: Vec<_> = narrowed_pair
        .iter()
        .chain(&duplicated_lanes)
        .map(|&lane_value| lane_value.clamp(0, 255))
        .collect();
    check_lanes("bytes.values", "u8", &bytes);
    for shift in [0, 1, 15, 31] {
        source.push_str(&format!("    let r{shift}: |simd|::Lanes<i32, 4> = |dwords|::rounding_shift_right_arithmetic::<{shift}u64>(@a);\n"));
        let rounded = extreme_inputs.map(|lane_value| {
            if shift == 0 {
                lane_value
            } else {
                ((i64::from(lane_value) + (1i64 << (shift - 1))) >> shift) as i32
            }
        });
        check_lanes(&format!("r{shift}.values"), "i32", &rounded);
        source.push_str(&format!(
            "    let n{shift}: [i16; 4] = |dwords|::saturating_narrow_i16x4(@r{shift});\n"
        ));
        check_lanes(
            &format!("n{shift}"),
            "i16",
            &rounded.map(clamp_to_signed_word),
        );
    }
    source.push_str(&format!("    transition {} {{ true -> done(), false -> wrong() }}\n    machine done() {{}}\n    machine wrong() crashes Trap {{ crash Trap; }}\n}}\n", checks.join(" && ")));
    assert_silent_return_under_each_selection(&source);
}

#[test]
fn u32x4_load_le_and_unpack_transpose_match_psi_and_native() {
    let row0: [u8; 16] = [
        0x01, 0x23, 0x45, 0x67, 0x89, 0xab, 0xcd, 0xef, 0xfe, 0xdc, 0xba, 0x98, 0x76, 0x54, 0x32,
        0x10,
    ];
    let row1: [u8; 16] = [
        0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99, 0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff,
        0x00,
    ];
    let row2: [u8; 16] = [
        0xde, 0xad, 0xbe, 0xef, 0xca, 0xfe, 0xba, 0xbe, 0x0b, 0xad, 0xf0, 0x0d, 0x12, 0x34, 0x56,
        0x78,
    ];
    let row3: [u8; 16] = [
        0xa0, 0xb1, 0xc2, 0xd3, 0xe4, 0xf5, 0x06, 0x17, 0x28, 0x39, 0x4a, 0x5b, 0x6c, 0x7d, 0x8e,
        0x9f,
    ];
    let rows = [row0, row1, row2, row3];
    let read_big_endian_word = |row_bytes: &[u8; 16], word_index: usize| -> u32 {
        u32::from_be_bytes([
            row_bytes[word_index * 4],
            row_bytes[word_index * 4 + 1],
            row_bytes[word_index * 4 + 2],
            row_bytes[word_index * 4 + 3],
        ])
    };
    let first_column: [u32; 4] = std::array::from_fn(|lane| read_big_endian_word(&rows[lane], 0));
    let second_column: [u32; 4] = std::array::from_fn(|lane| read_big_endian_word(&rows[lane], 1));
    let third_column: [u32; 4] = std::array::from_fn(|lane| read_big_endian_word(&rows[lane], 2));
    let fourth_column: [u32; 4] = std::array::from_fn(|lane| read_big_endian_word(&rows[lane], 3));

    let format_byte_array = |lanes: [u8; 16]| {
        format!(
            "[{}]",
            lanes
                .iter()
                .map(|byte| format!("{byte}u8"))
                .collect::<Vec<_>>()
                .join(", ")
        )
    };
    let format_word_checks = |name: &str, lanes: [u32; 4]| {
        format!(
            "{name}[0] == {}u32 && {name}[1] == {}u32 && {name}[2] == {}u32 && {name}[3] == {}u32",
            lanes[0], lanes[1], lanes[2], lanes[3]
        )
    };

    let source = format!(
        r#"
use {{hardware}}/simd/simd.omg as simd;
use {{hardware}}/simd/u32x4.omg as u32x4;

machine bswap_u32x4(x: @|simd|::Lanes<u32, 4>, mask: @|simd|::Lanes<u32, 4>) -> |simd|::Lanes<u32, 4> {{
    let hi16: |simd|::Lanes<u32, 4> = |u32x4|::shift_right::<16u64>(x);
    let lo16: |simd|::Lanes<u32, 4> = |u32x4|::shift_left::<16u64>(x);
    let s16: |simd|::Lanes<u32, 4> = |u32x4|::bit_or(@hi16, @lo16);
    let m_lo: |simd|::Lanes<u32, 4> = |u32x4|::bit_and(@s16, mask);
    let p_hi: |simd|::Lanes<u32, 4> = |u32x4|::shift_left::<8u64>(@m_lo);
    let s8: |simd|::Lanes<u32, 4> = |u32x4|::shift_right::<8u64>(@s16);
    let p_lo: |simd|::Lanes<u32, 4> = |u32x4|::bit_and(@s8, mask);
    |u32x4|::bit_or(@p_hi, @p_lo)
}}

public machine main() crashes? Trap {{
    let b0: [u8; 16] = {r0_lit};
    let b1: [u8; 16] = {r1_lit};
    let b2: [u8; 16] = {r2_lit};
    let b3: [u8; 16] = {r3_lit};
    let m_arr: [u32; 4] = [16711935u32, 16711935u32, 16711935u32, 16711935u32];
    let mask: |simd|::Lanes<u32, 4> = |u32x4|::load(@m_arr);

    let r0: |simd|::Lanes<u32, 4> = |u32x4|::from_le_bytes(@b0);
    let r1: |simd|::Lanes<u32, 4> = |u32x4|::from_le_bytes(@b1);
    let r2: |simd|::Lanes<u32, 4> = |u32x4|::from_le_bytes(@b2);
    let r3: |simd|::Lanes<u32, 4> = |u32x4|::from_le_bytes(@b3);

    let t0: |simd|::Lanes<u32, 4> = |u32x4|::unpack_low_u32(@r0, @r1);
    let t1: |simd|::Lanes<u32, 4> = |u32x4|::unpack_high_u32(@r0, @r1);
    let t2: |simd|::Lanes<u32, 4> = |u32x4|::unpack_low_u32(@r2, @r3);
    let t3: |simd|::Lanes<u32, 4> = |u32x4|::unpack_high_u32(@r2, @r3);

    let c0_le: |simd|::Lanes<u32, 4> = |u32x4|::unpack_low_u64(@t0, @t2);
    let c1_le: |simd|::Lanes<u32, 4> = |u32x4|::unpack_high_u64(@t0, @t2);
    let c2_le: |simd|::Lanes<u32, 4> = |u32x4|::unpack_low_u64(@t1, @t3);
    let c3_le: |simd|::Lanes<u32, 4> = |u32x4|::unpack_high_u64(@t1, @t3);

    let c0: |simd|::Lanes<u32, 4> = bswap_u32x4(@c0_le, @mask);
    let c1: |simd|::Lanes<u32, 4> = bswap_u32x4(@c1_le, @mask);
    let c2: |simd|::Lanes<u32, 4> = bswap_u32x4(@c2_le, @mask);
    let c3: |simd|::Lanes<u32, 4> = bswap_u32x4(@c3_le, @mask);

    mutable out0: [u32; 4];
    mutable out1: [u32; 4];
    mutable out2: [u32; 4];
    mutable out3: [u32; 4];
    |u32x4|::store(@mutable out0, @c0);
    |u32x4|::store(@mutable out1, @c1);
    |u32x4|::store(@mutable out2, @c2);
    |u32x4|::store(@mutable out3, @c3);

    transition {eq0} && {eq1} && {eq2} && {eq3} {{
        true -> done(),
        false -> wrong()
    }}
    machine done() {{}}
    machine wrong() crashes Trap {{ crash Trap; }}
}}
"#,
        r0_lit = format_byte_array(row0),
        r1_lit = format_byte_array(row1),
        r2_lit = format_byte_array(row2),
        r3_lit = format_byte_array(row3),
        eq0 = format_word_checks("out0", first_column),
        eq1 = format_word_checks("out1", second_column),
        eq2 = format_word_checks("out2", third_column),
        eq3 = format_word_checks("out3", fourth_column),
    );
    assert_silent_return_under_each_selection(&source);

    for selected in SELECTIONS {
        let scratch = selected_project_source(&source, selected);
        let build = scratch.path().join("build.omg");
        let base = fs::read_to_string(&build).unwrap();
        for target in ["linux_x86_64", "linux_arm64"] {
            let build_source = base
                .lines()
                .filter(|line| !line.contains("Build::bind(") || line.contains(target))
                .collect::<Vec<_>>()
                .join("\n");
            fs::write(&build, build_source).unwrap();
            let (output, report) =
                observations::run(&scratch, &["build", "--target", target], &["build.omg"]);
            assert!(
                output.status.success(),
                "{target} build ({selected:?}): {report}"
            );
        }
    }
}

#[test]
fn byte_or_matches_scalar_lanes() {
    assert_silent_return_under_each_selection(
        r#"
use {hardware}/simd/simd.omg as simd;
use {hardware}/simd/u8x16.omg as u8x16;

public machine main() crashes? Trap {
    let left: [u8; 16] = [3u8, 20u8, 37u8, 54u8, 71u8, 88u8, 105u8, 122u8, 139u8, 156u8, 173u8, 190u8, 207u8, 224u8, 241u8, 2u8];
    let right: [u8; 16] = [0u8, 15u8, 16u8, 17u8, 31u8, 32u8, 63u8, 64u8, 127u8, 128u8, 129u8, 239u8, 240u8, 255u8, 9u8, 1u8];
    let values: |simd|::Lanes<u8, 16> = |u8x16|::load(@left);
    let mask: |simd|::Lanes<u8, 16> = |u8x16|::load(@right);
    let result: |simd|::Lanes<u8, 16> = |u8x16|::bit_or(@values, @mask);
    mutable out: [u8; 16];
    |u8x16|::store(@mutable out, @result);
    transition out[0] == 3u8 && out[1] == 31u8 && out[2] == 53u8 && out[3] == 55u8 &&
               out[4] == 95u8 && out[5] == 120u8 && out[6] == 127u8 && out[7] == 122u8 &&
               out[8] == 255u8 && out[9] == 156u8 && out[10] == 173u8 && out[11] == 255u8 &&
               out[12] == 255u8 && out[13] == 255u8 && out[14] == 249u8 && out[15] == 3u8 {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#,
    );
}

#[test]
fn signed_word_absolute_difference_keeps_all_sixteen_bits() {
    let left: [i16; 8] = [i16::MIN, i16::MAX, i16::MIN, 0, i16::MIN, -1, 21, 8];
    let right: [i16; 8] = [i16::MAX, i16::MIN, 0, i16::MIN, -1, -1, -12, -7];
    // The library stores the unsigned distance in the bits of an i16 lane.
    let expected: [i16; 8] = std::array::from_fn(|lane_index| {
        i32::from(left[lane_index]).abs_diff(i32::from(right[lane_index])) as u16 as i16
    });
    let source = format!(
        r#"
use {{hardware}}/simd/i16x8.omg as words;
use {{hardware}}/simd/simd.omg as simd;

public machine main() crashes? Trap {{
    let a: [i16; 8] = {left};
    let b: [i16; 8] = {right};
    let l: |simd|::Lanes<i16, 8> = |words|::load(@a);
    let r: |simd|::Lanes<i16, 8> = |words|::load(@b);
    let distance: |simd|::Lanes<i16, 8> = |words|::abs_diff(@l, @r);
    mutable lanes: [i16; 8];
    |words|::store(@mutable lanes, @distance);
{checks}    transition ok {{
        true -> done(),
        false -> wrong()
    }}
    machine done() {{}}
    machine wrong() crashes Trap {{ crash Trap; }}
}}
"#,
        left = i16_array(&left),
        right = i16_array(&right),
        checks = i16_checks("ok", "lanes", &expected),
    );
    assert_silent_return_under_each_selection(&source);
}

#[test]
fn signed_word_products_keep_the_low_half() {
    let left: [i16; 8] = [i16::MIN, i16::MAX, i16::MIN, 30000, -30000, -1, 0, 513];
    let right: [i16; 8] = [-1, i16::MAX, 2, 3, 3, -1, i16::MIN, -257];
    let expected: [i16; 8] =
        std::array::from_fn(|lane_index| left[lane_index].wrapping_mul(right[lane_index]));
    let source = format!(
        r#"
use {{hardware}}/simd/i16x8.omg as words;
use {{hardware}}/simd/simd.omg as simd;

public machine main() crashes? Trap {{
    let a: [i16; 8] = {left};
    let b: [i16; 8] = {right};
    let l: |simd|::Lanes<i16, 8> = |words|::load(@a);
    let r: |simd|::Lanes<i16, 8> = |words|::load(@b);
    let product: |simd|::Lanes<i16, 8> = |words|::wrapping_mul(@l, @r);
    mutable lanes: [i16; 8];
    |words|::store(@mutable lanes, @product);
{checks}    transition ok {{
        true -> done(),
        false -> wrong()
    }}
    machine done() {{}}
    machine wrong() crashes Trap {{ crash Trap; }}
}}
"#,
        left = i16_array(&left),
        right = i16_array(&right),
        checks = i16_checks("ok", "lanes", &expected),
    );
    assert_silent_return_under_each_selection(&source);
}

#[test]
fn packed_f32x8_arithmetic_fma_splat_and_hsum_agree_across_engines_and_targets() {
    let left_lanes: [f32; 8] = [1.0, -2.0, 3.5, 4.0, -0.5, 6.0, 7.25, -8.0];
    let right_lanes: [f32; 8] = [2.0, 3.0, 4.0, -1.0, 8.0, 0.5, 4.0, -0.25];
    let addends: [f32; 8] = [0.25, 1.5, -2.0, 3.0, 4.5, -1.25, 0.5, 2.0];
    let broadcast_value: f32 = 1.75;

    let expected_sums: [f32; 8] =
        std::array::from_fn(|lane_index| left_lanes[lane_index] + right_lanes[lane_index]);
    let expected_differences: [f32; 8] =
        std::array::from_fn(|lane_index| left_lanes[lane_index] - right_lanes[lane_index]);
    let expected_products: [f32; 8] =
        std::array::from_fn(|lane_index| left_lanes[lane_index] * right_lanes[lane_index]);
    let expected_fused_results: [f32; 8] = std::array::from_fn(|lane_index| {
        left_lanes[lane_index].mul_add(right_lanes[lane_index], addends[lane_index])
    });
    let expected_horizontal_sum: f32 = {
        let half_sums = [
            left_lanes[0] + left_lanes[4],
            left_lanes[1] + left_lanes[5],
            left_lanes[2] + left_lanes[6],
            left_lanes[3] + left_lanes[7],
        ];
        (half_sums[0] + half_sums[1]) + (half_sums[2] + half_sums[3])
    };

    // Multi-iteration fma_f32x8 dot-product loop: 4 iterations accumulating into acc.
    let expected_loop_sum: f32 = {
        let mut accumulators = [0.0f32; 8];
        let mut current_left_lanes = left_lanes;
        let step = [0.5f32; 8];
        for _ in 0..4 {
            for lane_index in 0..8 {
                accumulators[lane_index] = current_left_lanes[lane_index]
                    .mul_add(right_lanes[lane_index], accumulators[lane_index]);
                current_left_lanes[lane_index] += step[lane_index];
            }
        }
        let half_sums = [
            accumulators[0] + accumulators[4],
            accumulators[1] + accumulators[5],
            accumulators[2] + accumulators[6],
            accumulators[3] + accumulators[7],
        ];
        (half_sums[0] + half_sums[1]) + (half_sums[2] + half_sums[3])
    };

    let format_float_array = |lanes: &[f32]| -> String {
        let body = lanes
            .iter()
            .map(|lane_value| format!("{lane_value:?}f32"))
            .collect::<Vec<_>>()
            .join(", ");
        format!("[{body}]")
    };

    let source = format!(
        r#"
asm machine compute_splat_f32x8(dst: @write [f32; 8], v0: @[f32; 1]) crashes? Trap {{
    splat_f32x8 $dst, v0;
    ret;
}}

asm machine compute_add_f32x8(dst: @write [f32; 8], v0: @[f32; 8], v1: @[f32; 8]) crashes? Trap {{
    add_f32x8 $dst, v0, v1;
    ret;
}}

asm machine compute_sub_f32x8(dst: @write [f32; 8], v0: @[f32; 8], v1: @[f32; 8]) crashes? Trap {{
    sub_f32x8 $dst, v0, v1;
    ret;
}}

asm machine compute_mul_f32x8(dst: @write [f32; 8], v0: @[f32; 8], v1: @[f32; 8]) crashes? Trap {{
    mul_f32x8 $dst, v0, v1;
    ret;
}}

asm machine compute_fma_f32x8(dst: @write [f32; 8], v0: @[f32; 8], v1: @[f32; 8], v2: @[f32; 8]) crashes? Trap {{
    fma_f32x8 $dst, v0, v1, v2;
    ret;
}}

asm machine compute_hsum_f32x8(dst: @write [f32; 1], v0: @[f32; 8]) crashes? Trap {{
    hsum_f32x8 $dst, v0;
    ret;
}}

public machine main() crashes? Trap terminates? {{
    let a: [f32; 8] = {a_lit};
    let b: [f32; 8] = {b_lit};
    let c: [f32; 8] = {c_lit};
    let s_in: [f32; 1] = [{splat_val:?}f32];
    let zero_in: [f32; 1] = [0.0f32];
    let half_in: [f32; 1] = [0.5f32];

    mutable v_splat: [f32; 8];
    mutable v_add: [f32; 8];
    mutable v_sub: [f32; 8];
    mutable v_mul: [f32; 8];
    mutable v_fma: [f32; 8];
    mutable v_hsum: [f32; 1];

    compute_splat_f32x8(@write v_splat, @s_in);
    compute_add_f32x8(@write v_add, @a, @b);
    compute_sub_f32x8(@write v_sub, @a, @b);
    compute_mul_f32x8(@write v_mul, @a, @b);
    compute_fma_f32x8(@write v_fma, @c, @a, @b);
    compute_hsum_f32x8(@write v_hsum, @a);

    mutable acc0: [f32; 8];
    mutable step: [f32; 8];
    let cur_a0: [f32; 8] = {a_lit};
    compute_splat_f32x8(@write acc0, @zero_in);
    compute_splat_f32x8(@write step, @half_in);

    let acc: [f32; 8] = dot_loop(acc0, cur_a0, b, step);

    mutable loop_hsum: [f32; 1];
    compute_hsum_f32x8(@write loop_hsum, @acc);

    let ok_splat: bool8 =
        v_splat[0] == {splat_val:?}f32 && v_splat[1] == {splat_val:?}f32 &&
        v_splat[2] == {splat_val:?}f32 && v_splat[3] == {splat_val:?}f32 &&
        v_splat[4] == {splat_val:?}f32 && v_splat[5] == {splat_val:?}f32 &&
        v_splat[6] == {splat_val:?}f32 && v_splat[7] == {splat_val:?}f32;
    let ok_add: bool8 =
        v_add[0] == {add0:?}f32 && v_add[1] == {add1:?}f32 &&
        v_add[2] == {add2:?}f32 && v_add[3] == {add3:?}f32 &&
        v_add[4] == {add4:?}f32 && v_add[5] == {add5:?}f32 &&
        v_add[6] == {add6:?}f32 && v_add[7] == {add7:?}f32;
    let ok_sub: bool8 =
        v_sub[0] == {sub0:?}f32 && v_sub[1] == {sub1:?}f32 &&
        v_sub[2] == {sub2:?}f32 && v_sub[3] == {sub3:?}f32 &&
        v_sub[4] == {sub4:?}f32 && v_sub[5] == {sub5:?}f32 &&
        v_sub[6] == {sub6:?}f32 && v_sub[7] == {sub7:?}f32;
    let ok_mul: bool8 =
        v_mul[0] == {mul0:?}f32 && v_mul[1] == {mul1:?}f32 &&
        v_mul[2] == {mul2:?}f32 && v_mul[3] == {mul3:?}f32 &&
        v_mul[4] == {mul4:?}f32 && v_mul[5] == {mul5:?}f32 &&
        v_mul[6] == {mul6:?}f32 && v_mul[7] == {mul7:?}f32;
    let ok_fma: bool8 =
        v_fma[0] == {fma0:?}f32 && v_fma[1] == {fma1:?}f32 &&
        v_fma[2] == {fma2:?}f32 && v_fma[3] == {fma3:?}f32 &&
        v_fma[4] == {fma4:?}f32 && v_fma[5] == {fma5:?}f32 &&
        v_fma[6] == {fma6:?}f32 && v_fma[7] == {fma7:?}f32;
    let ok_hsum: bool8 = v_hsum[0] == {exp_hsum:?}f32;
    let ok_loop: bool8 = loop_hsum[0] == {exp_loop_hsum:?}f32;

    transition ok_splat && ok_add && ok_sub && ok_mul && ok_fma && ok_hsum && ok_loop {{
        true -> done(),
        false -> wrong()
    }}
    machine done() {{}}
    machine wrong() crashes Trap {{ crash Trap; }}
}}

machine dot_loop(acc0: [f32; 8], cur_a0: [f32; 8], b: [f32; 8], step: [f32; 8]) -> [f32; 8] crashes? Trap terminates? {{
    transition {{ _ -> iter(0u64, acc0, cur_a0, b, step) }}
    machine iter(k: u64, acc_cur: [f32; 8], a_cur: [f32; 8], b_in: [f32; 8], step_in: [f32; 8]) -> [f32; 8]
    requires k <= 4u64
    crashes? Trap
    terminates?
    {{
        transition k < 4u64 {{
            true -> body(k, acc_cur, a_cur, b_in, step_in),
            false -> finish(acc_cur)
        }}
        machine body(k: u64, acc_cur: [f32; 8], a_cur: [f32; 8], b_in: [f32; 8], step_in: [f32; 8]) -> [f32; 8]
        requires k < 4u64
        crashes? Trap
        terminates?
        {{
            mutable next_acc: [f32; 8];
            mutable next_a: [f32; 8];
            compute_fma_f32x8(@write next_acc, @acc_cur, @a_cur, @b_in);
            compute_add_f32x8(@write next_a, @a_cur, @step_in);
            transition {{ _ -> iter(k + 1u64, next_acc, next_a, b_in, step_in) }}
        }}
        machine finish(acc_cur: [f32; 8]) -> [f32; 8] {{
            acc_cur
        }}
    }}
}}
"#,
        a_lit = format_float_array(&left_lanes),
        b_lit = format_float_array(&right_lanes),
        c_lit = format_float_array(&addends),
        splat_val = broadcast_value,
        add0 = expected_sums[0],
        add1 = expected_sums[1],
        add2 = expected_sums[2],
        add3 = expected_sums[3],
        add4 = expected_sums[4],
        add5 = expected_sums[5],
        add6 = expected_sums[6],
        add7 = expected_sums[7],
        sub0 = expected_differences[0],
        sub1 = expected_differences[1],
        sub2 = expected_differences[2],
        sub3 = expected_differences[3],
        sub4 = expected_differences[4],
        sub5 = expected_differences[5],
        sub6 = expected_differences[6],
        sub7 = expected_differences[7],
        mul0 = expected_products[0],
        mul1 = expected_products[1],
        mul2 = expected_products[2],
        mul3 = expected_products[3],
        mul4 = expected_products[4],
        mul5 = expected_products[5],
        mul6 = expected_products[6],
        mul7 = expected_products[7],
        fma0 = expected_fused_results[0],
        fma1 = expected_fused_results[1],
        fma2 = expected_fused_results[2],
        fma3 = expected_fused_results[3],
        fma4 = expected_fused_results[4],
        fma5 = expected_fused_results[5],
        fma6 = expected_fused_results[6],
        fma7 = expected_fused_results[7],
        exp_hsum = expected_horizontal_sum,
        exp_loop_hsum = expected_loop_sum,
    );

    assert_silent_return_under_each_selection(&source);

    for selected in SELECTIONS {
        let scratch = selected_project_source(&source, selected);
        let build = scratch.path().join("build.omg");
        let base = fs::read_to_string(&build).unwrap();
        for target in ["linux_x86_64", "linux_arm64"] {
            let build_source = base
                .lines()
                .filter(|line| !line.contains("Build::bind(") || line.contains(target))
                .collect::<Vec<_>>()
                .join("\n");
            fs::write(&build, build_source).unwrap();
            let (output, report) =
                observations::run(&scratch, &["build", "--target", target], &["build.omg"]);
            assert!(
                output.status.success(),
                "{target} build ({selected:?}): {report}"
            );
        }
    }
}

#[test]
fn packed_f32x8_vec256_promotion_loop_and_chain_pass_every_validator() {
    let left_lanes: [f32; 8] = [1.0, -2.5, 3.25, 4.0, -0.5, 6.0, 7.5, -8.0];
    let right_lanes: [f32; 8] = [0.25, 0.5, -1.0, 2.0, 1.5, -0.75, 0.5, 1.25];
    let gain: f32 = 1.5;
    let bias: f32 = 0.25;

    // Chain: splat(gain) -> mul(a, g) -> sub(m, splat(bias)) -> fma(s, b, g) -> hsum
    let expected_chain_result: f32 = {
        let mut result_lanes = [0.0f32; 8];
        for lane_index in 0..8 {
            let scaled_value = left_lanes[lane_index] * gain;
            let adjusted_value = scaled_value - bias;
            result_lanes[lane_index] = right_lanes[lane_index].mul_add(gain, adjusted_value);
        }
        let half_sums = [
            result_lanes[0] + result_lanes[4],
            result_lanes[1] + result_lanes[5],
            result_lanes[2] + result_lanes[6],
            result_lanes[3] + result_lanes[7],
        ];
        (half_sums[0] + half_sums[1]) + (half_sums[2] + half_sums[3])
    };

    // 16-iteration dual-accumulator fma_f32x8 loop.
    let expected_loop_result: f32 = {
        let mut product_accumulators = [0.0f32; 8];
        let mut step_accumulators = [0.0f32; 8];
        let mut current_left_lanes = left_lanes;
        let step = [0.125f32; 8];
        for _ in 0..16 {
            for lane_index in 0..8 {
                product_accumulators[lane_index] = current_left_lanes[lane_index]
                    .mul_add(right_lanes[lane_index], product_accumulators[lane_index]);
                step_accumulators[lane_index] = right_lanes[lane_index]
                    .mul_add(step[lane_index], step_accumulators[lane_index]);
                current_left_lanes[lane_index] += step[lane_index];
            }
        }
        let mut combined = [0.0f32; 8];
        for lane_index in 0..8 {
            combined[lane_index] = product_accumulators[lane_index] - step_accumulators[lane_index];
        }
        let half_sums = [
            combined[0] + combined[4],
            combined[1] + combined[5],
            combined[2] + combined[6],
            combined[3] + combined[7],
        ];
        (half_sums[0] + half_sums[1]) + (half_sums[2] + half_sums[3])
    };

    let format_float_array = |lanes: &[f32]| -> String {
        let body = lanes
            .iter()
            .map(|lane_value| format!("{lane_value:?}f32"))
            .collect::<Vec<_>>()
            .join(", ");
        format!("[{body}]")
    };

    let source = format!(
        r#"
asm machine compute_splat_f32x8(dst: @write [f32; 8], v0: @[f32; 1]) crashes? Trap {{
    splat_f32x8 $dst, v0;
    ret;
}}

asm machine compute_mul_f32x8(dst: @write [f32; 8], v0: @[f32; 8], v1: @[f32; 8]) crashes? Trap {{
    mul_f32x8 $dst, v0, v1;
    ret;
}}

asm machine compute_sub_f32x8(dst: @write [f32; 8], v0: @[f32; 8], v1: @[f32; 8]) crashes? Trap {{
    sub_f32x8 $dst, v0, v1;
    ret;
}}

asm machine compute_fma_f32x8(dst: @write [f32; 8], v0: @[f32; 8], v1: @[f32; 8], v2: @[f32; 8]) crashes? Trap {{
    fma_f32x8 $dst, v0, v1, v2;
    ret;
}}

asm machine compute_hsum_f32x8(dst: @write [f32; 1], v0: @[f32; 8]) crashes? Trap {{
    hsum_f32x8 $dst, v0;
    ret;
}}

asm machine compute_add_f32x8(dst: @write [f32; 8], v0: @[f32; 8], v1: @[f32; 8]) crashes? Trap {{
    add_f32x8 $dst, v0, v1;
    ret;
}}

public machine main() crashes? Trap terminates? {{
    let a: [f32; 8] = {a_lit};
    let b: [f32; 8] = {b_lit};
    let gain_in: [f32; 1] = [{gain:?}f32];
    let bias_in: [f32; 1] = [{bias:?}f32];
    let zero_in: [f32; 1] = [0.0f32];
    let step_in: [f32; 1] = [0.125f32];

    mutable g: [f32; 8];
    mutable bi: [f32; 8];
    mutable m: [f32; 8];
    mutable s: [f32; 8];
    mutable f: [f32; 8];
    mutable chain_hsum: [f32; 1];

    compute_splat_f32x8(@write g, @gain_in);
    compute_splat_f32x8(@write bi, @bias_in);
    compute_mul_f32x8(@write m, @a, @g);
    compute_sub_f32x8(@write s, @m, @bi);
    compute_fma_f32x8(@write f, @s, @b, @g);
    compute_hsum_f32x8(@write chain_hsum, @f);

    mutable z: [f32; 8];
    mutable step: [f32; 8];
    compute_splat_f32x8(@write z, @zero_in);
    compute_splat_f32x8(@write step, @step_in);

    let combined: [f32; 8] = dual_fma_loop(z, z, a, b, step);
    mutable loop_hsum: [f32; 1];
    compute_hsum_f32x8(@write loop_hsum, @combined);

    let ok_chain: bool8 = chain_hsum[0] == {exp_chain:?}f32;
    let ok_loop: bool8 = loop_hsum[0] == {exp_loop:?}f32;
    transition ok_chain && ok_loop {{
        true -> done(),
        false -> wrong()
    }}
    machine done() {{}}
    machine wrong() crashes Trap {{ crash Trap; }}
}}

machine dual_fma_loop(
    acc0_init: [f32; 8],
    acc1_init: [f32; 8],
    cur_init: [f32; 8],
    b: [f32; 8],
    step: [f32; 8]
) -> [f32; 8] crashes? Trap terminates? {{
    transition {{ _ -> iter(0u64, acc0_init, acc1_init, cur_init, b, step) }}
    machine iter(
        k: u64,
        acc0: [f32; 8],
        acc1: [f32; 8],
        cur: [f32; 8],
        b_in: [f32; 8],
        step_in: [f32; 8]
    ) -> [f32; 8]
    requires k <= 16u64
    crashes? Trap
    terminates?
    {{
        transition k < 16u64 {{
            true -> body(k, acc0, acc1, cur, b_in, step_in),
            false -> finish(acc0, acc1)
        }}
        machine body(
            k: u64,
            acc0: [f32; 8],
            acc1: [f32; 8],
            cur: [f32; 8],
            b_in: [f32; 8],
            step_in: [f32; 8]
        ) -> [f32; 8]
        requires k < 16u64
        crashes? Trap
        terminates?
        {{
            mutable next0: [f32; 8];
            mutable next1: [f32; 8];
            mutable next_cur: [f32; 8];
            compute_fma_f32x8(@write next0, @acc0, @cur, @b_in);
            compute_fma_f32x8(@write next1, @acc1, @b_in, @step_in);
            compute_add_f32x8(@write next_cur, @cur, @step_in);
            transition {{ _ -> iter(k + 1u64, next0, next1, next_cur, b_in, step_in) }}
        }}
        machine finish(acc0: [f32; 8], acc1: [f32; 8]) -> [f32; 8] crashes? Trap {{
            mutable out: [f32; 8];
            compute_sub_f32x8(@write out, @acc0, @acc1);
            out
        }}
    }}
}}
"#,
        a_lit = format_float_array(&left_lanes),
        b_lit = format_float_array(&right_lanes),
        gain = gain,
        bias = bias,
        exp_chain = expected_chain_result,
        exp_loop = expected_loop_result,
    );

    assert_silent_return_under_each_selection(&source);

    let scratch = selected_project_source(&source, &["SelectedPackedVectorPromotion"]);
    let (output, report) =
        observations::run(&scratch, &["build", "--every-validator"], &["build.omg"]);
    assert!(
        output.status.success(),
        "--every-validator build failed: {report}"
    );
}

#[test]
fn mask_u8x16_operations_match_psi_and_native() {
    let source = r#"
use {hardware}/simd/mask.omg as mask;
use {hardware}/simd/simd.omg as simd;
use {hardware}/simd/u8x16.omg as u8x16;

public machine main() crashes? Trap {
    let all_t: |mask|::Mask<u8, 16> = |mask|::splat_u8x16(true);
    let all_f: |mask|::Mask<u8, 16> = |mask|::splat_u8x16(false);
    let flags: [bool8; 16] = [
        true, false, true, false, false, true, false, false,
        true, true, false, false, false, false, false, true
    ];
    let m1: |mask|::Mask<u8, 16> = |mask|::from_bools_u8x16(@flags);
    // bits: 0, 2, 5, 8, 9, 15 => 1 + 4 + 32 + 256 + 512 + 32768 = 33573
    let bits1: u64 = |mask|::to_bitmask_u8x16(@m1);
    let m1_rt: |mask|::Mask<u8, 16> = |mask|::from_bitmask_u8x16(bits1);
    let m2: |mask|::Mask<u8, 16> = |mask|::from_bitmask_u8x16(255u64);
    let m_and: |mask|::Mask<u8, 16> = |mask|::and_u8x16(@m1_rt, @m2);
    let m_or: |mask|::Mask<u8, 16> = |mask|::or_u8x16(@m1_rt, @m2);
    let m_xor: |mask|::Mask<u8, 16> = |mask|::xor_u8x16(@m1_rt, @m2);
    let m_not: |mask|::Mask<u8, 16> = |mask|::not_u8x16(@m2);

    let raw_bytes: |simd|::Lanes<u8, 16> = |mask|::to_bytes_u8x16(@m1);
    let a: |simd|::Lanes<u8, 16> = |u8x16|::splat(170u8);
    let b: |simd|::Lanes<u8, 16> = |u8x16|::splat(85u8);
    let sel: |simd|::Lanes<u8, 16> = |mask|::select_u8x16(@m1, @a, @b);

    let ok: bool8 =
        |mask|::all_u8x16(@all_t)
        && |mask|::any_u8x16(@all_t)
        && !|mask|::all_u8x16(@all_f)
        && !|mask|::any_u8x16(@all_f)
        && |mask|::any_u8x16(@m1)
        && !|mask|::all_u8x16(@m1)
        && bits1 == 33573u64
        && |mask|::to_bitmask_u8x16(@m1_rt) == 33573u64
        && |mask|::to_bitmask_u8x16(@m_and) == 37u64
        && |mask|::to_bitmask_u8x16(@m_or) == 33791u64
        && |mask|::to_bitmask_u8x16(@m_xor) == 33754u64
        && |mask|::to_bitmask_u8x16(@m_not) == 65280u64
        && |mask|::test_u8x16(@m1, 0u64)
        && !|mask|::test_u8x16(@m1, 1u64)
        && |mask|::test_u8x16(@m1, 15u64)
        && raw_bytes.values[0] == 255u8
        && raw_bytes.values[1] == 0u8
        && raw_bytes.values[15] == 255u8
        && sel.values[0] == 170u8
        && sel.values[1] == 85u8
        && sel.values[5] == 170u8
        && sel.values[14] == 85u8
        && sel.values[15] == 170u8;

    transition ok {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_silent_return_under_each_selection(source);
}

#[test]
fn u8x16_portable_ops_comparisons_shifts_and_reductions_match_psi_and_native() {
    let source = r#"
use {hardware}/simd/mask.omg as mask;
use {hardware}/simd/simd.omg as simd;
use {hardware}/simd/u8x16.omg as u8x16;

public machine main() crashes? Trap {
    let buf: [u8; 20] = [
        9u8, 9u8,
        0u8, 127u8, 128u8, 255u8, 10u8, 20u8, 30u8, 40u8,
        50u8, 60u8, 70u8, 80u8, 90u8, 100u8, 110u8, 200u8,
        7u8, 7u8
    ];
    let left: |simd|::Lanes<u8, 16> = |u8x16|::from_slice(@buf[..], 2u64);
    let right_arr: [u8; 16] = [
        0u8, 128u8, 127u8, 254u8, 20u8, 10u8, 30u8, 39u8,
        51u8, 60u8, 69u8, 81u8, 90u8, 99u8, 111u8, 200u8
    ];
    let right: |simd|::Lanes<u8, 16> = |u8x16|::load(@right_arr);

    mutable dst: [u8; 20] = [
        1u8, 1u8, 1u8, 1u8, 1u8, 1u8, 1u8, 1u8, 1u8, 1u8,
        1u8, 1u8, 1u8, 1u8, 1u8, 1u8, 1u8, 1u8, 1u8, 1u8
    ];
    |u8x16|::store_slice(@mutable dst[..], 2u64, @left);

    let sub: |simd|::Lanes<u8, 16> = |u8x16|::wrapping_sub(@left, @right);
    let inv: |simd|::Lanes<u8, 16> = |u8x16|::bit_not(@left);
    let andn: |simd|::Lanes<u8, 16> = |u8x16|::bit_and_not(@left, @right);

    // Unsigned comparisons across 0, 127, 128, 255 boundary:
    // eq: lanes 0, 6, 9, 12, 15 => 1 + 64 + 512 + 4096 + 32768 = 37441
    // gt: lanes 2(128>127), 3(255>254), 5(20>10), 7(40>39), 10(70>69), 13(100>99)
    //     => 4 + 8 + 32 + 128 + 1024 + 8192 = 9388
    // lt: lanes 1(127<128), 4(10<20), 8(50<51), 11(80<81), 14(110<111)
    //     => 2 + 16 + 256 + 2048 + 16384 = 18706
    let m_eq: |mask|::Mask<u8, 16> = |u8x16|::cmp_eq(@left, @right);
    let m_ne: |mask|::Mask<u8, 16> = |u8x16|::cmp_ne(@left, @right);
    let m_gt: |mask|::Mask<u8, 16> = |u8x16|::cmp_gt(@left, @right);
    let m_lt: |mask|::Mask<u8, 16> = |u8x16|::cmp_lt(@left, @right);
    let m_ge: |mask|::Mask<u8, 16> = |u8x16|::cmp_ge(@left, @right);
    let m_le: |mask|::Mask<u8, 16> = |u8x16|::cmp_le(@left, @right);

    let mn: |simd|::Lanes<u8, 16> = |u8x16|::min(@left, @right);
    let mx: |simd|::Lanes<u8, 16> = |u8x16|::max(@left, @right);

    let seq_arr: [u8; 16] = [
        10u8, 11u8, 12u8, 13u8, 14u8, 15u8, 16u8, 17u8,
        18u8, 19u8, 20u8, 21u8, 22u8, 23u8, 24u8, 25u8
    ];
    let seq: |simd|::Lanes<u8, 16> = |u8x16|::load(@seq_arr);
    let shl3: |simd|::Lanes<u8, 16> = |u8x16|::shift_elements_left(@seq, 3u64);
    let shr3: |simd|::Lanes<u8, 16> = |u8x16|::shift_elements_right(@seq, 3u64);
    let shl16: |simd|::Lanes<u8, 16> = |u8x16|::shift_elements_left(@seq, 16u64);
    let rol2: |simd|::Lanes<u8, 16> = |u8x16|::rotate_elements_left(@seq, 2u64);
    let ror2: |simd|::Lanes<u8, 16> = |u8x16|::rotate_elements_right(@seq, 2u64);

    // seq sum = 16 * 35 / 2 = 280; 280 mod 256 = 24; xor of 8 adjacent even/odd pairs = 0
    let r_sum: u8 = |u8x16|::reduce_sum(@seq);
    let r_min: u8 = |u8x16|::reduce_min(@seq);
    let r_max: u8 = |u8x16|::reduce_max(@seq);
    let r_and: u8 = |u8x16|::reduce_and(@seq);
    let r_or: u8 = |u8x16|::reduce_or(@seq);
    let r_xor: u8 = |u8x16|::reduce_xor(@seq);

    let ok: bool8 =
        dst[0] == 1u8 && dst[1] == 1u8 && dst[2] == 0u8 && dst[5] == 255u8 && dst[17] == 200u8 && dst[18] == 1u8
        && sub.values[0] == 0u8 && sub.values[1] == 255u8 && sub.values[2] == 1u8 && sub.values[4] == 246u8
        && inv.values[0] == 255u8 && inv.values[1] == 128u8 && inv.values[3] == 0u8
        && andn.values[1] == 128u8 && andn.values[2] == 127u8
        && |mask|::to_bitmask_u8x16(@m_eq) == 37441u64
        && |mask|::to_bitmask_u8x16(@m_ne) == 28094u64
        && |mask|::to_bitmask_u8x16(@m_gt) == 9388u64
        && |mask|::to_bitmask_u8x16(@m_lt) == 18706u64
        && |mask|::to_bitmask_u8x16(@m_ge) == 46829u64
        && |mask|::to_bitmask_u8x16(@m_le) == 56147u64
        && mn.values[1] == 127u8 && mn.values[2] == 127u8 && mn.values[3] == 254u8
        && mx.values[1] == 128u8 && mx.values[2] == 128u8 && mx.values[3] == 255u8
        && shl3.values[0] == 13u8 && shl3.values[12] == 25u8 && shl3.values[13] == 0u8 && shl3.values[15] == 0u8
        && shr3.values[0] == 0u8 && shr3.values[2] == 0u8 && shr3.values[3] == 10u8 && shr3.values[15] == 22u8
        && shl16.values[0] == 0u8 && shl16.values[15] == 0u8
        && rol2.values[0] == 12u8 && rol2.values[14] == 10u8 && rol2.values[15] == 11u8
        && ror2.values[0] == 24u8 && ror2.values[1] == 25u8 && ror2.values[2] == 10u8
        && r_sum == 24u8
        && r_min == 10u8
        && r_max == 25u8
        && r_and == 0u8
        && r_or == 31u8
        && r_xor == 0u8;

    transition ok {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_silent_return_under_each_selection(source);

    for selected in SELECTIONS {
        let scratch = selected_project_source(source, selected);
        let build = scratch.path().join("build.omg");
        let base = fs::read_to_string(&build).unwrap();
        for target in ["linux_x86_64", "linux_arm64"] {
            let build_source = base
                .lines()
                .filter(|line| !line.contains("Build::bind(") || line.contains(target))
                .collect::<Vec<_>>()
                .join("\n");
            fs::write(&build, build_source).unwrap();
            let (output, report) =
                observations::run(&scratch, &["build", "--target", target], &["build.omg"]);
            assert!(
                output.status.success(),
                "{target} build ({selected:?}): {report}"
            );
        }
    }
}

#[test]
fn u8x16_from_slice_refuses_out_of_bounds_offset() {
    let source = r#"
use {hardware}/simd/simd.omg as simd;
use {hardware}/simd/u8x16.omg as u8x16;

public machine main() {
    let buf: [u8; 16] = [
        0u8, 1u8, 2u8, 3u8, 4u8, 5u8, 6u8, 7u8,
        8u8, 9u8, 10u8, 11u8, 12u8, 13u8, 14u8, 15u8
    ];
    let _bad: |simd|::Lanes<u8, 16> = |u8x16|::from_slice(@buf[..], 1u64);
}
"#;
    let scratch = project_source(source);
    let (output, report) = observations::run(&scratch, &["build"], &["build.omg"]);
    assert!(
        !output.status.success(),
        "out-of-bounds u8x16::from_slice must be refused, but succeeded:\n{report}"
    );
    assert!(
        !report.contains("not a byte view"),
        "expected bounds contract refusal, not view-borrowing error:\n{report}"
    );
}

#[test]
fn i8x16_and_u16x8_portable_ops_match_psi_and_native() {
    let source = r#"
use {hardware}/simd/i8x16.omg as i8x16;
use {hardware}/simd/mask.omg as mask;
use {hardware}/simd/simd.omg as simd;
use {hardware}/simd/u16x8.omg as u16x8;

public machine main() crashes? Trap {
    let a8_arr: [i8; 16] = [
        -128i8, -10i8, 0i8, 127i8, -1i8, 5i8, 10i8, -20i8,
        1i8, 2i8, 3i8, 4i8, 5i8, 6i8, 7i8, 8i8
    ];
    let b8_arr: [i8; 16] = [
        127i8, -20i8, 0i8, -128i8, 1i8, 5i8, -10i8, 20i8,
        2i8, 1i8, 3i8, 5i8, 4i8, 6i8, 8i8, 7i8
    ];
    let a8: |simd|::Lanes<i8, 16> = |i8x16|::load(@a8_arr);
    let b8: |simd|::Lanes<i8, 16> = |i8x16|::load(@b8_arr);
    let sum8: |simd|::Lanes<i8, 16> = |i8x16|::wrapping_add(@a8, @b8);
    let abs8: |simd|::Lanes<i8, 16> = |i8x16|::wrapping_abs(@a8);
    let gt8: |mask|::Mask<u8, 16> = |i8x16|::cmp_gt(@a8, @b8);
    let mn8: |simd|::Lanes<i8, 16> = |i8x16|::min(@a8, @b8);
    let shl8: |simd|::Lanes<i8, 16> = |i8x16|::shift_elements_left(@a8, 2u64);

    // gt8 signed true lanes: 1(-10>-20), 3(127>-128), 6(10>-10), 9(2>1), 12(5>4), 15(8>7)
    // => 2 + 8 + 64 + 512 + 4096 + 32768 = 37450
    let bytes16: [u8; 16] = [
        0x34u8, 0x12u8, 0x78u8, 0x56u8, 0x01u8, 0x00u8, 0xFFu8, 0xFFu8,
        0x0Au8, 0x00u8, 0x14u8, 0x00u8, 0x1Eu8, 0x00u8, 0x28u8, 0x00u8
    ];
    let a16: |simd|::Lanes<u16, 8> = |u16x8|::from_le_bytes(@bytes16[..], 0u64);
    let sw16: |simd|::Lanes<u16, 8> = |u16x8|::swap_bytes(@a16);
    let one16: |simd|::Lanes<u16, 8> = |u16x8|::splat(1u16);
    let sum16: |simd|::Lanes<u16, 8> = |u16x8|::wrapping_add(@a16, @one16);
    let gt16: |mask|::Mask<u16, 8> = |u16x8|::cmp_gt(@a16, @one16);
    let rol16: |simd|::Lanes<u16, 8> = |u16x8|::rotate_elements_left(@a16, 1u64);
    let shr16: |simd|::Lanes<u16, 8> = |u16x8|::shift_elements_right(@a16, 2u64);

    // a16 = [0x1234, 0x5678, 1, 65535, 10, 20, 30, 40] -> > 1 on all except lane 2 => 255 - 4 = 251
    let ok: bool8 =
        sum8.values[0] == -1i8 && sum8.values[3] == -1i8
        && abs8.values[0] == -128i8 && abs8.values[1] == 10i8 && abs8.values[7] == 20i8
        && |mask|::to_bitmask_u8x16(@gt8) == 37450u64
        && mn8.values[0] == -128i8 && mn8.values[1] == -20i8
        && shl8.values[0] == 0i8 && shl8.values[1] == 127i8 && shl8.values[14] == 0i8 && shl8.values[15] == 0i8
        && |i8x16|::reduce_min(@a8) == -128i8
        && |i8x16|::reduce_max(@a8) == 127i8
        && a16.values[0] == 0x1234u16 && a16.values[1] == 0x5678u16 && a16.values[3] == 65535u16
        && sw16.values[0] == 0x3412u16 && sw16.values[1] == 0x7856u16
        && sum16.values[3] == 0u16 && sum16.values[4] == 11u16
        && |mask|::to_bitmask_u16x8(@gt16) == 251u64
        && |mask|::any_u16x8(@gt16) && !|mask|::all_u16x8(@gt16)
        && rol16.values[0] == 0x5678u16 && rol16.values[7] == 0x1234u16
        && shr16.values[0] == 0u16 && shr16.values[1] == 0u16 && shr16.values[2] == 0x1234u16
        && |u16x8|::reduce_min(@a16) == 1u16
        && |u16x8|::reduce_max(@a16) == 65535u16;

    transition ok {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_silent_return_under_each_selection(source);
}

#[test]
fn i32x4_u32x4_u64x2_i64x2_and_float_portable_ops_match_psi_and_native() {
    let source = r#"
use {hardware}/simd/f32x4.omg as f32x4;
use {hardware}/simd/f64x2.omg as f64x2;
use {hardware}/simd/i32x4.omg as i32x4;
use {hardware}/simd/i64x2.omg as i64x2;
use {hardware}/simd/mask.omg as mask;
use {hardware}/simd/simd.omg as simd;
use {hardware}/simd/u32x4.omg as u32x4;
use {hardware}/simd/u64x2.omg as u64x2;

public machine main() crashes? Trap {
    // u32x4 & i32x4: swap_bytes, comparisons, shifts, select
    let bytes32: [u8; 16] = [
        0x78u8, 0x56u8, 0x34u8, 0x12u8,
        0x01u8, 0x00u8, 0x00u8, 0x00u8,
        0xFFu8, 0xFFu8, 0xFFu8, 0xFFu8,
        0x0Au8, 0x00u8, 0x00u8, 0x00u8
    ];
    let u32v: |simd|::Lanes<u32, 4> = |u32x4|::from_slice_le(@bytes32[..], 0u64);
    let u32_sw: |simd|::Lanes<u32, 4> = |u32x4|::swap_bytes(@u32v);
    let u32_sub: |simd|::Lanes<u32, 4> = |u32x4|::wrapping_sub(@u32v, @|u32x4|::splat(2u32));
    let u32_gt: |mask|::Mask<u32, 4> = |u32x4|::cmp_gt(@u32v, @|u32x4|::splat(5u32));
    // lanes > 5: 0, 2, 3 => 1 + 4 + 8 = 13

    let i32a_arr: [i32; 4] = [-10i32, 5i32, -3i32, 20i32];
    let i32b_arr: [i32; 4] = [2i32, -5i32, -3i32, 10i32];
    let i32a: |simd|::Lanes<i32, 4> = |i32x4|::load(@i32a_arr);
    let i32b: |simd|::Lanes<i32, 4> = |i32x4|::load(@i32b_arr);
    let i32_abs: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_abs(@i32a);
    let i32_ge: |mask|::Mask<u32, 4> = |i32x4|::cmp_ge(@i32a, @i32b);
    // >= on lanes 1, 2, 3 => 2 + 4 + 8 = 14

    // u64x2 & i64x2
    let u64_arr: [u64; 2] = [0x0102030405060708u64, 100u64];
    let u64v: |simd|::Lanes<u64, 2> = |u64x2|::load(@u64_arr);
    let u64_sw: |simd|::Lanes<u64, 2> = |u64x2|::swap_bytes(@u64v);
    let u64_bytes: |simd|::Lanes<u8, 16> = |u64x2|::to_le_bytes(@u64v);
    let u64_rt: |simd|::Lanes<u64, 2> = |u64x2|::from_le_bytes(@u64_bytes.values[..], 0u64);
    let i64_arr: [i64; 2] = [-50i64, 25i64];
    let i64v: |simd|::Lanes<i64, 2> = |i64x2|::load(@i64_arr);
    let i64_abs: |simd|::Lanes<i64, 2> = |i64x2|::wrapping_abs(@i64v);

    // f32x4 Squalr-style tolerance scan: |cur - target| <= tol
    let cur32_arr: [f32; 4] = [10.0f32, 10.5f32, 9.75f32, 12.0f32];
    let cur32: |simd|::Lanes<f32, 4> = |f32x4|::load(@cur32_arr);
    let tgt32: |simd|::Lanes<f32, 4> = |f32x4|::splat(10.0f32);
    let tol32: |simd|::Lanes<f32, 4> = |f32x4|::splat(0.5f32);
    let diff32: |simd|::Lanes<f32, 4> = |f32x4|::sub(@cur32, @tgt32);
    let adiff32: |simd|::Lanes<f32, 4> = |f32x4|::abs(@diff32);
    let within32: |mask|::Mask<u32, 4> = |f32x4|::cmp_le(@adiff32, @tol32);
    // lanes 0, 1, 2 match => bitmask = 7
    let f32_bytes: |simd|::Lanes<u8, 16> = |f32x4|::to_le_bytes(@cur32);
    let f32_rt: |simd|::Lanes<f32, 4> = |f32x4|::from_le_bytes(@f32_bytes.values[..], 0u64);

    // f64x2 arithmetic, abs, cmp_le, bitcast round-trip
    let cur64_arr: [f64; 2] = [-4.0f64, 9.0f64];
    let cur64: |simd|::Lanes<f64, 2> = |f64x2|::load(@cur64_arr);
    let abs64: |simd|::Lanes<f64, 2> = |f64x2|::abs(@cur64);
    let half64: |simd|::Lanes<f64, 2> = |f64x2|::div(@abs64, @|f64x2|::splat(2.0f64));
    let m64: |mask|::Mask<u64, 2> = |f64x2|::cmp_gt(@half64, @|f64x2|::splat(3.0f64));
    // half64 = [2.0, 4.5] -> > 3.0 on lane 1 only => bitmask = 2

    let ok: bool8 =
        u32v.values[0] == 0x12345678u32
        && u32_sw.values[0] == 0x78563412u32
        && u32_sub.values[1] == 4294967295u32
        && |mask|::to_bitmask_u32x4(@u32_gt) == 13u64
        && i32_abs.values[0] == 10i32 && i32_abs.values[2] == 3i32
        && |mask|::to_bitmask_u32x4(@i32_ge) == 14u64
        && |i32x4|::reduce_sum(@i32a) == 12i32
        && u64_sw.values[0] == 0x0807060504030201u64
        && u64_rt.values[0] == 0x0102030405060708u64 && u64_rt.values[1] == 100u64
        && i64_abs.values[0] == 50i64 && i64_abs.values[1] == 25i64
        && |mask|::to_bitmask_u32x4(@within32) == 7u64
        && f32_rt.values[1] == 10.5f32 && f32_rt.values[2] == 9.75f32
        && |f32x4|::reduce_sum(@cur32) == 42.25f32
        && half64.values[0] == 2.0f64 && half64.values[1] == 4.5f64
        && |mask|::to_bitmask_u64x2(@m64) == 2u64
        && |f64x2|::reduce_sum(@half64) == 6.5f64;

    transition ok {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_silent_return_under_each_selection(source);

    for selected in SELECTIONS {
        let scratch = selected_project_source(source, selected);
        let build = scratch.path().join("build.omg");
        let base = fs::read_to_string(&build).unwrap();
        for target in ["linux_x86_64", "linux_arm64"] {
            let build_source = base
                .lines()
                .filter(|line| !line.contains("Build::bind(") || line.contains(target))
                .collect::<Vec<_>>()
                .join("\n");
            fs::write(&build, build_source).unwrap();
            let (output, report) =
                observations::run(&scratch, &["build", "--target", target], &["build.omg"]);
            assert!(
                output.status.success(),
                "{target} build ({selected:?}): {report}"
            );
        }
    }
}

#[test]
fn deinterleave3_and_interleave3_preserve_all_three_channels_and_pointer_registers() {
    let source = r#"
asm machine separate(dst: @write [u8; 48], src: @[u8; 48]) {
    vdeinterleave3_u8x16 $dst, src;
    ret;
}
asm machine combine(dst: @write [u8; 48], src: @[u8; 48]) {
    vinterleave3_u8x16 $dst, src;
    ret;
}
public machine main() crashes? Trap {
    let rgb_in: [u8; 48] = [
        1u8, 2u8, 3u8, 4u8, 5u8, 6u8, 7u8, 8u8, 9u8, 10u8, 11u8, 12u8,
        13u8, 14u8, 15u8, 16u8, 17u8, 18u8, 19u8, 20u8, 21u8, 22u8, 23u8, 24u8,
        25u8, 26u8, 27u8, 28u8, 29u8, 30u8, 31u8, 32u8, 33u8, 34u8, 35u8, 36u8,
        37u8, 38u8, 39u8, 40u8, 41u8, 42u8, 43u8, 44u8, 45u8, 46u8, 47u8, 48u8
    ];
    mutable planar: [u8; 48];
    separate(@write planar, @rgb_in);
    mutable round_trip: [u8; 48];
    combine(@write round_trip, @planar);

    // Channel 0 = 1, 4, ..., 46; Channel 1 = 2, 5, ..., 47; Channel 2 = 3, 6, ..., 48.
    // Check middle-slice elements (indices 5..10 of channel 2 = planar[37..42]) and
    // full round-trip agreement across unpromoted and vector-promoted lowering.
    let ok: bool8 =
        planar[0] == 1u8 && planar[5] == 16u8 && planar[10] == 31u8 && planar[15] == 46u8
        && planar[16] == 2u8 && planar[21] == 17u8 && planar[26] == 32u8 && planar[31] == 47u8
        && planar[32] == 3u8 && planar[33] == 6u8 && planar[36] == 15u8
        && planar[37] == 18u8 && planar[41] == 30u8 && planar[42] == 33u8 && planar[47] == 48u8
        && round_trip[0] == 1u8 && round_trip[1] == 2u8 && round_trip[2] == 3u8
        && round_trip[23] == 24u8 && round_trip[45] == 46u8 && round_trip[47] == 48u8;

    transition ok {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_silent_return_under_each_selection(source);
}

#[test]
fn vector_promotion_flushes_pending_slot_before_cross_block_scalar_read() {
    let source = r#"
use {omega}/language/core/float/float.omg as flt;

asm machine perform_vload_le_u32x4(dst: @write [u32; 4], bytes: @[u8; 16]) {
    vload_le_u32x4 $dst, $bytes;
    ret;
}
machine load_u32x4(bytes: @[u8; 16]) -> [u32; 4] {
    mutable out: [u32; 4];
    perform_vload_le_u32x4(@write out, bytes);
    out
}

machine cast_bytes_to_f32x4(bytes: @[u8; 16]) -> [f32; 4] {
    let u: [u32; 4] = load_u32x4(bytes);
    [
        |flt|::from_bits(u[0]),
        |flt|::from_bits(u[1]),
        |flt|::from_bits(u[2]),
        |flt|::from_bits(u[3])
    ]
}

public machine main() crashes? Trap {
    let b0: u32 = |flt|::to_bits(3.125f32);
    let b1: u32 = |flt|::to_bits(4.25f32);
    let b2: u32 = |flt|::to_bits(6.5f32);
    let b3: u32 = |flt|::to_bits(9.0f32);
    let raw: [u8; 16] = [
        (b0 & 255u32) as u8, ((b0 >> 8u32) & 255u32) as u8, ((b0 >> 16u32) & 255u32) as u8, (b0 >> 24u32) as u8,
        (b1 & 255u32) as u8, ((b1 >> 8u32) & 255u32) as u8, ((b1 >> 16u32) & 255u32) as u8, (b1 >> 24u32) as u8,
        (b2 & 255u32) as u8, ((b2 >> 8u32) & 255u32) as u8, ((b2 >> 16u32) & 255u32) as u8, (b2 >> 24u32) as u8,
        (b3 & 255u32) as u8, ((b3 >> 8u32) & 255u32) as u8, ((b3 >> 16u32) & 255u32) as u8, (b3 >> 24u32) as u8
    ];
    let lanes: [f32; 4] = cast_bytes_to_f32x4(@raw);
    let ok: bool8 =
        lanes[0] == 3.125f32
        && lanes[1] == 4.25f32
        && lanes[2] == 6.5f32
        && lanes[3] == 9.0f32;

    transition ok {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_silent_return_under_each_selection(source);
}

#[test]
fn arch_x86_64_safe_intrinsics_match_psi_and_native() {
    let source = r#"
use {omega}/language/core/float/float.omg as flt;
use {hardware}/x86_64/avx.omg as x86_avx;
use {hardware}/x86_64/fma.omg as x86_fma;
use {hardware}/x86_64/sse2.omg as x86_sse2;
use {hardware}/x86_64/sse4_1.omg as x86_sse4_1;
use {hardware}/x86_64/ssse3.omg as x86_ssse3;
use {hardware}/x86_64/x86_64.omg as x86;

use {omega}/language/core/hardware/x86_64.omg as cpu;

public machine main() crashes? Trap {
    match |cpu|::cpu_supports(|cpu|::Feature::Avx) &&
        |cpu|::cpu_supports(|cpu|::Feature::Avx2) &&
        |cpu|::cpu_supports(|cpu|::Feature::Fma) &&
        |cpu|::cpu_supports(|cpu|::Feature::Ssse3) &&
        |cpu|::cpu_supports(|cpu|::Feature::Sse4_1) {
        true -> exercise(),
        false -> unavailable()
    };
    machine unavailable() {}
}

machine exercise()
    requires |cpu|::cpu_supports(|cpu|::Feature::Avx) &&
        |cpu|::cpu_supports(|cpu|::Feature::Avx2) &&
        |cpu|::cpu_supports(|cpu|::Feature::Fma) &&
        |cpu|::cpu_supports(|cpu|::Feature::Ssse3) &&
        |cpu|::cpu_supports(|cpu|::Feature::Sse4_1)
    crashes? Trap
{
    let raw: [u8; 20] = [
        0u8, 0u8,
        10u8, 20u8, 30u8, 40u8, 50u8, 60u8, 70u8, 80u8,
        90u8, 100u8, 110u8, 120u8, 130u8, 140u8, 150u8, 160u8,
        0u8, 0u8
    ];
    let v: |x86|::M128i = |x86|::mm_loadu_si128(@raw[..], 2u64);
    let ones: |x86|::M128i = |x86|::mm_set1_epi8(1i8);
    let sum8: |x86|::M128i = |x86_sse2|::mm_add_epi8(@v, @ones);
    let zero: |x86|::M128i = |x86|::mm_setzero_si128();
    let tz_true: bool8 = |x86_sse2|::mm_testz_si128(@v, @zero);
    let tz_false: bool8 = |x86_sse2|::mm_testz_si128(@v, @v);

    // mm_cmplt_epi8(v, ones): signed bytes < 1 => lanes 12..15 (130..160 as i8 are negative)
    // bits 12..15 => 4096 + 8192 + 16384 + 32768 = 61440
    let lt8: |x86|::M128i = |x86_sse2|::mm_cmplt_epi8(@v, @ones);
    let lt8_mask: u32 = |x86_sse2|::mm_movemask_epi8(@lt8);

    // Reverse first 4 bytes via mm_shuffle_epi8 (0x80 zeros lanes 4..15)
    let shuf_idx: |x86|::M128i = |x86|::M128i {
        bytes: [
            3u8, 2u8, 1u8, 0u8, 128u8, 128u8, 128u8, 128u8,
            128u8, 128u8, 128u8, 128u8, 128u8, 128u8, 128u8, 128u8
        ]
    };
    let shuf: |x86|::M128i = |x86_ssse3|::mm_shuffle_epi8(@v, @shuf_idx);

    let i32a: |x86|::M128i = |x86|::mm_setr_epi32(2i32, -4i32, 6i32, 8i32);
    let i32b: |x86|::M128i = |x86|::mm_set1_epi32(3i32);
    let prod32: |x86|::M128i = |x86_sse4_1|::mm_mullo_epi32(@i32a, @i32b);
    let shifted32: |x86|::M128i = |x86_sse2|::mm_srai_epi32::<1>(@prod32);

    // Float 128-bit FMA + cast round-trip
    let fa: |x86|::M128 = |x86|::mm_setr_ps(1.5f32, 2.0f32, 3.0f32, 4.0f32);
    let fb: |x86|::M128 = |x86|::mm_set1_ps(2.0f32);
    let fc: |x86|::M128 = |x86|::mm_set_ps(1.0f32, 0.5f32, 0.25f32, 0.125f32);
    let fma4: |x86|::M128 = |x86_fma|::mm_fmadd_ps(@fa, @fb, @fc);
    let f_bits: |x86|::M128i = |x86|::mm_castps_si128(@fma4);
    let f_rt: |x86|::M128 = |x86|::mm_castsi128_ps(@f_bits);

    // AVX 256-bit splat + FMA + hsum: (2.0 * 3.0 + 1.0) * 8 = 56.0
    let y_a: |x86|::M256 = |x86_avx|::mm256_set1_ps(2.0f32);
    let y_b: |x86|::M256 = |x86_avx|::mm256_set1_ps(3.0f32);
    let y_c: |x86|::M256 = |x86_avx|::mm256_set1_ps(1.0f32);
    let y_fma: |x86|::M256 = |x86_fma|::mm256_fmadd_ps(@y_a, @y_b, @y_c);
    let y_sum: f32 = |x86_avx|::mm256_hsum_ps(@y_fma);

    let ok: bool8 =
        sum8.bytes[0] == 11u8 && sum8.bytes[15] == 161u8
        && tz_true && !tz_false
        && lt8_mask == 61440u32
        && shuf.bytes[0] == 40u8 && shuf.bytes[3] == 10u8 && shuf.bytes[4] == 0u8
        && shifted32.bytes[0] == 3u8
        && |flt|::to_bits(f_rt.lanes[0]) == |flt|::to_bits(3.125f32)
        && |flt|::to_bits(f_rt.lanes[1]) == |flt|::to_bits(4.25f32)
        && |flt|::to_bits(f_rt.lanes[2]) == |flt|::to_bits(6.5f32)
        && |flt|::to_bits(f_rt.lanes[3]) == |flt|::to_bits(9.0f32)
        && |flt|::to_bits(y_sum) == |flt|::to_bits(56.0f32);

    transition ok {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_silent_return_under_each_selection(source);

    for selected in SELECTIONS {
        let scratch = selected_project_source(source, selected);
        let build = scratch.path().join("build.omg");
        let base = fs::read_to_string(&build).unwrap();
        for target in ["linux_x86_64", "linux_arm64"] {
            let build_source = base
                .lines()
                .filter(|line| !line.contains("Build::bind(") || line.contains(target))
                .collect::<Vec<_>>()
                .join("\n");
            fs::write(&build, build_source).unwrap();
            let (output, report) =
                observations::run(&scratch, &["build", "--target", target], &["build.omg"]);
            assert!(
                output.status.success(),
                "{target} build ({selected:?}): {report}"
            );
        }
    }
}

#[test]
fn arch_x86_64_loadu_si128_rejects_out_of_bounds_slice_at_compile_time() {
    let source = r#"
use {hardware}/x86_64/x86_64.omg as x86;

public machine main() {
    let raw: [u8; 16] = [
        0u8, 1u8, 2u8, 3u8, 4u8, 5u8, 6u8, 7u8,
        8u8, 9u8, 10u8, 11u8, 12u8, 13u8, 14u8, 15u8
    ];
    let _v: |x86|::M128i = |x86|::mm_loadu_si128(@raw[..], 1u64);
}
"#;
    let scratch = project_source(source);
    let (output, report) = observations::run(&scratch, &["--check"], &["build.omg"]);
    assert!(
        !output.status.success(),
        "out-of-bounds mm_loadu_si128 must be refused at compile time:\n{report}"
    );
}

#[test]
fn arch_aarch64_safe_intrinsics_match_psi_and_native() {
    let source = r#"
use {hardware}/aarch64/aarch64.omg as arm;
use {hardware}/aarch64/dotprod.omg as arm_dotprod;
use {hardware}/aarch64/neon.omg as arm_neon;

use {omega}/language/core/hardware/aarch64.omg as cpu;
use {hardware}/simd/simd.omg;
use {hardware}/simd/u32x4.omg;

machine dot_product(acc: @|arm|::Uint32x4, left: @|arm|::Uint8x16, right: @|arm|::Uint8x16) -> |arm|::Uint32x4 {
    let outcome: |arm|::Uint32x4 = match |cpu|::cpu_supports(|cpu|::Feature::DotProd) {
        true -> |arm_dotprod|::vdotq_u32(acc, left, right),
        false -> portable(acc, left, right)
    };
    outcome
    machine portable(acc: @|arm|::Uint32x4, left: @|arm|::Uint8x16, right: @|arm|::Uint8x16) -> |arm|::Uint32x4 {
        let initial: |simd|::Lanes<u32, 4> = |simd|::Lanes { values: acc.lanes };
        let result: |simd|::Lanes<u32, 4> = |u32x4|::dot_add_u8x16(@initial, @left.lanes, @right.lanes);
        |arm|::Uint32x4 { lanes: result.values }
    }
}

public machine main() crashes? Trap {
    let lo: |arm|::Uint8x8 = |arm|::Uint8x8 { lanes: [1u8, 2u8, 3u8, 4u8, 5u8, 6u8, 7u8, 8u8] };
    let hi: |arm|::Uint8x8 = |arm|::Uint8x8 { lanes: [9u8, 10u8, 11u8, 12u8, 13u8, 14u8, 15u8, 16u8] };
    let full: |arm|::Uint8x16 = |arm|::vcombine_u8(@lo, @hi);
    let hi_back: |arm|::Uint8x8 = |arm|::vget_high_u8(@full);
    let ones: |arm|::Uint8x16 = |arm|::vdupq_n_u8(1u8);
    let acc0: |arm|::Uint32x4 = |arm|::vdupq_n_u32(10u32);
    // vdotq_u32: acc + [1+2+3+4, 5+6+7+8, 9+10+11+12, 13+14+15+16] = [20, 36, 52, 68]
    let dot: |arm|::Uint32x4 = dot_product(@acc0, @full, @ones);

    // RGB24 planar vld3q_u8 / vst3q_u8 round-trip (16 pixels * 3 channels = 48 bytes)
    let rgb_in: [u8; 48] = [
        1u8, 2u8, 3u8, 4u8, 5u8, 6u8, 7u8, 8u8, 9u8, 10u8, 11u8, 12u8,
        13u8, 14u8, 15u8, 16u8, 17u8, 18u8, 19u8, 20u8, 21u8, 22u8, 23u8, 24u8,
        25u8, 26u8, 27u8, 28u8, 29u8, 30u8, 31u8, 32u8, 33u8, 34u8, 35u8, 36u8,
        37u8, 38u8, 39u8, 40u8, 41u8, 42u8, 43u8, 44u8, 45u8, 46u8, 47u8, 48u8
    ];
    let planes: |arm|::Uint8x16x3 = |arm|::vld3q_u8(@rgb_in[..], 0u64);
    mutable rgb_out: [u8; 48];
    |arm|::vst3q_u8(@mutable rgb_out[..], 0u64, @planes);

    // Direct multi-vector rgb24 -> rgba8 -> rgb24 round-trip via vst4q_u8_lanes / vld4q_u8 / vst3q_u8_lanes
    let alpha: |arm|::Uint8x16 = |arm|::vdupq_n_u8(255u8);
    mutable rgba_out: [u8; 64];
    |arm|::vst4q_u8_lanes(@mutable rgba_out, @planes.plane0, @planes.plane1, @planes.plane2, @alpha);
    let rgba_planes: |arm|::Uint8x16x4 = |arm|::vld4q_u8(@rgba_out[..], 0u64);
    mutable rgb_back: [u8; 48];
    |arm|::vst3q_u8_lanes(@mutable rgb_back, @rgba_planes.plane0, @rgba_planes.plane1, @rgba_planes.plane2);

    // 8-pixel 4-channel interleave via vst4_u8_lanes
    let a8: |arm|::Uint8x8 = |arm|::Uint8x8 { lanes: [255u8, 255u8, 255u8, 255u8, 255u8, 255u8, 255u8, 255u8] };
    mutable rgba8_out: [u8; 32];
    |arm|::vst4_u8_lanes(@mutable rgba8_out, @lo, @hi, @lo, @a8);

    // Rounding shift & float FMA (ACLE order: acc + a * b)
    let s32v: |arm|::Int32x4 = |arm|::Int32x4 { lanes: [3i32, 5i32, -3i32, 8i32] };
    let rshr: |arm|::Int32x4 = |arm_neon|::vrshrq_n_s32::<1>(@s32v);
    let facc: |arm|::Float32x4 = |arm|::vdupq_n_f32(1.0f32);
    let fa: |arm|::Float32x4 = |arm|::Float32x4 { lanes: [2.0f32, 3.0f32, 4.0f32, 5.0f32] };
    let fb: |arm|::Float32x4 = |arm|::vdupq_n_f32(2.0f32);
    let ffma: |arm|::Float32x4 = |arm_neon|::vfmaq_f32(@facc, @fa, @fb);

    // 2-register NEON table lookup (`tbl.16b Vd, {Vn, Vn+1}, Vm`):
    // indices 0..15 -> t0[k], 16..31 -> t1[k-16], 32..255 -> 0
    let t0: |arm|::Uint8x16 = |arm|::Uint8x16 {
        lanes: [10u8, 11u8, 12u8, 13u8, 14u8, 15u8, 16u8, 17u8, 18u8, 19u8, 20u8, 21u8, 22u8, 23u8, 24u8, 25u8]
    };
    let t1: |arm|::Uint8x16 = |arm|::Uint8x16 {
        lanes: [110u8, 111u8, 112u8, 113u8, 114u8, 115u8, 116u8, 117u8, 118u8, 119u8, 120u8, 121u8, 122u8, 123u8, 124u8, 125u8]
    };
    let tbl_idx: |arm|::Uint8x16 = |arm|::Uint8x16 {
        lanes: [0u8, 1u8, 15u8, 16u8, 17u8, 31u8, 32u8, 127u8, 128u8, 255u8, 5u8, 20u8, 33u8, 10u8, 25u8, 200u8]
    };
    let tbl_out: |arm|::Uint8x16 = |arm_neon|::vqtbl2q_u8(@t0, @t1, @tbl_idx);

    let ok: bool8 =
        hi_back.lanes[0] == 9u8 && hi_back.lanes[7] == 16u8
        && dot.lanes[0] == 20u32 && dot.lanes[1] == 36u32 && dot.lanes[2] == 52u32 && dot.lanes[3] == 68u32
        && planes.plane0.lanes[0] == 1u8 && planes.plane0.lanes[1] == 4u8
        && planes.plane1.lanes[0] == 2u8 && planes.plane2.lanes[0] == 3u8
        && rgb_out[0] == 1u8 && rgb_out[1] == 2u8 && rgb_out[2] == 3u8 && rgb_out[47] == 48u8
        && rgba_out[0] == 1u8 && rgba_out[1] == 2u8 && rgba_out[2] == 3u8 && rgba_out[3] == 255u8
        && rgba_out[60] == 46u8 && rgba_out[61] == 47u8 && rgba_out[62] == 48u8 && rgba_out[63] == 255u8
        && rgb_back[0] == 1u8 && rgb_back[1] == 2u8 && rgb_back[2] == 3u8 && rgb_back[47] == 48u8
        && rgba8_out[0] == 1u8 && rgba8_out[1] == 9u8 && rgba8_out[2] == 1u8 && rgba8_out[3] == 255u8
        && rgba8_out[28] == 8u8 && rgba8_out[29] == 16u8 && rgba8_out[30] == 8u8 && rgba8_out[31] == 255u8
        && rshr.lanes[0] == 2i32 && rshr.lanes[1] == 3i32 && rshr.lanes[2] == -1i32 && rshr.lanes[3] == 4i32
        && ffma.lanes[0] == 5.0f32 && ffma.lanes[1] == 7.0f32 && ffma.lanes[2] == 9.0f32 && ffma.lanes[3] == 11.0f32
        && tbl_out.lanes[0] == 10u8 && tbl_out.lanes[1] == 11u8 && tbl_out.lanes[2] == 25u8
        && tbl_out.lanes[3] == 110u8 && tbl_out.lanes[4] == 111u8 && tbl_out.lanes[5] == 125u8
        && tbl_out.lanes[6] == 0u8 && tbl_out.lanes[7] == 0u8 && tbl_out.lanes[8] == 0u8 && tbl_out.lanes[9] == 0u8
        && tbl_out.lanes[10] == 15u8 && tbl_out.lanes[11] == 114u8 && tbl_out.lanes[12] == 0u8
        && tbl_out.lanes[13] == 20u8 && tbl_out.lanes[14] == 119u8 && tbl_out.lanes[15] == 0u8;

    transition ok {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_silent_return_under_each_selection(source);

    for selected in SELECTIONS {
        let scratch = selected_project_source(source, selected);
        let build = scratch.path().join("build.omg");
        let base = fs::read_to_string(&build).unwrap();
        for target in ["linux_x86_64", "linux_arm64"] {
            let build_source = base
                .lines()
                .filter(|line| !line.contains("Build::bind(") || line.contains(target))
                .collect::<Vec<_>>()
                .join("\n");
            fs::write(&build, build_source).unwrap();
            let (output, report) =
                observations::run(&scratch, &["build", "--target", target], &["build.omg"]);
            assert!(
                output.status.success(),
                "{target} build ({selected:?}): {report}"
            );
        }
    }
}

#[test]
fn portable_simd_256_and_512_bit_widths_match_psi_and_native() {
    let source = r#"
use {hardware}/simd/simd.omg as simd;
use {hardware}/simd/mask.omg as mask;
use {hardware}/simd/u8x32.omg as u8x32;
use {hardware}/simd/u8x64.omg as u8x64;
use {hardware}/simd/u32x8.omg as u32x8;
use {hardware}/simd/u32x16.omg as u32x16;
use {hardware}/simd/u64x4.omg as u64x4;
use {hardware}/simd/u64x8.omg as u64x8;
use {hardware}/simd/f32x8.omg as f32x8;
use {hardware}/simd/f32x16.omg as f32x16;
use {hardware}/simd/f64x4.omg as f64x4;
use {hardware}/simd/f64x8.omg as f64x8;

public machine main() crashes? Trap {
    // 256-bit u8x32: add, compare, bitmask, shift_elements_left, reduce_max
    let b32_a: |simd|::Lanes<u8, 32> = |u8x32|::load(@[
        1u8, 2u8, 3u8, 4u8, 5u8, 6u8, 7u8, 8u8,
        9u8, 10u8, 11u8, 12u8, 13u8, 14u8, 15u8, 16u8,
        17u8, 18u8, 19u8, 20u8, 21u8, 22u8, 23u8, 24u8,
        25u8, 26u8, 27u8, 28u8, 29u8, 30u8, 31u8, 32u8
    ]);
    let b32_sum: |simd|::Lanes<u8, 32> = |u8x32|::wrapping_add(@b32_a, @|u8x32|::splat(10u8));
    let b32_gt: |mask|::Mask<u8, 32> = |u8x32|::cmp_gt(@b32_sum, @|u8x32|::splat(40u8));
    // lanes 30 (41) and 31 (42) > 40 => bits 30 and 31 => (1<<30)|(1<<31) = 3221225472
    let b32_bits: u64 = |mask|::to_bitmask_u8x32(@b32_gt);
    let b32_shl: |simd|::Lanes<u8, 32> = |u8x32|::shift_elements_left(@b32_a, 2u64);

    // 512-bit u8x64: cmp_eq across 64 bytes -> 64-bit bitmask
    let b64: |simd|::Lanes<u8, 64> = |u8x64|::from_halves(@b32_a, @b32_sum);
    let b64_eq: |mask|::Mask<u8, 64> = |u8x64|::cmp_eq(@b64, @|u8x64|::splat(17u8));
    // b32_a[16] == 17 (bit 16), b32_sum[6] == 17 -> lane 38 (bit 38)
    let b64_bits: u64 = |mask|::to_bitmask_u8x64(@b64_eq);
    let b64_expected: u64 = (1u64 << 16u64) | (1u64 << 38u64);

    // 256-bit f32x8 (hardware AVX YMM) + 512-bit f32x16
    let fa8: |simd|::Lanes<f32, 8> = |f32x8|::splat(2.0f32);
    let fb8: |simd|::Lanes<f32, 8> = |f32x8|::load(@[1.0f32, 2.0f32, 3.0f32, 4.0f32, 5.0f32, 6.0f32, 7.0f32, 8.0f32]);
    let fc8: |simd|::Lanes<f32, 8> = |f32x8|::splat(1.0f32);
    let fma8: |simd|::Lanes<f32, 8> = |f32x8|::fma(@fa8, @fb8, @fc8);
    // [3, 5, 7, 9, 11, 13, 15, 17] -> sum = 80.0
    let sum8: f32 = |f32x8|::reduce_sum(@fma8);
    let f16: |simd|::Lanes<f32, 16> = |f32x16|::from_halves(@fma8, @fb8);
    // 80.0 + 36.0 = 116.0
    let sum16: f32 = |f32x16|::reduce_sum(@f16);

    // 256-bit u32x8 + 512-bit u32x16
    let u32_8: |simd|::Lanes<u32, 8> = |u32x8|::load(@[1u32, 2u32, 3u32, 4u32, 5u32, 6u32, 7u32, 8u32]);
    let u32_16: |simd|::Lanes<u32, 16> = |u32x16|::from_halves(@u32_8, @|u32x8|::wrapping_add(@u32_8, @|u32x8|::splat(10u32)));
    let u32_m16: |mask|::Mask<u32, 16> = |u32x16|::cmp_ge(@u32_16, @|u32x16|::splat(15u32));
    // lanes 12..15 (15, 16, 17, 18) => bits 12..15 => 0xF000 = 61440
    let u32_bits16: u64 = |mask|::to_bitmask_u32x16(@u32_m16);

    // 256-bit u64x4 + 512-bit u64x8 + f64x4 + f64x8
    let u64_4: |simd|::Lanes<u64, 4> = |u64x4|::load(@[100u64, 200u64, 300u64, 400u64]);
    let u64_8: |simd|::Lanes<u64, 8> = |u64x8|::from_halves(@u64_4, @|u64x4|::wrapping_add(@u64_4, @|u64x4|::splat(400u64)));
    let u64_m8: |mask|::Mask<u64, 8> = |u64x8|::cmp_gt(@u64_8, @|u64x8|::splat(450u64));
    // lanes 4..7 => 0xF0 = 240
    let u64_bits8: u64 = |mask|::to_bitmask_u64x8(@u64_m8);

    let d4: |simd|::Lanes<f64, 4> = |f64x4|::load(@[-1.5f64, 2.5f64, -3.5f64, 4.5f64]);
    let d8: |simd|::Lanes<f64, 8> = |f64x8|::abs(@|f64x8|::from_halves(@d4, @d4));
    let d8_sum: f64 = |f64x8|::reduce_sum(@d8);

    let ok: bool8 =
        b32_bits == 3221225472u64
        && b32_shl.values[0] == 3u8 && b32_shl.values[29] == 32u8 && b32_shl.values[30] == 0u8
        && |u8x32|::reduce_max(@b32_sum) == 42u8
        && b64_bits == b64_expected
        && sum8 == 80.0f32
        && sum16 == 116.0f32
        && |u32x8|::reduce_sum(@u32_8) == 36u32
        && u32_bits16 == 61440u64
        && |u64x4|::reduce_sum(@u64_4) == 1000u64
        && u64_bits8 == 240u64
        && d8_sum == 24.0f64;

    transition ok {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_silent_return_under_each_selection(source);

    for selected in SELECTIONS {
        let scratch = selected_project_source(source, selected);
        let build = scratch.path().join("build.omg");
        let base = fs::read_to_string(&build).unwrap();
        for target in ["linux_x86_64", "linux_arm64"] {
            let build_source = base
                .lines()
                .filter(|line| !line.contains("Build::bind(") || line.contains(target))
                .collect::<Vec<_>>()
                .join("\n");
            fs::write(&build, build_source).unwrap();
            let (output, report) =
                observations::run(&scratch, &["build", "--target", target], &["build.omg"]);
            assert!(
                output.status.success(),
                "{target} build ({selected:?}): {report}"
            );
        }
    }
}

#[test]
fn squalr_style_memory_and_pointer_scanner_matches_psi_and_native() {
    let source = r#"
use {hardware}/simd/simd.omg as simd;
use {hardware}/simd/mask.omg as mask;
use {hardware}/simd/u8x32.omg as u8x32;
use {hardware}/simd/u32x16.omg as u32x16;
use {hardware}/simd/u64x8.omg as u64x8;
use {hardware}/simd/f32x8.omg as f32x8;

public machine main() crashes? Trap {
    // Pattern 1: 32-byte aligned byte-value scan + overlapping unaligned 2-byte sequence scan
    // Target 2-byte pattern: [0xAB, 0xCD] at offsets 5 and 27.
    let mem: [u8; 32] = [
        0u8, 1u8, 2u8, 3u8, 4u8, 171u8, 205u8, 7u8,
        8u8, 9u8, 10u8, 11u8, 12u8, 13u8, 14u8, 15u8,
        16u8, 17u8, 18u8, 19u8, 20u8, 21u8, 171u8, 0u8,
        24u8, 25u8, 26u8, 171u8, 205u8, 29u8, 30u8, 31u8
    ];
    let cur_bytes: |simd|::Lanes<u8, 32> = |u8x32|::from_slice(@mem[..], 0u64);
    let m_first: |mask|::Mask<u8, 32> = |u8x32|::cmp_eq(@cur_bytes, @|u8x32|::splat(171u8));
    let shifted: |simd|::Lanes<u8, 32> = |u8x32|::shift_elements_left(@cur_bytes, 1u64);
    let m_second: |mask|::Mask<u8, 32> = |u8x32|::cmp_eq(@shifted, @|u8x32|::splat(205u8));
    let m_pair: |mask|::Mask<u8, 32> = |mask|::and_u8x32(@m_first, @m_second);
    let pair_hits: u64 = |mask|::to_bitmask_u8x32(@m_pair);
    let expected_pair_hits: u64 = (1u64 << 5u64) | (1u64 << 27u64);

    // Pattern 2: 32-byte f32x8 tolerance scan (`|cur - 100.0| <= 0.5`) using hardware 256-bit sub_f32x8
    let hp_vals: |simd|::Lanes<f32, 8> = |f32x8|::load(@[
        99.25f32, 99.5f32, 100.0f32, 100.5f32, 101.0f32, 50.0f32, 99.75f32, 100.25f32
    ]);
    let diff: |simd|::Lanes<f32, 8> = |f32x8|::abs(@|f32x8|::sub(@hp_vals, @|f32x8|::splat(100.0f32)));
    let tol_mask: |mask|::Mask<u32, 8> = |f32x8|::cmp_le(@diff, @|f32x8|::splat(0.5f32));
    // lanes 1, 2, 3, 6, 7 match => bits 1,2,3,6,7 = 2+4+8+64+128 = 206
    let tol_hits: u64 = |mask|::to_bitmask_u32x8(@tol_mask);

    // Pattern 3: 64-byte big-endian u32x16 swap_bytes + range scan (`1000 <= v <= 2000`)
    // Little-endian representation of big-endian 1500 (0x000005DC) is 0xDC050000 = 3691315200u32.
    let be_raw: |simd|::Lanes<u32, 16> = |u32x16|::load(@[
        0u32, 3691315200u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32,
        0u32, 0u32, 3691315200u32, 0u32, 0u32, 0u32, 0u32, 3691315200u32
    ]);
    let host_u32: |simd|::Lanes<u32, 16> = |u32x16|::swap_bytes(@be_raw);
    let in_lo: |mask|::Mask<u32, 16> = |u32x16|::cmp_ge(@host_u32, @|u32x16|::splat(1000u32));
    let in_hi: |mask|::Mask<u32, 16> = |u32x16|::cmp_le(@host_u32, @|u32x16|::splat(2000u32));
    let be_hits: u64 = |mask|::to_bitmask_u32x16(@|mask|::and_u32x16(@in_lo, @in_hi));
    // lanes 1, 10, 15 => 2 + 1024 + 32768 = 33794

    // Pattern 4: 64-byte u64x8 sorted pointer-table range search (`[0x1000..=0x1400]`)
    let ptrs: |simd|::Lanes<u64, 8> = |u64x8|::load(@[
        0x0800u64, 0x0FF0u64, 0x1000u64, 0x1180u64,
        0x1400u64, 0x1408u64, 0x2000u64, 0x4000u64
    ]);
    let p_ge: |mask|::Mask<u64, 8> = |u64x8|::cmp_ge(@ptrs, @|u64x8|::splat(0x1000u64));
    let p_le: |mask|::Mask<u64, 8> = |u64x8|::cmp_le(@ptrs, @|u64x8|::splat(0x1400u64));
    // lanes 2, 3, 4 => 4 + 8 + 16 = 28
    let ptr_hits: u64 = |mask|::to_bitmask_u64x8(@|mask|::and_u64x8(@p_ge, @p_le));

    let ok: bool8 =
        pair_hits == expected_pair_hits
        && tol_hits == 206u64
        && be_hits == 33794u64
        && ptr_hits == 28u64;

    transition ok {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_silent_return_under_each_selection(source);
}

#[test]
fn portable_simd_u8x64_from_slice_rejects_out_of_bounds_at_compile_time() {
    let source = r#"
use {hardware}/simd/simd.omg as simd;
use {hardware}/simd/u8x64.omg as u8x64;

public machine main() {
    let raw: [u8; 64] = [
        0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8,
        0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8,
        0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8,
        0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8
    ];
    let _v: |simd|::Lanes<u8, 64> = |u8x64|::from_slice(@raw[..], 1u64);
}
"#;
    let scratch = project_source(source);
    let (output, report) = observations::run(&scratch, &["--check"], &["build.omg"]);
    assert!(
        !output.status.success(),
        "out-of-bounds u8x64::from_slice must be refused at compile time:\n{report}"
    );
}

#[test]
fn hardware_sub_min_max_u8x16_and_cmp_32x4_match_psi_and_native() {
    let source = r#"
use {hardware}/aarch64/aarch64.omg as arm;
use {hardware}/aarch64/neon.omg as arm_neon;
use {hardware}/x86_64/sse2.omg as x86_sse2;
use {hardware}/x86_64/x86_64.omg as x86;
use {hardware}/simd/i32x4.omg as i32x4;
use {hardware}/simd/mask.omg as mask;
use {hardware}/simd/simd.omg as simd;
use {hardware}/simd/u32x4.omg as u32x4;
use {hardware}/simd/u8x16.omg as u8x16;

public machine main() crashes? Trap {
    // 1. Direct chained u8x16 vpsubb + vpminub + vpmaxub (promotes to VEX/NEON reg forms)
    // Exercises unsigned wraparound (0 - 1 = 255, 10 - 25 = 241) and unsigned 127 vs 128 boundary.
    let a_bytes: [u8; 16] = [
        0u8, 10u8, 127u8, 128u8, 255u8, 50u8, 200u8, 1u8,
        42u8, 0u8, 250u8, 129u8, 16u8, 32u8, 64u8, 128u8
    ];
    let b_bytes: [u8; 16] = [
        1u8, 25u8, 128u8, 127u8, 255u8, 10u8, 100u8, 2u8,
        42u8, 255u8, 200u8, 128u8, 32u8, 16u8, 64u8, 127u8
    ];
    let va: |simd|::Lanes<u8, 16> = |u8x16|::load(@a_bytes);
    let vb: |simd|::Lanes<u8, 16> = |u8x16|::load(@b_bytes);
    let vsub: |simd|::Lanes<u8, 16> = |u8x16|::wrapping_sub(@va, @vb);
    let vmin: |simd|::Lanes<u8, 16> = |u8x16|::min(@va, @vb);
    let vmax: |simd|::Lanes<u8, 16> = |u8x16|::max(@va, @vb);
    // Clamp vsub into [vmin, vmax] so all three ops chain through vector registers.
    let vclamped: |simd|::Lanes<u8, 16> = |u8x16|::min(@|u8x16|::max(@vsub, @vmin), @vmax);

    let ok_u8: bool8 =
        vsub.values[0] == 255u8
        && vsub.values[1] == 241u8
        && vsub.values[2] == 255u8
        && vsub.values[3] == 1u8
        && vsub.values[4] == 0u8
        && vsub.values[5] == 40u8
        && vmin.values[2] == 127u8
        && vmin.values[3] == 127u8
        && vmin.values[4] == 255u8
        && vmin.values[9] == 0u8
        && vmax.values[2] == 128u8
        && vmax.values[3] == 128u8
        && vmax.values[9] == 255u8
        && vmax.values[15] == 128u8
        && vclamped.values[0] == 1u8
        && vclamped.values[5] == 40u8
        && vclamped.values[6] == 100u8;

    // 2. Hardware vpcmpeqd on u32x4 and vpcmpgtd + vpcmpeqd on i32x4
    let u0: |simd|::Lanes<u32, 4> = |u32x4|::load(@[0u32, 7u32, 4294967295u32, 100u32]);
    let u1: |simd|::Lanes<u32, 4> = |u32x4|::load(@[0u32, 8u32, 4294967295u32, 99u32]);
    let eq_u32: |mask|::Mask<u32, 4> = |u32x4|::cmp_eq(@u0, @u1);
    let eq_u32_bits: u64 = |mask|::to_bitmask_u32x4(@eq_u32);

    let s0: |simd|::Lanes<i32, 4> = |i32x4|::load(@[-1i32, 0i32, -2147483648i32, 42i32]);
    let s1: |simd|::Lanes<i32, 4> = |i32x4|::load(@[-2i32, 0i32, 2147483647i32, -5i32]);
    let gt_i32: |mask|::Mask<u32, 4> = |i32x4|::cmp_gt(@s0, @s1);
    let eq_i32: |mask|::Mask<u32, 4> = |i32x4|::cmp_eq(@s0, @s1);
    // gt lanes 0 (-1 > -2) and 3 (42 > -5) => bitmask 1 + 8 = 9
    // eq lane 1 (0 == 0) => bitmask 2
    let gt_i32_bits: u64 = |mask|::to_bitmask_u32x4(@gt_i32);
    let eq_i32_bits: u64 = |mask|::to_bitmask_u32x4(@eq_i32);

    // 3. Per-architecture x86_64 & aarch64 wrappers backed by the same 5 hardware ops
    let xa: |x86|::M128i = |x86|::mm_loadu_si128(@a_bytes[..], 0u64);
    let xb: |x86|::M128i = |x86|::mm_loadu_si128(@b_bytes[..], 0u64);
    let xsub: |x86|::M128i = |x86_sse2|::mm_sub_epi8(@xa, @xb);
    let xmin: |x86|::M128i = |x86_sse2|::mm_min_epu8(@xa, @xb);
    let xmax: |x86|::M128i = |x86_sse2|::mm_max_epu8(@xa, @xb);
    let xi0: |x86|::M128i = |x86|::mm_setr_epi32(-1i32, 0i32, -2147483648i32, 42i32);
    let xi1: |x86|::M128i = |x86|::mm_setr_epi32(-2i32, 0i32, 2147483647i32, -5i32);
    let xeq32: |x86|::M128i = |x86_sse2|::mm_cmpeq_epi32(@xi0, @xi1);
    let xgt32: |x86|::M128i = |x86_sse2|::mm_cmpgt_epi32(@xi0, @xi1);
    let xlt32: |x86|::M128i = |x86_sse2|::mm_cmplt_epi32(@xi0, @xi1);

    let aa: |arm|::Uint8x16 = |arm|::vld1q_u8(@a_bytes[..], 0u64);
    let ab: |arm|::Uint8x16 = |arm|::vld1q_u8(@b_bytes[..], 0u64);
    let asub: |arm|::Uint8x16 = |arm_neon|::vsubq_u8(@aa, @ab);
    let amin: |arm|::Uint8x16 = |arm_neon|::vminq_u8(@aa, @ab);
    let amax: |arm|::Uint8x16 = |arm_neon|::vmaxq_u8(@aa, @ab);
    let au0: |arm|::Uint32x4 = |arm|::Uint32x4 { lanes: [0u32, 7u32, 4294967295u32, 100u32] };
    let au1: |arm|::Uint32x4 = |arm|::Uint32x4 { lanes: [0u32, 8u32, 4294967295u32, 99u32] };
    let aeq32: |arm|::Uint32x4 = |arm_neon|::vceqq_u32(@au0, @au1);
    let as0: |arm|::Int32x4 = |arm|::Int32x4 { lanes: [-1i32, 0i32, -2147483648i32, 42i32] };
    let as1: |arm|::Int32x4 = |arm|::Int32x4 { lanes: [-2i32, 0i32, 2147483647i32, -5i32] };
    let agt32: |arm|::Uint32x4 = |arm_neon|::vcgtq_s32(@as0, @as1);

    let ok_arch: bool8 =
        xsub.bytes[0] == 255u8
        && xmin.bytes[2] == 127u8
        && xmax.bytes[2] == 128u8
        && |x86_sse2|::mm_movemask_epi8(@xeq32) == 240u32
        && |x86_sse2|::mm_movemask_epi8(@xgt32) == 61455u32
        && |x86_sse2|::mm_movemask_epi8(@xlt32) == 3840u32
        && asub.lanes[0] == 255u8
        && amin.lanes[2] == 127u8
        && amax.lanes[2] == 128u8
        && aeq32.lanes[0] == 4294967295u32
        && aeq32.lanes[1] == 0u32
        && aeq32.lanes[2] == 4294967295u32
        && agt32.lanes[0] == 4294967295u32
        && agt32.lanes[2] == 0u32
        && agt32.lanes[3] == 4294967295u32;

    let ok: bool8 =
        ok_u8
        && eq_u32_bits == 5u64
        && gt_i32_bits == 9u64
        && eq_i32_bits == 2u64
        && ok_arch;

    transition ok {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_silent_return_under_each_selection(source);

    for selected in SELECTIONS {
        let scratch = selected_project_source(source, selected);
        let build = scratch.path().join("build.omg");
        let base = fs::read_to_string(&build).unwrap();
        for target in ["linux_x86_64", "linux_arm64"] {
            let build_source = base
                .lines()
                .filter(|line| !line.contains("Build::bind(") || line.contains(target))
                .collect::<Vec<_>>()
                .join("\n");
            fs::write(&build, build_source).unwrap();
            let (output, report) =
                observations::run(&scratch, &["build", "--target", target], &["build.omg"]);
            assert!(
                output.status.success(),
                "{target} build ({selected:?}): {report}"
            );
        }
    }
}

#[test]
fn hardware_float_128_vdivps_and_f64x2_ops_match_psi_and_native() {
    let source = r#"
use {hardware}/simd/simd.omg as simd;
use {hardware}/simd/f32x4.omg as f32x4;
use {hardware}/simd/f64x2.omg as f64x2;
use {hardware}/x86_64/sse2.omg as x86_sse2;
use {hardware}/x86_64/x86_64.omg as x86;
use {hardware}/aarch64/aarch64.omg as arm;
use {hardware}/aarch64/neon.omg as arm_neon;

public machine main() crashes? Trap {
    // 1. Hardware vdivps via portable f32x4::div and chained register promotion
    let a32: |simd|::Lanes<f32, 4> = |f32x4|::load(@[9.0f32, -15.0f32, 7.5f32, 1.0f32]);
    let b32: |simd|::Lanes<f32, 4> = |f32x4|::load(@[3.0f32, 5.0f32, 2.5f32, 4.0f32]);
    let q32: |simd|::Lanes<f32, 4> = |f32x4|::div(@a32, @b32);
    let q32_scaled: |simd|::Lanes<f32, 4> = |f32x4|::mul(@q32, @b32);
    let ok_f32: bool8 =
        q32.values[0] == 3.0f32
        && q32.values[1] == -3.0f32
        && q32.values[2] == 3.0f32
        && q32.values[3] == 0.25f32
        && q32_scaled.values[0] == 9.0f32
        && q32_scaled.values[1] == -15.0f32
        && q32_scaled.values[2] == 7.5f32
        && q32_scaled.values[3] == 1.0f32;

    // 2. Hardware vaddpd / vsubpd / vmulpd / vdivpd via portable f64x2
    let a64: |simd|::Lanes<f64, 2> = |f64x2|::load(@[12.5f64, -9.0f64]);
    let b64: |simd|::Lanes<f64, 2> = |f64x2|::load(@[2.5f64, 3.0f64]);
    let sum64: |simd|::Lanes<f64, 2> = |f64x2|::add(@a64, @b64);
    let diff64: |simd|::Lanes<f64, 2> = |f64x2|::sub(@sum64, @b64);
    let prod64: |simd|::Lanes<f64, 2> = |f64x2|::mul(@a64, @b64);
    let quot64: |simd|::Lanes<f64, 2> = |f64x2|::div(@prod64, @b64);
    let ok_f64: bool8 =
        sum64.values[0] == 15.0f64
        && sum64.values[1] == -6.0f64
        && diff64.values[0] == 12.5f64
        && diff64.values[1] == -9.0f64
        && prod64.values[0] == 31.25f64
        && prod64.values[1] == -27.0f64
        && quot64.values[0] == 12.5f64
        && quot64.values[1] == -9.0f64;

    // 3. Per-architecture x86_64 & aarch64 float wrappers backed by the 5 new ops
    let xm0: |x86|::M128 = |x86|::mm_setr_ps(8.0f32, 12.0f32, 20.0f32, 32.0f32);
    let xm1: |x86|::M128 = |x86|::mm_setr_ps(2.0f32, 3.0f32, 4.0f32, 8.0f32);
    let xdiv32: |x86|::M128 = |x86_sse2|::mm_div_ps(@xm0, @xm1);
    let xd0: |x86|::M128d = |x86|::mm_setr_pd(10.0f64, -18.0f64);
    let xd1: |x86|::M128d = |x86|::mm_set_pd(6.0f64, 2.5f64);
    let xadd64: |x86|::M128d = |x86_sse2|::mm_add_pd(@xd0, @xd1);
    let xsub64: |x86|::M128d = |x86_sse2|::mm_sub_pd(@xadd64, @xd1);
    let xmul64: |x86|::M128d = |x86_sse2|::mm_mul_pd(@xd0, @xd1);
    let xdiv64: |x86|::M128d = |x86_sse2|::mm_div_pd(@xmul64, @xd1);

    let am0: |arm|::Float32x4 = |arm|::Float32x4 { lanes: [8.0f32, 12.0f32, 20.0f32, 32.0f32] };
    let am1: |arm|::Float32x4 = |arm|::Float32x4 { lanes: [2.0f32, 3.0f32, 4.0f32, 8.0f32] };
    let adiv32: |arm|::Float32x4 = |arm_neon|::vdivq_f32(@am0, @am1);
    let ad0: |arm|::Float64x2 = |arm|::Float64x2 { lanes: [10.0f64, -18.0f64] };
    let ad1: |arm|::Float64x2 = |arm|::Float64x2 { lanes: [2.5f64, 6.0f64] };
    let aadd64: |arm|::Float64x2 = |arm_neon|::vaddq_f64(@ad0, @ad1);
    let asub64: |arm|::Float64x2 = |arm_neon|::vsubq_f64(@aadd64, @ad1);
    let amul64: |arm|::Float64x2 = |arm_neon|::vmulq_f64(@ad0, @ad1);
    let adiv64: |arm|::Float64x2 = |arm_neon|::vdivq_f64(@amul64, @ad1);

    let ok_arch: bool8 =
        xdiv32.lanes[0] == 4.0f32
        && xdiv32.lanes[3] == 4.0f32
        && xadd64.lanes[0] == 12.5f64
        && xadd64.lanes[1] == -12.0f64
        && xsub64.lanes[0] == 10.0f64
        && xsub64.lanes[1] == -18.0f64
        && xmul64.lanes[0] == 25.0f64
        && xmul64.lanes[1] == -108.0f64
        && xdiv64.lanes[0] == 10.0f64
        && xdiv64.lanes[1] == -18.0f64
        && adiv32.lanes[0] == 4.0f32
        && adiv32.lanes[3] == 4.0f32
        && aadd64.lanes[0] == 12.5f64
        && asub64.lanes[1] == -18.0f64
        && amul64.lanes[0] == 25.0f64
        && adiv64.lanes[1] == -18.0f64;

    let ok: bool8 = ok_f32 && ok_f64 && ok_arch;
    transition ok {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_silent_return_under_each_selection(source);

    for selected in SELECTIONS {
        let scratch = selected_project_source(source, selected);
        let build = scratch.path().join("build.omg");
        let base = fs::read_to_string(&build).unwrap();
        for target in ["linux_x86_64", "linux_arm64"] {
            let build_source = base
                .lines()
                .filter(|line| !line.contains("Build::bind(") || line.contains(target))
                .collect::<Vec<_>>()
                .join("\n");
            fs::write(&build, build_source).unwrap();
            let (output, report) =
                observations::run(&scratch, &["build", "--target", target], &["build.omg"]);
            assert!(
                output.status.success(),
                "{target} build ({selected:?}): {report}"
            );
        }
    }
}

#[test]
fn hardware_i16x8_vpmulhw_and_vpmulhrsw_ops_match_psi_and_native() {
    let source = r#"
use {hardware}/simd/simd.omg as simd;
use {hardware}/simd/i16x8.omg as i16x8;
use {hardware}/x86_64/sse2.omg as x86_sse2;
use {hardware}/x86_64/ssse3.omg as x86_ssse3;
use {hardware}/x86_64/x86_64.omg as x86;
use {hardware}/aarch64/aarch64.omg as arm;
use {hardware}/aarch64/neon.omg as arm_neon;

use {omega}/language/core/hardware/x86_64.omg as cpu;

public machine main() crashes? Trap {
    // 1. Portable i16x8::mul_high (vpmulhw) & i16x8::mul_high_round_scale (vpmulhrsw / sqrdmulh)
    // Includes positive, negative, rounding ties, and the (-32768, -32768) saturation edge case.
    let a: |simd|::Lanes<i16, 8> = |i16x8|::load(@[
        32767i16, -32768i16, -32768i16, 16384i16,
        20000i16, -12345i16, 1000i16, -1i16
    ]);
    let b: |simd|::Lanes<i16, 8> = |i16x8|::load(@[
        32767i16, -32768i16, 32767i16, 16384i16,
        22970i16, 11277i16, -1000i16, 1i16
    ]);

    let hi: |simd|::Lanes<i16, 8> = |i16x8|::mul_high(@a, @b);
    let hrs: |simd|::Lanes<i16, 8> = |i16x8|::mul_high_round_scale(@a, @b);
    // Chained op to exercise promoted register forms
    let chained: |simd|::Lanes<i16, 8> = |i16x8|::wrapping_add(@hi, @hrs);

    let ok_hi: bool8 =
        hi.values[0] == 16383i16
        && hi.values[1] == 16384i16
        && hi.values[2] == -16384i16
        && hi.values[3] == 4096i16
        && hi.values[4] == 7009i16
        && hi.values[5] == -2125i16
        && hi.values[6] == -16i16
        && hi.values[7] == -1i16;

    let ok_hrs: bool8 =
        hrs.values[0] == 32766i16
        && hrs.values[1] == 32767i16
        && hrs.values[2] == -32767i16
        && hrs.values[3] == 8192i16
        && hrs.values[4] == 14020i16
        && hrs.values[5] == -4248i16
        && hrs.values[6] == -31i16
        && hrs.values[7] == 0i16;

    let ok_chain: bool8 =
        chained.values[3] == 12288i16
        && chained.values[6] == -47i16
        && chained.values[7] == -1i16;

    // 2. Per-architecture wrappers: aarch64 vmulhq_s16 / vqrdmulhq_s16 and x86_64 mm_mulhi_epi16 / mm_mulhrs_epi16
    let aa: |arm|::Int16x8 = |arm|::Int16x8 {
        lanes: [16384i16, -32768i16, 20000i16, -12345i16, 32767i16, 1000i16, -1i16, 0i16]
    };
    let ab: |arm|::Int16x8 = |arm|::Int16x8 {
        lanes: [16384i16, -32768i16, 22970i16, 11277i16, 32767i16, -1000i16, 1i16, 12345i16]
    };
    let ahi: |arm|::Int16x8 = |arm_neon|::vmulhq_s16(@aa, @ab);
    let ahrs: |arm|::Int16x8 = |arm_neon|::vqrdmulhq_s16(@aa, @ab);

    let ok_arch: bool8 =
        ahi.lanes[0] == 4096i16
        && ahi.lanes[1] == 16384i16
        && ahrs.lanes[0] == 8192i16
        && ahrs.lanes[1] == 32767i16
        && ahrs.lanes[2] == 14020i16;

    let ok: bool8 = ok_hi && ok_hrs && ok_chain && ok_arch;
    check_x86();
    transition ok {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}

machine check_x86() crashes? Trap {
    match |cpu|::cpu_supports(|cpu|::Feature::Ssse3) {
        true -> exercise(),
        false -> unavailable()
    };
    machine unavailable() {}
}

machine exercise()
    requires |cpu|::cpu_supports(|cpu|::Feature::Ssse3)
    crashes? Trap
{
    let xa: |x86|::M128i = |x86|::mm_set1_epi16(16384i16);
    let xb: |x86|::M128i = |x86|::mm_set1_epi16(16384i16);
    let xhi: |x86|::M128i = |x86_sse2|::mm_mulhi_epi16(@xa, @xb);
    let xhrs: |x86|::M128i = |x86_ssse3|::mm_mulhrs_epi16(@xa, @xb);
    let ok: bool8 =
        xhi.bytes[0] == 0u8
        && xhi.bytes[1] == 16u8
        && xhrs.bytes[0] == 0u8
        && xhrs.bytes[1] == 32u8;
    transition ok {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_silent_return_under_each_selection(source);

    for selected in SELECTIONS {
        let scratch = selected_project_source(source, selected);
        let build = scratch.path().join("build.omg");
        let base = fs::read_to_string(&build).unwrap();
        for target in ["linux_x86_64", "linux_arm64"] {
            let build_source = base
                .lines()
                .filter(|line| !line.contains("Build::bind(") || line.contains(target))
                .collect::<Vec<_>>()
                .join("\n");
            fs::write(&build, build_source).unwrap();
            let (output, report) =
                observations::run(&scratch, &["build", "--target", target], &["build.omg"]);
            assert!(
                output.status.success(),
                "{target} build ({selected:?}): {report}"
            );
        }
    }
}

#[test]
fn portable_i16x8_std_simd_parity_agrees_across_psi_and_native() {
    let source = r#"
use {hardware}/simd/i16x8.omg as v;
use {hardware}/simd/mask.omg as mask;
use {hardware}/simd/simd.omg as simd;

public machine main() crashes? Trap {
    let raw: [u8; 16] = [
        0x00u8, 0x80u8, // -32768
        0xFFu8, 0xFFu8, // -1
        0x00u8, 0x00u8, // 0
        0x01u8, 0x00u8, // 1
        0x34u8, 0x12u8, // 0x1234 = 4660
        0xFFu8, 0x7Fu8, // 32767
        0xF6u8, 0xFFu8, // -10
        0x2Au8, 0x00u8  // 42
    ];
    let a: |simd|::Lanes<i16, 8> = |v|::from_le_bytes(@raw[..], 0u64);
    let back: |simd|::Lanes<u8, 16> = |v|::to_le_bytes(@a);
    let swapped: |simd|::Lanes<i16, 8> = |v|::swap_bytes(@a);
    let b: |simd|::Lanes<i16, 8> = |v|::splat(1i16);
    let neg: |simd|::Lanes<i16, 8> = |v|::wrapping_neg(@a);

    let eq: |mask|::Mask<u16, 8> = |v|::cmp_eq(@a, @b);
    let ne: |mask|::Mask<u16, 8> = |v|::cmp_ne(@a, @b);
    let gt: |mask|::Mask<u16, 8> = |v|::cmp_gt(@a, @b);
    let lt: |mask|::Mask<u16, 8> = |v|::cmp_lt(@a, @b);
    let ge: |mask|::Mask<u16, 8> = |v|::cmp_ge(@a, @b);
    let le: |mask|::Mask<u16, 8> = |v|::cmp_le(@a, @b);
    let sel: |simd|::Lanes<i16, 8> = |v|::select(@gt, @a, @b);
    let mx: |simd|::Lanes<i16, 8> = |v|::max(@a, @b);

    let bxor: |simd|::Lanes<i16, 8> = |v|::bit_xor(@a, @b);
    let bor: |simd|::Lanes<i16, 8> = |v|::bit_or(@a, @b);
    let bnot: |simd|::Lanes<i16, 8> = |v|::bit_not(@b);

    let shl: |simd|::Lanes<i16, 8> = |v|::shift_elements_left(@a, 2u64);
    let shr: |simd|::Lanes<i16, 8> = |v|::shift_elements_right(@a, 2u64);
    let rotl: |simd|::Lanes<i16, 8> = |v|::rotate_elements_left(@a, 3u64);
    let rotr: |simd|::Lanes<i16, 8> = |v|::rotate_elements_right(@a, 3u64);

    let rsum: i16 = |v|::reduce_sum(@a);
    let rmin: i16 = |v|::reduce_min(@a);
    let rmax: i16 = |v|::reduce_max(@a);

    let ok_bytes: bool8 =
        a.values[0] == -32768i16 && a.values[1] == -1i16 && a.values[4] == 4660i16 && a.values[5] == 32767i16
        && back.values[0] == 0x00u8 && back.values[1] == 0x80u8
        && back.values[8] == 0x34u8 && back.values[9] == 0x12u8
        && swapped.values[4] == 13330i16
        && neg.values[0] == -32768i16 && neg.values[1] == 1i16 && neg.values[7] == -42i16;

    // Lanes > 1: indices 4 (4660), 5 (32767), 7 (42) => 0b1011_0000 = 176
    // Lanes == 1: index 3 => 0b0000_1000 = 8
    // Lanes < 1: indices 0, 1, 2, 6 => 0b0100_0111 = 71
    let ok_cmp: bool8 =
        |mask|::to_bitmask_u16x8(@eq) == 8u64
        && |mask|::to_bitmask_u16x8(@ne) == 247u64
        && |mask|::to_bitmask_u16x8(@gt) == 176u64
        && |mask|::to_bitmask_u16x8(@lt) == 71u64
        && |mask|::to_bitmask_u16x8(@ge) == 184u64
        && |mask|::to_bitmask_u16x8(@le) == 79u64
        && sel.values[0] == 1i16 && sel.values[4] == 4660i16 && sel.values[7] == 42i16
        && mx.values[0] == 1i16 && mx.values[5] == 32767i16 && mx.values[6] == 1i16;

    let ok_bits: bool8 =
        bxor.values[2] == 1i16 && bxor.values[3] == 0i16
        && bor.values[2] == 1i16 && bor.values[7] == 43i16
        && bnot.values[0] == -2i16;

    let ok_perm: bool8 =
        shl.values[0] == 0i16 && shl.values[2] == 4660i16 && shl.values[6] == 0i16 && shl.values[7] == 0i16
        && shr.values[0] == 0i16 && shr.values[1] == 0i16 && shr.values[2] == -32768i16 && shr.values[7] == 32767i16
        && rotl.values[0] == 1i16 && rotl.values[5] == -32768i16 && rotl.values[7] == 0i16
        && rotr.values[0] == 32767i16 && rotr.values[1] == -10i16 && rotr.values[2] == 42i16 && rotr.values[3] == -32768i16;

    // Sum mod 65536: -32768 + -1 + 0 + 1 + 4660 + 32767 + -10 + 42 = 4691
    let ok_red: bool8 = rsum == 4691i16 && rmin == -32768i16 && rmax == 32767i16;

    transition ok_bytes && ok_cmp && ok_bits && ok_perm && ok_red {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_silent_return_under_each_selection(source);

    let scratch = selected_project_source(source, SELECTIONS[1]);
    let build = scratch.path().join("build.omg");
    let base = fs::read_to_string(&build).unwrap();
    for target in ["linux_x86_64", "linux_arm64"] {
        let build_source = base
            .lines()
            .filter(|line| !line.contains("Build::bind(") || line.contains(target))
            .collect::<Vec<_>>()
            .join("\n");
        fs::write(&build, build_source).unwrap();
        let (output, report) =
            observations::run(&scratch, &["build", "--target", target], &["build.omg"]);
        assert!(output.status.success(), "{target} build: {report}");
    }
}

#[test]
fn hardware_baseline_128bit_u64x2_i16x8_u32x4_ops_match_psi_and_native() {
    let source = r#"
use {hardware}/simd/simd.omg as simd;
use {hardware}/simd/mask.omg as mask;
use {hardware}/simd/u64x2.omg as u64x2;
use {hardware}/simd/i64x2.omg as i64x2;
use {hardware}/simd/i16x8.omg as i16x8;
use {hardware}/simd/u32x4.omg as u32x4;
use {hardware}/x86_64/sse2.omg as x86_sse2;
use {hardware}/x86_64/x86_64.omg as x86;
use {hardware}/aarch64/aarch64.omg as arm;
use {hardware}/aarch64/neon.omg as arm_neon;

public machine main() crashes? Trap {
    // 1. Hardware vpaddq / vpsubq via portable u64x2 and i64x2 (including wraparound & chained reg forms)
    let ua: |simd|::Lanes<u64, 2> = |u64x2|::load(@[18446744073709551615u64, 100u64]);
    let ub: |simd|::Lanes<u64, 2> = |u64x2|::load(@[5u64, 250u64]);
    let usum: |simd|::Lanes<u64, 2> = |u64x2|::wrapping_add(@ua, @ub);
    let udiff: |simd|::Lanes<u64, 2> = |u64x2|::wrapping_sub(@ua, @ub);
    let uchain: |simd|::Lanes<u64, 2> = |u64x2|::wrapping_sub(@usum, @ub);

    let ia: |simd|::Lanes<i64, 2> = |i64x2|::load(@[9223372036854775807i64, -9223372036854775808i64]);
    let ib: |simd|::Lanes<i64, 2> = |i64x2|::load(@[1i64, 1i64]);
    let isum: |simd|::Lanes<i64, 2> = |i64x2|::wrapping_add(@ia, @ib);
    let idiff: |simd|::Lanes<i64, 2> = |i64x2|::wrapping_sub(@ia, @ib);

    let ok_u64: bool8 =
        usum.values[0] == 4u64
        && usum.values[1] == 350u64
        && udiff.values[0] == 18446744073709551610u64
        && udiff.values[1] == 18446744073709551466u64
        && uchain.values[0] == 18446744073709551615u64
        && uchain.values[1] == 100u64
        && isum.values[0] == -9223372036854775808i64
        && isum.values[1] == -9223372036854775807i64
        && idiff.values[0] == 9223372036854775806i64
        && idiff.values[1] == 9223372036854775807i64;

    // 2. Hardware vpmaxsw / vpcmpeqw via portable i16x8 (including signed extremes & chained reg forms)
    let sa: |simd|::Lanes<i16, 8> = |i16x8|::load(@[-32768i16, -5i16, 0i16, 7i16, 32767i16, 100i16, -1i16, 42i16]);
    let sb: |simd|::Lanes<i16, 8> = |i16x8|::load(@[32767i16, -10i16, 0i16, 7i16, -32768i16, 200i16, -1i16, -42i16]);
    let smax: |simd|::Lanes<i16, 8> = |i16x8|::max(@sa, @sb);
    let seq_raw: |simd|::Lanes<i16, 8> = |i16x8|::eq_mask(@sa, @sb);
    let seq_mask: |mask|::Mask<u16, 8> = |i16x8|::cmp_eq(@sa, @sb);
    let sne_mask: |mask|::Mask<u16, 8> = |i16x8|::cmp_ne(@sa, @sb);
    let smax2: |simd|::Lanes<i16, 8> = |i16x8|::max(@smax, @seq_raw);

    // Equal lanes: 2 (0==0), 3 (7==7), 6 (-1==-1) => 0b0100_1100 = 76
    let ok_i16: bool8 =
        smax.values[0] == 32767i16
        && smax.values[1] == -5i16
        && smax.values[2] == 0i16
        && smax.values[4] == 32767i16
        && smax.values[5] == 200i16
        && smax.values[6] == -1i16
        && smax.values[7] == 42i16
        && seq_raw.values[0] == 0i16
        && seq_raw.values[2] == -1i16
        && seq_raw.values[3] == -1i16
        && seq_raw.values[6] == -1i16
        && |mask|::to_bitmask_u16x8(@seq_mask) == 76u64
        && |mask|::to_bitmask_u16x8(@sne_mask) == 179u64
        && smax2.values[1] == 0i16
        && smax2.values[2] == 0i16
        && smax2.values[6] == -1i16;

    // 3. Hardware vpsubd via portable u32x4 (including underflow & chained reg forms)
    let da: |simd|::Lanes<u32, 4> = |u32x4|::load(@[0u32, 10u32, 4294967295u32, 1000u32]);
    let db: |simd|::Lanes<u32, 4> = |u32x4|::load(@[1u32, 25u32, 100u32, 1000u32]);
    let dsub: |simd|::Lanes<u32, 4> = |u32x4|::wrapping_sub(@da, @db);
    let dround: |simd|::Lanes<u32, 4> = |u32x4|::wrapping_add(@dsub, @db);
    let ok_u32: bool8 =
        dsub.values[0] == 4294967295u32
        && dsub.values[1] == 4294967281u32
        && dsub.values[2] == 4294967195u32
        && dsub.values[3] == 0u32
        && dround.values[0] == 0u32
        && dround.values[1] == 10u32
        && dround.values[2] == 4294967295u32
        && dround.values[3] == 1000u32;

    // 4. Per-architecture x86_64 and aarch64 wrappers
    let x64_a: |x86|::M128i = |x86|::mm_setr_epi64x(10i64, -20i64);
    let x64_b: |x86|::M128i = |x86|::mm_set1_epi64x(5i64);
    let x64_add: |x86|::M128i = |x86_sse2|::mm_add_epi64(@x64_a, @x64_b);
    let x64_sub: |x86|::M128i = |x86_sse2|::mm_sub_epi64(@x64_add, @x64_b);

    let x16_a: |x86|::M128i = |x86|::mm_set1_epi16(12i16);
    let x16_b: |x86|::M128i = |x86|::mm_set1_epi16(-3i16);
    let x16_max: |x86|::M128i = |x86_sse2|::mm_max_epi16(@x16_a, @x16_b);
    let x16_eq: |x86|::M128i = |x86_sse2|::mm_cmpeq_epi16(@x16_a, @x16_a);

    let a64_a: |arm|::Uint64x2 = |arm|::Uint64x2 { lanes: [10u64, 50u64] };
    let a64_b: |arm|::Uint64x2 = |arm|::vdupq_n_u64(7u64);
    let a64_add: |arm|::Uint64x2 = |arm_neon|::vaddq_u64(@a64_a, @a64_b);
    let a64_sub: |arm|::Uint64x2 = |arm_neon|::vsubq_u64(@a64_add, @a64_b);

    let as64_a: |arm|::Int64x2 = |arm|::Int64x2 { lanes: [-10i64, 20i64] };
    let as64_b: |arm|::Int64x2 = |arm|::vdupq_n_s64(3i64);
    let as64_add: |arm|::Int64x2 = |arm_neon|::vaddq_s64(@as64_a, @as64_b);
    let as64_sub: |arm|::Int64x2 = |arm_neon|::vsubq_s64(@as64_add, @as64_b);

    let a16_a: |arm|::Int16x8 = |arm|::vdupq_n_s16(-4i16);
    let a16_b: |arm|::Int16x8 = |arm|::vdupq_n_s16(9i16);
    let a16_max: |arm|::Int16x8 = |arm_neon|::vmaxq_s16(@a16_a, @a16_b);
    let a16_eq: |arm|::Uint16x8 = |arm_neon|::vceqq_s16(@a16_b, @a16_b);

    let a32_a: |arm|::Uint32x4 = |arm|::Uint32x4 { lanes: [0u32, 100u32, 200u32, 300u32] };
    let a32_b: |arm|::Uint32x4 = |arm|::vdupq_n_u32(1u32);
    let a32_sub: |arm|::Uint32x4 = |arm_neon|::vsubq_u32(@a32_a, @a32_b);

    let ok_arch: bool8 =
        x64_add.bytes[0] == 15u8
        && x64_sub.bytes[0] == 10u8
        && x16_max.bytes[0] == 12u8
        && x16_eq.bytes[0] == 255u8
        && x16_eq.bytes[1] == 255u8
        && a64_add.lanes[0] == 17u64
        && a64_add.lanes[1] == 57u64
        && a64_sub.lanes[0] == 10u64
        && a64_sub.lanes[1] == 50u64
        && as64_add.lanes[0] == -7i64
        && as64_sub.lanes[0] == -10i64
        && a16_max.lanes[0] == 9i16
        && a16_eq.lanes[0] == 65535u16
        && a32_sub.lanes[0] == 4294967295u32
        && a32_sub.lanes[1] == 99u32;

    let ok: bool8 = ok_u64 && ok_i16 && ok_u32 && ok_arch;
    transition ok {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_silent_return_under_each_selection(source);

    for selected in SELECTIONS {
        let scratch = selected_project_source(source, selected);
        let build = scratch.path().join("build.omg");
        let base = fs::read_to_string(&build).unwrap();
        for target in ["linux_x86_64", "linux_arm64"] {
            let build_source = base
                .lines()
                .filter(|line| !line.contains("Build::bind(") || line.contains(target))
                .collect::<Vec<_>>()
                .join("\n");
            fs::write(&build, build_source).unwrap();
            let (output, report) =
                observations::run(&scratch, &["build", "--target", target], &["build.omg"]);
            assert!(
                output.status.success(),
                "{target} build ({selected:?}): {report}"
            );
        }
    }
}

#[test]
fn hardware_scalar_bitops_ctz_clz_bswap_match_psi_and_native() {
    let source = r#"
use {omega}/language/core/numeric/integer.omg as integer;

machine check_u64(x: u64) -> u64 {
    let tz: u64 = |integer|::trailing_zeros_u64(x);
    let lz: u64 = |integer|::leading_zeros_u64(x);
    let sw: u64 = |integer|::swap_bytes_u64(x);
    let sw2: u64 = |integer|::swap_bytes_u64(sw);
    (tz +% (lz *% 256u64)) ^ (sw2 ^ x)
}

machine check_u32(x: u32) -> u32 {
    let tz: u32 = |integer|::trailing_zeros_u32(x);
    let lz: u32 = |integer|::leading_zeros_u32(x);
    let sw: u32 = |integer|::swap_bytes_u32(x);
    let sw2: u32 = |integer|::swap_bytes_u32(sw);
    (tz +% (lz *% 256u32)) ^ (sw2 ^ x)
}

public machine main() crashes? Trap {
    // Constant-folded cases
    let c_tz64_0: u64 = |integer|::trailing_zeros_u64(0u64);
    let c_lz64_0: u64 = |integer|::leading_zeros_u64(0u64);
    let c_tz32_0: u32 = |integer|::trailing_zeros_u32(0u32);
    let c_lz32_0: u32 = |integer|::leading_zeros_u32(0u32);
    let c_sw64: u64 = |integer|::swap_bytes_u64(0x0102030405060708u64);
    let c_sw32: u32 = |integer|::swap_bytes_u32(0x11223344u32);

    // Runtime cases (through non-constant function parameters)
    let r64_0: u64 = check_u64(0u64);
    let r64_1: u64 = check_u64(1u64);
    let r64_mid: u64 = check_u64(0x0010_0000_0000_0080u64);
    let r64_msb: u64 = check_u64(0x8000_0000_0000_0000u64);

    let r32_0: u32 = check_u32(0u32);
    let r32_1: u32 = check_u32(1u32);
    let r32_mid: u32 = check_u32(0x0010_0080u32);
    let r32_msb: u32 = check_u32(0x8000_0000u32);

    let ok_const: bool8 =
        c_tz64_0 == 64u64
        && c_lz64_0 == 64u64
        && c_tz32_0 == 32u32
        && c_lz32_0 == 32u32
        && c_sw64 == 0x0807060504030201u64
        && c_sw32 == 0x44332211u32;

    let ok_rt64: bool8 =
        r64_0 == (64u64 +% (64u64 *% 256u64))
        && r64_1 == (0u64 +% (63u64 *% 256u64))
        && r64_mid == (7u64 +% (11u64 *% 256u64))
        && r64_msb == (63u64 +% (0u64 *% 256u64));

    let ok_rt32: bool8 =
        r32_0 == (32u32 +% (32u32 *% 256u32))
        && r32_1 == (0u32 +% (31u32 *% 256u32))
        && r32_mid == (7u32 +% (11u32 *% 256u32))
        && r32_msb == (31u32 +% (0u32 *% 256u32));

    let ok: bool8 = ok_const && ok_rt64 && ok_rt32;
    transition ok {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_silent_return_under_each_selection(source);

    for selected in SELECTIONS {
        let scratch = selected_project_source(source, selected);
        let build = scratch.path().join("build.omg");
        let base = fs::read_to_string(&build).unwrap();
        for target in ["linux_x86_64", "linux_arm64"] {
            let build_source = base
                .lines()
                .filter(|line| !line.contains("Build::bind(") || line.contains(target))
                .collect::<Vec<_>>()
                .join("\n");
            fs::write(&build, build_source).unwrap();
            let (output, report) =
                observations::run(&scratch, &["build", "--target", target], &["build.omg"]);
            assert!(
                output.status.success(),
                "{target} build ({selected:?}): {report}"
            );
        }
    }
}

#[test]
fn hardware_saturating_128bit_integer_ops_match_psi_and_native() {
    let source = r#"
use {hardware}/simd/simd.omg as simd;
use {hardware}/simd/mask.omg as mask;
use {hardware}/simd/u8x16.omg as u8x16;
use {hardware}/simd/i8x16.omg as i8x16;
use {hardware}/simd/i16x8.omg as i16x8;
use {hardware}/simd/u16x8.omg as u16x8;
use {hardware}/x86_64/sse2.omg as x86_sse2;
use {hardware}/x86_64/x86_64.omg as x86;
use {hardware}/aarch64/aarch64.omg as arm;
use {hardware}/aarch64/neon.omg as arm_neon;

public machine main() crashes? Trap {
    // 1. u8x16 saturating add/sub (vpaddusb / vpsubusb) + chained reg promotion
    let u8a: |simd|::Lanes<u8, 16> = |u8x16|::load(@[
        250u8, 10u8, 0u8, 255u8, 100u8, 200u8, 5u8, 128u8,
        1u8, 254u8, 127u8, 50u8, 0u8, 255u8, 42u8, 99u8
    ]);
    let u8b: |simd|::Lanes<u8, 16> = |u8x16|::load(@[
        20u8, 30u8, 1u8, 1u8, 100u8, 100u8, 10u8, 128u8,
        2u8, 2u8, 1u8, 50u8, 0u8, 255u8, 10u8, 100u8
    ]);
    let u8_add: |simd|::Lanes<u8, 16> = |u8x16|::saturating_add(@u8a, @u8b);
    let u8_sub: |simd|::Lanes<u8, 16> = |u8x16|::saturating_sub(@u8a, @u8b);
    let u8_chain: |simd|::Lanes<u8, 16> = |u8x16|::saturating_sub(@u8_add, @u8b);
    let ok_u8: bool8 =
        u8_add.values[0] == 255u8 && u8_add.values[1] == 40u8 && u8_add.values[4] == 200u8
        && u8_add.values[5] == 255u8 && u8_add.values[7] == 255u8
        && u8_sub.values[0] == 230u8 && u8_sub.values[1] == 0u8 && u8_sub.values[2] == 0u8
        && u8_sub.values[3] == 254u8 && u8_sub.values[6] == 0u8 && u8_sub.values[11] == 0u8
        && u8_chain.values[1] == 10u8 && u8_chain.values[4] == 100u8;

    // 2. i8x16 saturating add/sub (vpaddsb / vpsubsb) + signed clamp extremes
    let i8a: |simd|::Lanes<i8, 16> = |i8x16|::load(@[
        120i8, -120i8, 127i8, -128i8, 10i8, -10i8, 0i8, 50i8,
        -50i8, 100i8, -100i8, 1i8, -1i8, 64i8, -64i8, 127i8
    ]);
    let i8b: |simd|::Lanes<i8, 16> = |i8x16|::load(@[
        20i8, -20i8, 1i8, -1i8, 25i8, 25i8, 0i8, -100i8,
        100i8, 100i8, -100i8, 127i8, -128i8, 64i8, -65i8, -128i8
    ]);
    let i8_add: |simd|::Lanes<i8, 16> = |i8x16|::saturating_add(@i8a, @i8b);
    let i8_sub: |simd|::Lanes<i8, 16> = |i8x16|::saturating_sub(@i8a, @i8b);
    let ok_i8: bool8 =
        i8_add.values[0] == 127i8 && i8_add.values[1] == -128i8
        && i8_add.values[2] == 127i8 && i8_add.values[3] == -128i8
        && i8_add.values[4] == 35i8 && i8_add.values[5] == 15i8
        && i8_sub.values[0] == 100i8 && i8_sub.values[7] == 127i8
        && i8_sub.values[8] == -128i8 && i8_sub.values[15] == 127i8;

    // 3. i16x8 saturating add/sub (vpaddsw / vpsubsw)
    let i16a: |simd|::Lanes<i16, 8> = |i16x8|::load(@[
        32000i16, -32000i16, 32767i16, -32768i16, 100i16, -100i16, 20000i16, -20000i16
    ]);
    let i16b: |simd|::Lanes<i16, 8> = |i16x8|::load(@[
        2000i16, -2000i16, 1i16, -1i16, 50i16, 50i16, -20000i16, 20000i16
    ]);
    let i16_add: |simd|::Lanes<i16, 8> = |i16x8|::saturating_add(@i16a, @i16b);
    let i16_sub: |simd|::Lanes<i16, 8> = |i16x8|::saturating_sub(@i16a, @i16b);
    let i16_chain: |simd|::Lanes<i16, 8> = |i16x8|::saturating_sub(@i16_add, @i16b);
    let ok_i16: bool8 =
        i16_add.values[0] == 32767i16 && i16_add.values[1] == -32768i16
        && i16_add.values[2] == 32767i16 && i16_add.values[3] == -32768i16
        && i16_add.values[4] == 150i16 && i16_sub.values[6] == 32767i16
        && i16_sub.values[7] == -32768i16 && i16_chain.values[4] == 100i16;

    // 4. u16x8 saturating add/sub (vpaddusw / vpsubusw) + hardware vpcmpeqw cmp_eq
    let u16a: |simd|::Lanes<u16, 8> = |u16x8|::load(@[
        65000u16, 100u16, 0u16, 65535u16, 1000u16, 500u16, 42u16, 30000u16
    ]);
    let u16b: |simd|::Lanes<u16, 8> = |u16x8|::load(@[
        1000u16, 250u16, 1u16, 1u16, 1000u16, 500u16, 42u16, 40000u16
    ]);
    let u16_add: |simd|::Lanes<u16, 8> = |u16x8|::saturating_add(@u16a, @u16b);
    let u16_sub: |simd|::Lanes<u16, 8> = |u16x8|::saturating_sub(@u16a, @u16b);
    let u16_eq: |mask|::Mask<u16, 8> = |u16x8|::cmp_eq(@u16a, @u16b);
    // Equal lanes: 4, 5, 6 => 0b0111_0000 = 112
    let ok_u16: bool8 =
        u16_add.values[0] == 65535u16 && u16_add.values[1] == 350u16
        && u16_add.values[7] == 65535u16 && u16_sub.values[0] == 64000u16
        && u16_sub.values[1] == 0u16 && u16_sub.values[2] == 0u16
        && u16_sub.values[4] == 0u16 && |mask|::to_bitmask_u16x8(@u16_eq) == 112u64;

    // 5. Per-architecture x86_64 and aarch64 saturating wrappers
    let xb_a: |x86|::M128i = |x86|::mm_set1_epi8(-100i8);
    let xb_b: |x86|::M128i = |x86|::mm_set1_epi8(-50i8);
    let x_adds_u8: |x86|::M128i = |x86_sse2|::mm_adds_epu8(@xb_a, @xb_b);
    let x_subs_u8: |x86|::M128i = |x86_sse2|::mm_subs_epu8(@xb_a, @xb_b);
    let x_adds_i8: |x86|::M128i = |x86_sse2|::mm_adds_epi8(@xb_a, @xb_b);
    let x_subs_i8: |x86|::M128i = |x86_sse2|::mm_subs_epi8(@xb_a, @xb_b);

    let xw_a: |x86|::M128i = |x86|::mm_set1_epi16(30000i16);
    let xw_b: |x86|::M128i = |x86|::mm_set1_epi16(10000i16);
    let x_adds_i16: |x86|::M128i = |x86_sse2|::mm_adds_epi16(@xw_a, @xw_b);
    let x_subs_i16: |x86|::M128i = |x86_sse2|::mm_subs_epi16(@xw_b, @xw_a);
    let x_adds_u16: |x86|::M128i = |x86_sse2|::mm_adds_epu16(@xw_a, @xw_b);
    let x_subs_u16: |x86|::M128i = |x86_sse2|::mm_subs_epu16(@xw_b, @xw_a);

    let au8a: |arm|::Uint8x16 = |arm|::vdupq_n_u8(200u8);
    let au8b: |arm|::Uint8x16 = |arm|::vdupq_n_u8(100u8);
    let a_qadd_u8: |arm|::Uint8x16 = |arm_neon|::vqaddq_u8(@au8a, @au8b);
    let a_qsub_u8: |arm|::Uint8x16 = |arm_neon|::vqsubq_u8(@au8b, @au8a);

    let as8a: |arm|::Int8x16 = |arm|::vdupq_n_s8(-100i8);
    let as8b: |arm|::Int8x16 = |arm|::vdupq_n_s8(-50i8);
    let a_qadd_s8: |arm|::Int8x16 = |arm_neon|::vqaddq_s8(@as8a, @as8b);
    let a_qsub_s8: |arm|::Int8x16 = |arm_neon|::vqsubq_s8(@as8a, @as8b);

    let as16a: |arm|::Int16x8 = |arm|::vdupq_n_s16(30000i16);
    let as16b: |arm|::Int16x8 = |arm|::vdupq_n_s16(10000i16);
    let a_qadd_s16: |arm|::Int16x8 = |arm_neon|::vqaddq_s16(@as16a, @as16b);
    let a_qsub_s16: |arm|::Int16x8 = |arm_neon|::vqsubq_s16(@as16b, @as16a);

    let au16a: |arm|::Uint16x8 = |arm|::vdupq_n_u16(50000u16);
    let au16b: |arm|::Uint16x8 = |arm|::vdupq_n_u16(30000u16);
    let a_qadd_u16: |arm|::Uint16x8 = |arm_neon|::vqaddq_u16(@au16a, @au16b);
    let a_qsub_u16: |arm|::Uint16x8 = |arm_neon|::vqsubq_u16(@au16b, @au16a);

    let ok_arch: bool8 =
        x_adds_u8.bytes[0] == 255u8 && x_subs_u8.bytes[0] == 0u8
        && x_adds_i8.bytes[0] == 128u8 && x_subs_i8.bytes[0] == 206u8
        && x_adds_i16.bytes[0] == 255u8 && x_adds_i16.bytes[1] == 127u8
        && x_subs_i16.bytes[0] == 224u8 && x_subs_i16.bytes[1] == 177u8
        && x_adds_u16.bytes[0] == 64u8 && x_adds_u16.bytes[1] == 156u8
        && x_subs_u16.bytes[0] == 0u8 && x_subs_u16.bytes[1] == 0u8
        && a_qadd_u8.lanes[0] == 255u8 && a_qsub_u8.lanes[0] == 0u8
        && a_qadd_s8.lanes[0] == -128i8 && a_qsub_s8.lanes[0] == -50i8
        && a_qadd_s16.lanes[0] == 32767i16 && a_qsub_s16.lanes[0] == -20000i16
        && a_qadd_u16.lanes[0] == 65535u16 && a_qsub_u16.lanes[0] == 0u16;

    let ok: bool8 = ok_u8 && ok_i8 && ok_i16 && ok_u16 && ok_arch;
    transition ok {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_silent_return_under_each_selection(source);

    for selected in SELECTIONS {
        let scratch = selected_project_source(source, selected);
        let build = scratch.path().join("build.omg");
        let base = fs::read_to_string(&build).unwrap();
        for target in ["linux_x86_64", "linux_arm64"] {
            let build_source = base
                .lines()
                .filter(|line| !line.contains("Build::bind(") || line.contains(target))
                .collect::<Vec<_>>()
                .join("\n");
            fs::write(&build, build_source).unwrap();
            let (output, report) =
                observations::run(&scratch, &["build", "--target", target], &["build.omg"]);
            assert!(
                output.status.success(),
                "{target} build ({selected:?}): {report}"
            );
        }
    }
}

#[test]
fn hardware_minmax_128bit_integer_ops_match_psi_and_native() {
    let source = r#"
use {hardware}/simd/simd.omg as simd;
use {hardware}/simd/i8x16.omg as i8x16;
use {hardware}/simd/u16x8.omg as u16x8;
use {hardware}/simd/i32x4.omg as i32x4;
use {hardware}/simd/u32x4.omg as u32x4;
use {hardware}/x86_64/sse4_1.omg as x86_sse4_1;
use {hardware}/x86_64/x86_64.omg as x86;
use {hardware}/aarch64/aarch64.omg as arm;
use {hardware}/aarch64/neon.omg as arm_neon;

use {omega}/language/core/hardware/x86_64.omg as cpu;

public machine main() crashes? Trap {
    // 1. i8x16 signed min/max (vpminsb / vpmaxsb) + chained reg promotion
    let i8a: |simd|::Lanes<i8, 16> = |i8x16|::load(@[
        -128i8, 127i8, -1i8, 0i8, 50i8, -50i8, 10i8, -10i8,
        127i8, -128i8, 1i8, -1i8, 42i8, -42i8, 0i8, 100i8
    ]);
    let i8b: |simd|::Lanes<i8, 16> = |i8x16|::load(@[
        127i8, -128i8, 1i8, -1i8, -50i8, 50i8, 20i8, -20i8,
        0i8, 0i8, 1i8, -1i8, -42i8, 42i8, -100i8, -100i8
    ]);
    let i8_lo: |simd|::Lanes<i8, 16> = |i8x16|::min(@i8a, @i8b);
    let i8_hi: |simd|::Lanes<i8, 16> = |i8x16|::max(@i8a, @i8b);
    let i8_chain: |simd|::Lanes<i8, 16> = |i8x16|::min(@i8_hi, @i8a);
    let ok_i8: bool8 =
        i8_lo.values[0] == -128i8 && i8_lo.values[1] == -128i8
        && i8_lo.values[2] == -1i8 && i8_lo.values[3] == -1i8
        && i8_lo.values[4] == -50i8 && i8_lo.values[7] == -20i8
        && i8_hi.values[0] == 127i8 && i8_hi.values[1] == 127i8
        && i8_hi.values[8] == 127i8 && i8_hi.values[9] == 0i8
        && i8_hi.values[15] == 100i8 && i8_chain.values[4] == 50i8;

    // 2. u16x8 unsigned min/max (vpminuw / vpmaxuw) including values > 32767
    let u16a: |simd|::Lanes<u16, 8> = |u16x8|::load(@[
        0u16, 65535u16, 32767u16, 32768u16, 50000u16, 100u16, 40000u16, 12345u16
    ]);
    let u16b: |simd|::Lanes<u16, 8> = |u16x8|::load(@[
        65535u16, 0u16, 32768u16, 32767u16, 10000u16, 40000u16, 40000u16, 54321u16
    ]);
    let u16_lo: |simd|::Lanes<u16, 8> = |u16x8|::min(@u16a, @u16b);
    let u16_hi: |simd|::Lanes<u16, 8> = |u16x8|::max(@u16a, @u16b);
    let ok_u16: bool8 =
        u16_lo.values[0] == 0u16 && u16_lo.values[1] == 0u16
        && u16_lo.values[2] == 32767u16 && u16_lo.values[3] == 32767u16
        && u16_lo.values[4] == 10000u16 && u16_hi.values[0] == 65535u16
        && u16_hi.values[2] == 32768u16 && u16_hi.values[4] == 50000u16
        && u16_hi.values[7] == 54321u16;

    // 3. i32x4 signed min/max (vpminsd / vpmaxsd) + chained reg promotion
    let i32a: |simd|::Lanes<i32, 4> = |i32x4|::load(@[-2147483648i32, 2147483647i32, -5i32, 1000i32]);
    let i32b: |simd|::Lanes<i32, 4> = |i32x4|::load(@[2147483647i32, -2147483648i32, 5i32, -1000i32]);
    let i32_lo: |simd|::Lanes<i32, 4> = |i32x4|::min(@i32a, @i32b);
    let i32_hi: |simd|::Lanes<i32, 4> = |i32x4|::max(@i32a, @i32b);
    let i32_chain: |simd|::Lanes<i32, 4> = |i32x4|::max(@i32_lo, @i32a);
    let ok_i32: bool8 =
        i32_lo.values[0] == -2147483648i32 && i32_lo.values[1] == -2147483648i32
        && i32_lo.values[2] == -5i32 && i32_lo.values[3] == -1000i32
        && i32_hi.values[0] == 2147483647i32 && i32_hi.values[1] == 2147483647i32
        && i32_hi.values[2] == 5i32 && i32_hi.values[3] == 1000i32
        && i32_chain.values[3] == 1000i32;

    // 4. u32x4 unsigned min/max (vpminud / vpmaxud) including values > 2^31 - 1
    let u32a: |simd|::Lanes<u32, 4> = |u32x4|::load(@[0u32, 4294967295u32, 2147483647u32, 3000000000u32]);
    let u32b: |simd|::Lanes<u32, 4> = |u32x4|::load(@[4294967295u32, 1u32, 2147483648u32, 1000000000u32]);
    let u32_lo: |simd|::Lanes<u32, 4> = |u32x4|::min(@u32a, @u32b);
    let u32_hi: |simd|::Lanes<u32, 4> = |u32x4|::max(@u32a, @u32b);
    let ok_u32: bool8 =
        u32_lo.values[0] == 0u32 && u32_lo.values[1] == 1u32
        && u32_lo.values[2] == 2147483647u32 && u32_lo.values[3] == 1000000000u32
        && u32_hi.values[0] == 4294967295u32 && u32_hi.values[1] == 4294967295u32
        && u32_hi.values[2] == 2147483648u32 && u32_hi.values[3] == 3000000000u32;

    // 5. Per-architecture x86_64 SSE4.1 and aarch64 NEON min/max wrappers
    let as8a: |arm|::Int8x16 = |arm|::vdupq_n_s8(-10i8);
    let as8b: |arm|::Int8x16 = |arm|::vdupq_n_s8(5i8);
    let a_min_s8: |arm|::Int8x16 = |arm_neon|::vminq_s8(@as8a, @as8b);
    let a_max_s8: |arm|::Int8x16 = |arm_neon|::vmaxq_s8(@as8a, @as8b);

    let au16a: |arm|::Uint16x8 = |arm|::vdupq_n_u16(65535u16);
    let au16b: |arm|::Uint16x8 = |arm|::vdupq_n_u16(100u16);
    let a_min_u16: |arm|::Uint16x8 = |arm_neon|::vminq_u16(@au16a, @au16b);
    let a_max_u16: |arm|::Uint16x8 = |arm_neon|::vmaxq_u16(@au16a, @au16b);

    let as32a: |arm|::Int32x4 = |arm|::vdupq_n_s32(-1i32);
    let as32b: |arm|::Int32x4 = |arm|::vdupq_n_s32(7i32);
    let a_min_s32: |arm|::Int32x4 = |arm_neon|::vminq_s32(@as32a, @as32b);
    let a_max_s32: |arm|::Int32x4 = |arm_neon|::vmaxq_s32(@as32a, @as32b);

    let au32a: |arm|::Uint32x4 = |arm|::vdupq_n_u32(4294967295u32);
    let au32b: |arm|::Uint32x4 = |arm|::vdupq_n_u32(7u32);
    let a_min_u32: |arm|::Uint32x4 = |arm_neon|::vminq_u32(@au32a, @au32b);
    let a_max_u32: |arm|::Uint32x4 = |arm_neon|::vmaxq_u32(@au32a, @au32b);

    let ok_arch: bool8 =
        a_min_s8.lanes[0] == -10i8 && a_max_s8.lanes[0] == 5i8
        && a_min_u16.lanes[0] == 100u16 && a_max_u16.lanes[0] == 65535u16
        && a_min_s32.lanes[0] == -1i32 && a_max_s32.lanes[0] == 7i32
        && a_min_u32.lanes[0] == 7u32 && a_max_u32.lanes[0] == 4294967295u32;

    let ok: bool8 = ok_i8 && ok_u16 && ok_i32 && ok_u32 && ok_arch;
    check_x86();
    transition ok {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}

machine check_x86() crashes? Trap {
    match |cpu|::cpu_supports(|cpu|::Feature::Sse4_1) {
        true -> exercise(),
        false -> unavailable()
    };
    machine unavailable() {}
}

machine exercise()
    requires |cpu|::cpu_supports(|cpu|::Feature::Sse4_1)
    crashes? Trap
{
    let xb_a: |x86|::M128i = |x86|::mm_set1_epi8(-10i8);
    let xb_b: |x86|::M128i = |x86|::mm_set1_epi8(5i8);
    let x_min_i8: |x86|::M128i = |x86_sse4_1|::mm_min_epi8(@xb_a, @xb_b);
    let x_max_i8: |x86|::M128i = |x86_sse4_1|::mm_max_epi8(@xb_a, @xb_b);

    let xw_a: |x86|::M128i = |x86|::mm_set1_epi16(-1i16); // 65535u16
    let xw_b: |x86|::M128i = |x86|::mm_set1_epi16(100i16);
    let x_min_u16: |x86|::M128i = |x86_sse4_1|::mm_min_epu16(@xw_a, @xw_b);
    let x_max_u16: |x86|::M128i = |x86_sse4_1|::mm_max_epu16(@xw_a, @xw_b);

    let xd_a: |x86|::M128i = |x86|::mm_set1_epi32(-1i32); // 0xFFFF_FFFFu32
    let xd_b: |x86|::M128i = |x86|::mm_set1_epi32(7i32);
    let x_min_i32: |x86|::M128i = |x86_sse4_1|::mm_min_epi32(@xd_a, @xd_b);
    let x_max_i32: |x86|::M128i = |x86_sse4_1|::mm_max_epi32(@xd_a, @xd_b);
    let x_min_u32: |x86|::M128i = |x86_sse4_1|::mm_min_epu32(@xd_a, @xd_b);
    let x_max_u32: |x86|::M128i = |x86_sse4_1|::mm_max_epu32(@xd_a, @xd_b);
    let ok: bool8 =
        x_min_i8.bytes[0] == 246u8 && x_max_i8.bytes[0] == 5u8
        && x_min_u16.bytes[0] == 100u8 && x_min_u16.bytes[1] == 0u8
        && x_max_u16.bytes[0] == 255u8 && x_max_u16.bytes[1] == 255u8
        && x_min_i32.bytes[0] == 255u8 && x_max_i32.bytes[0] == 7u8
        && x_min_u32.bytes[0] == 7u8 && x_max_u32.bytes[0] == 255u8;
    transition ok {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_silent_return_under_each_selection(source);

    for selected in SELECTIONS {
        let scratch = selected_project_source(source, selected);
        let build = scratch.path().join("build.omg");
        let base = fs::read_to_string(&build).unwrap();
        for target in ["linux_x86_64", "linux_arm64"] {
            let build_source = base
                .lines()
                .filter(|line| !line.contains("Build::bind(") || line.contains(target))
                .collect::<Vec<_>>()
                .join("\n");
            fs::write(&build, build_source).unwrap();
            let (output, report) =
                observations::run(&scratch, &["build", "--target", target], &["build.omg"]);
            assert!(
                output.status.success(),
                "{target} build ({selected:?}): {report}"
            );
        }
    }
}

#[test]
fn hardware_avg_mulhuw_maddwd_cmp64_ops_match_psi_and_native() {
    let source = r#"
use {hardware}/simd/simd.omg as simd;
use {hardware}/simd/mask.omg as mask;
use {hardware}/simd/u8x8.omg as u8x8;
use {hardware}/simd/u8x16.omg as u8x16;
use {hardware}/simd/u16x8.omg as u16x8;
use {hardware}/simd/i16x8.omg as i16x8;
use {hardware}/simd/u64x2.omg as u64x2;
use {hardware}/simd/i64x2.omg as i64x2;
use {hardware}/x86_64/sse2.omg as x86_sse2;
use {hardware}/x86_64/sse4_1.omg as x86_sse4_1;
use {hardware}/x86_64/sse4_2.omg as x86_sse4_2;
use {hardware}/x86_64/x86_64.omg as x86;
use {hardware}/aarch64/aarch64.omg as arm;
use {hardware}/aarch64/neon.omg as arm_neon;

use {omega}/language/core/hardware/x86_64.omg as cpu;

public machine main() crashes? Trap {
    // 1. u8x16::avg (vpavgb / urhadd.16b) including 255+255=255 and odd sums rounding up
    let u8a: |simd|::Lanes<u8, 16> = |u8x16|::load(@[
        0u8, 1u8, 255u8, 254u8, 100u8, 10u8, 128u8, 127u8,
        0u8, 255u8, 3u8, 4u8, 200u8, 50u8, 1u8, 250u8
    ]);
    let u8b: |simd|::Lanes<u8, 16> = |u8x16|::load(@[
        0u8, 0u8, 255u8, 255u8, 101u8, 20u8, 128u8, 128u8,
        255u8, 0u8, 4u8, 4u8, 200u8, 51u8, 2u8, 255u8
    ]);
    let u8_avg: |simd|::Lanes<u8, 16> = |u8x16|::avg(@u8a, @u8b);
    let u8_chain: |simd|::Lanes<u8, 16> = |u8x16|::avg(@u8_avg, @u8b);
    let u8x8_a: |simd|::Lanes<u8, 8> = |u8x8|::load(@[0u8, 1u8, 255u8, 254u8, 100u8, 10u8, 128u8, 127u8]);
    let u8x8_b: |simd|::Lanes<u8, 8> = |u8x8|::load(@[0u8, 0u8, 255u8, 255u8, 101u8, 20u8, 128u8, 128u8]);
    let u8x8_avg: |simd|::Lanes<u8, 8> = |u8x8|::avg(@u8x8_a, @u8x8_b);
    let u8x8_raw: [u8; 8] = |u8x16|::avg_u8x8(@u8x8_avg.values, @u8x8_b.values);
    let ok_u8: bool8 =
        u8_avg.values[0] == 0u8 && u8_avg.values[1] == 1u8
        && u8_avg.values[2] == 255u8 && u8_avg.values[3] == 255u8
        && u8_avg.values[4] == 101u8 && u8_avg.values[5] == 15u8
        && u8_avg.values[8] == 128u8 && u8_chain.values[5] == 18u8
        && u8x8_avg.values[0] == 0u8 && u8x8_avg.values[1] == 1u8
        && u8x8_avg.values[2] == 255u8 && u8x8_avg.values[3] == 255u8
        && u8x8_avg.values[4] == 101u8 && u8x8_avg.values[5] == 15u8
        && u8x8_avg.values[6] == 128u8 && u8x8_avg.values[7] == 128u8
        && u8x8_raw[5] == 18u8;

    // 2. u16x8::avg (vpavgw) and u16x8::mul_high (vpmulhuw)
    let u16a: |simd|::Lanes<u16, 8> = |u16x8|::load(@[
        0u16, 65535u16, 65534u16, 32768u16, 40000u16, 1000u16, 50000u16, 65535u16
    ]);
    let u16b: |simd|::Lanes<u16, 8> = |u16x8|::load(@[
        1u16, 65535u16, 65535u16, 32768u16, 50000u16, 2000u16, 2u16, 2u16
    ]);
    let u16_avg: |simd|::Lanes<u16, 8> = |u16x8|::avg(@u16a, @u16b);
    let u16_hi: |simd|::Lanes<u16, 8> = |u16x8|::mul_high(@u16a, @u16b);
    let u16_chain: |simd|::Lanes<u16, 8> = |u16x8|::avg(@u16_avg, @u16_hi);
    // 65535*65535 = 4294836225 >> 16 = 65534
    // 65534*65535 = 4294770690 >> 16 = 65533
    // 32768*32768 = 1073741824 >> 16 = 16384
    // 40000*50000 = 2000000000 >> 16 = 30517
    // 50000*2     = 100000     >> 16 = 1
    let ok_u16: bool8 =
        u16_avg.values[0] == 1u16 && u16_avg.values[1] == 65535u16
        && u16_avg.values[2] == 65535u16 && u16_avg.values[3] == 32768u16
        && u16_avg.values[4] == 45000u16
        && u16_hi.values[0] == 0u16 && u16_hi.values[1] == 65534u16
        && u16_hi.values[2] == 65533u16 && u16_hi.values[3] == 16384u16
        && u16_hi.values[4] == 30517u16 && u16_hi.values[6] == 1u16
        && u16_chain.values[3] == 24576u16;

    // 3. i16x8::madd_i32 (vpmaddwd) including the (-32768,-32768) wrapping corner case
    let i16a: |simd|::Lanes<i16, 8> = |i16x8|::load(@[
        -32768i16, -32768i16, 100i16, -200i16, 32767i16, 1i16, -1000i16, 500i16
    ]);
    let i16b: |simd|::Lanes<i16, 8> = |i16x8|::load(@[
        -32768i16, -32768i16, 300i16, 400i16, 2i16, -32768i16, -3i16, 7i16
    ]);
    let madd: |simd|::Lanes<i32, 4> = |i16x8|::madd_i32(@i16a, @i16b);
    // pair 0: (-32768)*(-32768) + (-32768)*(-32768) = 2^31 wraps to -2147483648
    // pair 1: 100*300 + (-200)*400 = 30000 - 80000 = -50000
    // pair 2: 32767*2 + 1*(-32768) = 65534 - 32768 = 32766
    // pair 3: (-1000)*(-3) + 500*7 = 3000 + 3500 = 6500
    let ok_madd: bool8 =
        madd.values[0] == -2147483648i32
        && madd.values[1] == -50000i32
        && madd.values[2] == 32766i32
        && madd.values[3] == 6500i32;

    // 4. u64x2::cmp_eq (vpcmpeqq) and i64x2::cmp_eq / cmp_gt (vpcmpeqq / vpcmpgtq)
    let u64a: |simd|::Lanes<u64, 2> = |u64x2|::load(@[0x1122334455667788u64, 42u64]);
    let u64b: |simd|::Lanes<u64, 2> = |u64x2|::load(@[0x1122334455667788u64, 43u64]);
    let u64_eq: |mask|::Mask<u64, 2> = |u64x2|::cmp_eq(@u64a, @u64b);

    let i64a: |simd|::Lanes<i64, 2> = |i64x2|::load(@[-5i64, 1000000000000i64]);
    let i64b: |simd|::Lanes<i64, 2> = |i64x2|::load(@[5i64, -1000000000000i64]);
    let i64_gt: |mask|::Mask<u64, 2> = |i64x2|::cmp_gt(@i64a, @i64b);
    let i64_eq: |mask|::Mask<u64, 2> = |i64x2|::cmp_eq(@i64a, @i64a);
    let ok_64: bool8 =
        |mask|::to_bitmask_u64x2(@u64_eq) == 1u64
        && |mask|::to_bitmask_u64x2(@i64_gt) == 2u64
        && |mask|::to_bitmask_u64x2(@i64_eq) == 3u64;

    // 5. Per-architecture x86_64 and aarch64 wrappers
    let au8a: |arm|::Uint8x16 = |arm|::vdupq_n_u8(10u8);
    let au8b: |arm|::Uint8x16 = |arm|::vdupq_n_u8(11u8);
    let a_avg8: |arm|::Uint8x16 = |arm_neon|::vrhaddq_u8(@au8a, @au8b);

    let au16a: |arm|::Uint16x8 = |arm|::vdupq_n_u16(40000u16);
    let au16b: |arm|::Uint16x8 = |arm|::vdupq_n_u16(50000u16);
    let a_avg16: |arm|::Uint16x8 = |arm_neon|::vrhaddq_u16(@au16a, @au16b);
    let a_mulhu: |arm|::Uint16x8 = |arm_neon|::vmulhq_u16(@au16a, @au16b);

    let as16a: |arm|::Int16x8 = |arm|::vdupq_n_s16(100i16);
    let as16b: |arm|::Int16x8 = |arm|::vdupq_n_s16(3i16);
    let a_madd: |arm|::Int32x4 = |arm_neon|::vmadd_s16_s32(@as16a, @as16b);

    let as64a: |arm|::Int64x2 = |arm|::vdupq_n_s64(5i64);
    let as64b: |arm|::Int64x2 = |arm|::vdupq_n_s64(-5i64);
    let a_eq64: |arm|::Uint64x2 = |arm_neon|::vceqq_s64(@as64a, @as64a);
    let a_gt64: |arm|::Uint64x2 = |arm_neon|::vcgtq_s64(@as64a, @as64b);

    // 1000*2001 = 2001000 >> 16 = 30; madd = 4002000 = 0x003D_10D0 (le bytes 0xD0=208, 0x10=16)
    let ok_arch: bool8 =
        a_avg8.lanes[0] == 11u8 && a_avg16.lanes[0] == 45000u16
        && a_mulhu.lanes[0] == 30517u16 && a_madd.lanes[0] == 600i32
        && a_eq64.lanes[0] == 18446744073709551615u64
        && a_gt64.lanes[0] == 18446744073709551615u64;

    let ok: bool8 = ok_u8 && ok_u16 && ok_madd && ok_64 && ok_arch;
    check_x86();
    transition ok {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}

machine check_x86() crashes? Trap {
    match |cpu|::cpu_supports(|cpu|::Feature::Sse4_1) &&
        |cpu|::cpu_supports(|cpu|::Feature::Sse4_2) {
        true -> exercise(),
        false -> unavailable()
    };
    machine unavailable() {}
}

machine exercise()
    requires |cpu|::cpu_supports(|cpu|::Feature::Sse4_1) &&
        |cpu|::cpu_supports(|cpu|::Feature::Sse4_2)
    crashes? Trap
{
    let xb1: |x86|::M128i = |x86|::mm_set1_epi8(10i8);
    let xb2: |x86|::M128i = |x86|::mm_set1_epi8(11i8);
    let x_avg8: |x86|::M128i = |x86_sse2|::mm_avg_epu8(@xb1, @xb2);

    let xw1: |x86|::M128i = |x86|::mm_set1_epi16(1000i16);
    let xw2: |x86|::M128i = |x86|::mm_set1_epi16(2001i16);
    let x_avg16: |x86|::M128i = |x86_sse2|::mm_avg_epu16(@xw1, @xw2);
    let x_mulhu: |x86|::M128i = |x86_sse2|::mm_mulhi_epu16(@xw1, @xw2);
    let x_madd: |x86|::M128i = |x86_sse2|::mm_madd_epi16(@xw1, @xw2);

    let xq1: |x86|::M128i = |x86|::mm_set1_epi64x(-1i64);
    let xq2: |x86|::M128i = |x86|::mm_set1_epi64x(0i64);
    let x_eq64: |x86|::M128i = |x86_sse4_1|::mm_cmpeq_epi64(@xq1, @xq1);
    let x_gt64: |x86|::M128i = |x86_sse4_2|::mm_cmpgt_epi64(@xq2, @xq1);
    let ok: bool8 =
        x_avg8.bytes[0] == 11u8
        && x_avg16.bytes[0] == 221u8 && x_avg16.bytes[1] == 5u8 // 1501 = 0x05DD
        && x_mulhu.bytes[0] == 30u8 && x_mulhu.bytes[1] == 0u8
        && x_madd.bytes[0] == 208u8 && x_madd.bytes[1] == 16u8
        && x_eq64.bytes[0] == 255u8 && x_gt64.bytes[0] == 255u8;
    transition ok {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_silent_return_under_each_selection(source);

    for selected in SELECTIONS {
        let scratch = selected_project_source(source, selected);
        let build = scratch.path().join("build.omg");
        let base = fs::read_to_string(&build).unwrap();
        for target in ["linux_x86_64", "linux_arm64"] {
            let build_source = base
                .lines()
                .filter(|line| !line.contains("Build::bind(") || line.contains(target))
                .collect::<Vec<_>>()
                .join("\n");
            fs::write(&build, build_source).unwrap();
            let (output, report) =
                observations::run(&scratch, &["build", "--target", target], &["build.omg"]);
            assert!(
                output.status.success(),
                "{target} build ({selected:?}): {report}"
            );
        }
    }
}

#[test]
fn hardware_vsqrtps_vsqrtpd_ops_match_psi_and_native() {
    let source = r#"
use {omega}/language/core/float/float.omg as flt;
use {hardware}/simd/simd.omg as simd;
use {hardware}/simd/f32x4.omg as f32x4;
use {hardware}/simd/f64x2.omg as f64x2;
use {hardware}/x86_64/sse2.omg as x86_sse2;
use {hardware}/x86_64/x86_64.omg as x86;
use {hardware}/aarch64/aarch64.omg as arm;
use {hardware}/aarch64/neon.omg as arm_neon;

public machine main() crashes? Trap {
    // 1. Portable f32x4::sqrt (exact squares, IEEE-754 rounding of sqrt(2), signed -0.0)
    let neg_zero_f32: f32 = |flt|::from_bits(0x80000000u32);
    let a32: |simd|::Lanes<f32, 4> = |f32x4|::load(@[0.0f32, 4.0f32, 2.0f32, neg_zero_f32]);
    let s32: |simd|::Lanes<f32, 4> = |f32x4|::sqrt(@a32);
    // Chained op to exercise promoted register forms: sqrt(sqrt([16, 81, 256, 625])) = [2, 3, 4, 5]
    let p32: |simd|::Lanes<f32, 4> = |f32x4|::load(@[16.0f32, 81.0f32, 256.0f32, 625.0f32]);
    let c32_mid: |simd|::Lanes<f32, 4> = |f32x4|::sqrt(@p32);
    let c32: |simd|::Lanes<f32, 4> = |f32x4|::sqrt(@c32_mid);

    let ok_f32: bool8 =
        |flt|::to_bits(s32.values[0]) == 0x00000000u32
        && s32.values[1] == 2.0f32
        && |flt|::to_bits(s32.values[2]) == 0x3fb504f3u32
        && |flt|::to_bits(s32.values[3]) == 0x80000000u32
        && c32.values[0] == 2.0f32
        && c32.values[1] == 3.0f32
        && c32.values[2] == 4.0f32
        && c32.values[3] == 5.0f32;

    // 2. Portable f64x2::sqrt (exact, IEEE-754 rounding of sqrt(2), signed -0.0, chained)
    let neg_zero_f64: f64 = |flt|::from_bits(0x8000000000000000u64);
    let a64: |simd|::Lanes<f64, 2> = |f64x2|::load(@[2.0f64, neg_zero_f64]);
    let s64: |simd|::Lanes<f64, 2> = |f64x2|::sqrt(@a64);
    let p64: |simd|::Lanes<f64, 2> = |f64x2|::load(@[16.0f64, 81.0f64]);
    let c64_mid: |simd|::Lanes<f64, 2> = |f64x2|::sqrt(@p64);
    let c64: |simd|::Lanes<f64, 2> = |f64x2|::sqrt(@c64_mid);

    let ok_f64: bool8 =
        |flt|::to_bits(s64.values[0]) == 0x3ff6a09e667f3bcdu64
        && |flt|::to_bits(s64.values[1]) == 0x8000000000000000u64
        && c64.values[0] == 2.0f64
        && c64.values[1] == 3.0f64;

    // 3. Per-architecture wrappers: x86_64 mm_sqrt_ps / mm_sqrt_pd and aarch64 vsqrtq_f32 / vsqrtq_f64
    let x32_in: |x86|::M128 = |x86|::M128 { lanes: [1.0f32, 9.0f32, 25.0f32, 0.25f32] };
    let x32: |x86|::M128 = |x86_sse2|::mm_sqrt_ps(@x32_in);
    let x64_in: |x86|::M128d = |x86|::M128d { lanes: [2.25f64, 49.0f64] };
    let x64: |x86|::M128d = |x86_sse2|::mm_sqrt_pd(@x64_in);

    let r32_in: |arm|::Float32x4 = |arm|::Float32x4 { lanes: [1.0f32, 9.0f32, 25.0f32, 0.25f32] };
    let r32: |arm|::Float32x4 = |arm_neon|::vsqrtq_f32(@r32_in);
    let r64_in: |arm|::Float64x2 = |arm|::Float64x2 { lanes: [2.25f64, 49.0f64] };
    let r64: |arm|::Float64x2 = |arm_neon|::vsqrtq_f64(@r64_in);

    let ok_arch: bool8 =
        x32.lanes[0] == 1.0f32
        && x32.lanes[1] == 3.0f32
        && x32.lanes[2] == 5.0f32
        && x32.lanes[3] == 0.5f32
        && x64.lanes[0] == 1.5f64
        && x64.lanes[1] == 7.0f64
        && r32.lanes[0] == 1.0f32
        && r32.lanes[1] == 3.0f32
        && r32.lanes[2] == 5.0f32
        && r32.lanes[3] == 0.5f32
        && r64.lanes[0] == 1.5f64
        && r64.lanes[1] == 7.0f64;

    let ok: bool8 = ok_f32 && ok_f64 && ok_arch;
    transition ok {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_silent_return_under_each_selection(source);

    for selected in SELECTIONS {
        let scratch = selected_project_source(source, selected);
        let build = scratch.path().join("build.omg");
        let base = fs::read_to_string(&build).unwrap();
        for target in ["linux_x86_64", "linux_arm64"] {
            let build_source = base
                .lines()
                .filter(|line| !line.contains("Build::bind(") || line.contains(target))
                .collect::<Vec<_>>()
                .join("\n");
            fs::write(&build, build_source).unwrap();
            let (output, report) =
                observations::run(&scratch, &["build", "--target", target], &["build.omg"]);
            assert!(
                output.status.success(),
                "{target} build ({selected:?}): {report}"
            );
        }
    }
}

#[test]
fn hardware_16bit_64bit_shift_ops_match_psi_and_native() {
    let signed_words: [i16; 8] = [-32768, -1, 0, 1, 0x1234, -4660, 32767, -2];
    let unsigned_words: [u16; 8] = [0x8000, 0xffff, 0, 1, 0x1234, 0xedcc, 0x7fff, 0xfffe];
    let unsigned_quadwords: [u64; 2] = [0x8123_4567_89ab_cdef, 0x0fed_cba9_8765_4321];
    let signed_quadwords: [i64; 2] = [i64::MIN, -1];

    let words_left_by_four: [i16; 8] =
        signed_words.map(|lane_value| ((lane_value as u16) << 4) as i16);
    let words_right_by_four: [i16; 8] =
        signed_words.map(|lane_value| ((lane_value as u16) >> 4) as i16);
    let words_left_by_fifteen: [i16; 8] =
        signed_words.map(|lane_value| ((lane_value as u16) << 15) as i16);
    let words_right_by_fifteen: [i16; 8] =
        signed_words.map(|lane_value| ((lane_value as u16) >> 15) as i16);
    let shifted_unsigned_words: [u16; 8] = unsigned_words.map(|lane_value| (lane_value << 3) >> 2);
    let quadwords_left_by_thirteen: [u64; 2] =
        unsigned_quadwords.map(|lane_value| lane_value << 13);
    let quadwords_right_by_thirteen: [u64; 2] =
        unsigned_quadwords.map(|lane_value| lane_value >> 13);
    let quadwords_left_by_sixty_three: [u64; 2] =
        unsigned_quadwords.map(|lane_value| lane_value << 63);
    let quadwords_right_by_sixty_three: [u64; 2] =
        unsigned_quadwords.map(|lane_value| lane_value >> 63);
    let shifted_unsigned_quadwords: [u64; 2] =
        unsigned_quadwords.map(|lane_value| (lane_value << 7) >> 3);
    let signed_quadwords_left_by_one: [i64; 2] =
        signed_quadwords.map(|lane_value| ((lane_value as u64) << 1) as i64);
    let signed_quadwords_right_by_sixty_three: [i64; 2] =
        signed_quadwords.map(|lane_value| ((lane_value as u64) >> 63) as i64);

    let format_i16_lanes = |lanes: [i16; 8]| {
        format!(
            "[{}]",
            lanes
                .map(|lane_value| format!("{lane_value}i16"))
                .join(", ")
        )
    };
    let format_u16_lanes = |lanes: [u16; 8]| {
        format!(
            "[{}]",
            lanes
                .map(|lane_value| format!("{lane_value}u16"))
                .join(", ")
        )
    };
    let format_u64_lanes = |lanes: [u64; 2]| format!("[{}u64, {}u64]", lanes[0], lanes[1]);
    let format_i64_lanes = |lanes: [i64; 2]| format!("[{}i64, {}i64]", lanes[0], lanes[1]);
    let format_i16_checks = |name: &str, lanes: [i16; 8]| {
        (0..8)
            .map(|lane_index| format!("{name}[{lane_index}] == {}i16", lanes[lane_index]))
            .collect::<Vec<_>>()
            .join(" && ")
    };
    let format_u16_checks = |name: &str, lanes: [u16; 8]| {
        (0..8)
            .map(|lane_index| format!("{name}[{lane_index}] == {}u16", lanes[lane_index]))
            .collect::<Vec<_>>()
            .join(" && ")
    };
    let format_u64_checks = |name: &str, lanes: [u64; 2]| {
        format!(
            "{name}[0] == {}u64 && {name}[1] == {}u64",
            lanes[0], lanes[1]
        )
    };
    let format_i64_checks = |name: &str, lanes: [i64; 2]| {
        format!(
            "{name}[0] == {}i64 && {name}[1] == {}i64",
            lanes[0], lanes[1]
        )
    };

    let source = format!(
        r#"
use {{hardware}}/simd/simd.omg as simd;
use {{hardware}}/simd/i16x8.omg as i16x8;
use {{hardware}}/simd/u16x8.omg as u16x8;
use {{hardware}}/simd/u64x2.omg as u64x2;
use {{hardware}}/simd/i64x2.omg as i64x2;
use {{hardware}}/x86_64/sse2.omg as x86_sse2;
use {{hardware}}/x86_64/x86_64.omg as x86;
use {{hardware}}/aarch64/aarch64.omg as arm;
use {{hardware}}/aarch64/neon.omg as arm_neon;

public machine main() crashes? Trap {{
    // 1. Portable i16x8 shift_left / shift_right_logical (counts 0, 4, 15)
    let w_arr: [i16; 8] = {w_lit};
    let vw: |simd|::Lanes<i16, 8> = |i16x8|::load(@w_arr);
    let w_l0: |simd|::Lanes<i16, 8> = |i16x8|::shift_left::<0u64>(@vw);
    let w_r0: |simd|::Lanes<i16, 8> = |i16x8|::shift_right_logical::<0u64>(@vw);
    let w_l4: |simd|::Lanes<i16, 8> = |i16x8|::shift_left::<4u64>(@vw);
    let w_r4: |simd|::Lanes<i16, 8> = |i16x8|::shift_right_logical::<4u64>(@vw);
    let w_l15: |simd|::Lanes<i16, 8> = |i16x8|::shift_left::<15u64>(@vw);
    let w_r15: |simd|::Lanes<i16, 8> = |i16x8|::shift_right_logical::<15u64>(@vw);

    // 2. Portable u16x8 chained shifts (exercises register-promoted forms)
    let uw_arr: [u16; 8] = {uw_lit};
    let vuw: |simd|::Lanes<u16, 8> = |u16x8|::load(@uw_arr);
    let uw_mid: |simd|::Lanes<u16, 8> = |u16x8|::shift_left::<3u64>(@vuw);
    let uw_ch: |simd|::Lanes<u16, 8> = |u16x8|::shift_right::<2u64>(@uw_mid);

    // 3. Portable u64x2 / i64x2 shifts (counts 0, 13, 63, and chained)
    let q_arr: [u64; 2] = {q_lit};
    let vq: |simd|::Lanes<u64, 2> = |u64x2|::load(@q_arr);
    let q_l0: |simd|::Lanes<u64, 2> = |u64x2|::shift_left::<0u64>(@vq);
    let q_r0: |simd|::Lanes<u64, 2> = |u64x2|::shift_right::<0u64>(@vq);
    let q_l13: |simd|::Lanes<u64, 2> = |u64x2|::shift_left::<13u64>(@vq);
    let q_r13: |simd|::Lanes<u64, 2> = |u64x2|::shift_right::<13u64>(@vq);
    let q_l63: |simd|::Lanes<u64, 2> = |u64x2|::shift_left::<63u64>(@vq);
    let q_r63: |simd|::Lanes<u64, 2> = |u64x2|::shift_right::<63u64>(@vq);
    let q_mid: |simd|::Lanes<u64, 2> = |u64x2|::shift_left::<7u64>(@vq);
    let q_ch: |simd|::Lanes<u64, 2> = |u64x2|::shift_right::<3u64>(@q_mid);

    let iq_arr: [i64; 2] = {iq_lit};
    let viq: |simd|::Lanes<i64, 2> = |i64x2|::load(@iq_arr);
    let iq_l1: |simd|::Lanes<i64, 2> = |i64x2|::shift_left::<1u64>(@viq);
    let iq_r63: |simd|::Lanes<i64, 2> = |i64x2|::shift_right_logical::<63u64>(@viq);

    // 4. Per-architecture wrappers: x86_64 & aarch64
    let xw_bytes: |simd|::Lanes<u8, 16> = |i16x8|::to_le_bytes(@vw);
    let xw_in: |x86|::M128i = |x86|::mm_load_si128(@xw_bytes.values);
    let xw_l4_m: |x86|::M128i = |x86_sse2|::mm_slli_epi16::<4u64>(@xw_in);
    let xw_r4_m: |x86|::M128i = |x86_sse2|::mm_srli_epi16::<4u64>(@xw_in);
    let xw_l4_v: |simd|::Lanes<i16, 8> = |i16x8|::from_le_bytes(@xw_l4_m.bytes[..], 0u64);
    let xw_r4_v: |simd|::Lanes<i16, 8> = |i16x8|::from_le_bytes(@xw_r4_m.bytes[..], 0u64);
    let xw_l4: [i16; 8] = xw_l4_v.values;
    let xw_r4: [i16; 8] = xw_r4_v.values;

    let xq_bytes: |simd|::Lanes<u8, 16> = |u64x2|::to_le_bytes(@vq);
    let xq_in: |x86|::M128i = |x86|::mm_load_si128(@xq_bytes.values);
    let xq_l13_m: |x86|::M128i = |x86_sse2|::mm_slli_epi64::<13u64>(@xq_in);
    let xq_r13_m: |x86|::M128i = |x86_sse2|::mm_srli_epi64::<13u64>(@xq_in);
    let xq_l13_v: |simd|::Lanes<u64, 2> = |u64x2|::from_le_bytes(@xq_l13_m.bytes[..], 0u64);
    let xq_r13_v: |simd|::Lanes<u64, 2> = |u64x2|::from_le_bytes(@xq_r13_m.bytes[..], 0u64);
    let xq_l13: [u64; 2] = xq_l13_v.values;
    let xq_r13: [u64; 2] = xq_r13_v.values;

    let aw_in: |arm|::Int16x8 = |arm|::Int16x8 {{ lanes: w_arr }};
    let aw_l4: |arm|::Int16x8 = |arm_neon|::vshlq_n_s16::<4u64>(@aw_in);
    let auw_in: |arm|::Uint16x8 = |arm|::Uint16x8 {{ lanes: uw_arr }};
    let auw_mid: |arm|::Uint16x8 = |arm_neon|::vshlq_n_u16::<3u64>(@auw_in);
    let auw_ch: |arm|::Uint16x8 = |arm_neon|::vshrq_n_u16::<2u64>(@auw_mid);
    let aq_in: |arm|::Uint64x2 = |arm|::Uint64x2 {{ lanes: q_arr }};
    let aq_l13: |arm|::Uint64x2 = |arm_neon|::vshlq_n_u64::<13u64>(@aq_in);
    let aq_r13: |arm|::Uint64x2 = |arm_neon|::vshrq_n_u64::<13u64>(@aq_in);
    let aiq_in: |arm|::Int64x2 = |arm|::Int64x2 {{ lanes: iq_arr }};
    let aiq_l1: |arm|::Int64x2 = |arm_neon|::vshlq_n_s64::<1u64>(@aiq_in);

    let ok_w: bool8 = ({eq_w_l0}) && ({eq_w_r0}) && ({eq_w_l4}) && ({eq_w_r4})
        && ({eq_w_l15}) && ({eq_w_r15}) && ({eq_uw_ch});
    let ok_q: bool8 = ({eq_q_l0}) && ({eq_q_r0}) && ({eq_q_l13}) && ({eq_q_r13})
        && ({eq_q_l63}) && ({eq_q_r63}) && ({eq_q_ch}) && ({eq_iq_l1}) && ({eq_iq_r63});
    let ok_arch: bool8 = ({eq_xw_l4}) && ({eq_xw_r4}) && ({eq_xq_l13}) && ({eq_xq_r13})
        && ({eq_aw_l4}) && ({eq_auw_ch}) && ({eq_aq_l13}) && ({eq_aq_r13}) && ({eq_aiq_l1});

    transition ok_w && ok_q && ok_arch {{
        true -> done(),
        false -> wrong()
    }}
    machine done() {{}}
    machine wrong() crashes Trap {{ crash Trap; }}
}}
"#,
        w_lit = format_i16_lanes(signed_words),
        uw_lit = format_u16_lanes(unsigned_words),
        q_lit = format_u64_lanes(unsigned_quadwords),
        iq_lit = format_i64_lanes(signed_quadwords),
        eq_w_l0 = format_i16_checks("w_l0.values", signed_words),
        eq_w_r0 = format_i16_checks("w_r0.values", signed_words),
        eq_w_l4 = format_i16_checks("w_l4.values", words_left_by_four),
        eq_w_r4 = format_i16_checks("w_r4.values", words_right_by_four),
        eq_w_l15 = format_i16_checks("w_l15.values", words_left_by_fifteen),
        eq_w_r15 = format_i16_checks("w_r15.values", words_right_by_fifteen),
        eq_uw_ch = format_u16_checks("uw_ch.values", shifted_unsigned_words),
        eq_q_l0 = format_u64_checks("q_l0.values", unsigned_quadwords),
        eq_q_r0 = format_u64_checks("q_r0.values", unsigned_quadwords),
        eq_q_l13 = format_u64_checks("q_l13.values", quadwords_left_by_thirteen),
        eq_q_r13 = format_u64_checks("q_r13.values", quadwords_right_by_thirteen),
        eq_q_l63 = format_u64_checks("q_l63.values", quadwords_left_by_sixty_three),
        eq_q_r63 = format_u64_checks("q_r63.values", quadwords_right_by_sixty_three),
        eq_q_ch = format_u64_checks("q_ch.values", shifted_unsigned_quadwords),
        eq_iq_l1 = format_i64_checks("iq_l1.values", signed_quadwords_left_by_one),
        eq_iq_r63 = format_i64_checks("iq_r63.values", signed_quadwords_right_by_sixty_three),
        eq_xw_l4 = format_i16_checks("xw_l4", words_left_by_four),
        eq_xw_r4 = format_i16_checks("xw_r4", words_right_by_four),
        eq_xq_l13 = format_u64_checks("xq_l13", quadwords_left_by_thirteen),
        eq_xq_r13 = format_u64_checks("xq_r13", quadwords_right_by_thirteen),
        eq_aw_l4 = format_i16_checks("aw_l4.lanes", words_left_by_four),
        eq_auw_ch = format_u16_checks("auw_ch.lanes", shifted_unsigned_words),
        eq_aq_l13 = format_u64_checks("aq_l13.lanes", quadwords_left_by_thirteen),
        eq_aq_r13 = format_u64_checks("aq_r13.lanes", quadwords_right_by_thirteen),
        eq_aiq_l1 = format_i64_checks("aiq_l1.lanes", signed_quadwords_left_by_one),
    );
    assert_silent_return_under_each_selection(&source);

    for selected in SELECTIONS {
        let scratch = selected_project_source(&source, selected);
        let build = scratch.path().join("build.omg");
        let base = fs::read_to_string(&build).unwrap();
        for target in ["linux_x86_64", "linux_arm64"] {
            let build_source = base
                .lines()
                .filter(|line| !line.contains("Build::bind(") || line.contains(target))
                .collect::<Vec<_>>()
                .join("\n");
            fs::write(&build, build_source).unwrap();
            let (output, report) =
                observations::run(&scratch, &["build", "--target", target], &["build.omg"]);
            assert!(
                output.status.success(),
                "{target} build ({selected:?}): {report}"
            );
        }
    }
}

#[test]
fn hardware_float_cmp_ops_match_psi_and_native() {
    let source = r#"
use {omega}/language/core/float/float.omg as flt;
use {hardware}/aarch64/aarch64.omg as arm;
use {hardware}/aarch64/neon.omg as arm_neon;
use {hardware}/x86_64/sse2.omg as x86_sse2;
use {hardware}/x86_64/x86_64.omg as x86;
use {hardware}/simd/f32x4.omg as f32x4;
use {hardware}/simd/f64x2.omg as f64x2;
use {hardware}/simd/mask.omg as mask;
use {hardware}/simd/simd.omg as simd;

public machine main() crashes? Trap {
    let all32: u32 = 4294967295u32;
    let all64: u64 = 18446744073709551615u64;
    let nan32: f32 = |flt|::from_bits(2143289344u32);
    let neg_zero32: f32 = |flt|::from_bits(2147483648u32);
    let inf32: f32 = |flt|::from_bits(2139095040u32);
    let ninf32: f32 = |flt|::from_bits(4286578688u32);

    let nan64: f64 = |flt|::from_bits(9221120237041090560u64);
    let neg_zero64: f64 = |flt|::from_bits(9223372036854775808u64);
    let inf64: f64 = |flt|::from_bits(9218868437227405312u64);

    // 1. f32x4 normal values: [-2.5, 0.0, 3.0, 5.0] vs [-2.5, -0.0, 4.0, 1.0]
    let a32_arr: [f32; 4] = [-2.5f32, 0.0f32, 3.0f32, 5.0f32];
    let b32_arr: [f32; 4] = [-2.5f32, neg_zero32, 4.0f32, 1.0f32];
    let a32: |simd|::Lanes<f32, 4> = |f32x4|::load(@a32_arr);
    let b32: |simd|::Lanes<f32, 4> = |f32x4|::load(@b32_arr);

    // eq: lanes 0, 1 (-0.0 == +0.0) => 3
    // ne: lanes 2, 3 => 12
    // lt: lane 2 => 4
    // le: lanes 0, 1, 2 => 7
    // gt: lane 3 => 8
    // ge: lanes 0, 1, 3 => 11
    let m32_eq: |mask|::Mask<u32, 4> = |f32x4|::cmp_eq(@a32, @b32);
    let m32_ne: |mask|::Mask<u32, 4> = |f32x4|::cmp_ne(@a32, @b32);
    let m32_lt: |mask|::Mask<u32, 4> = |f32x4|::cmp_lt(@a32, @b32);
    let m32_le: |mask|::Mask<u32, 4> = |f32x4|::cmp_le(@a32, @b32);
    let m32_gt: |mask|::Mask<u32, 4> = |f32x4|::cmp_gt(@a32, @b32);
    let m32_ge: |mask|::Mask<u32, 4> = |f32x4|::cmp_ge(@a32, @b32);

    // Chained register-promoted min(max(a32, lo32), hi32)
    let lo32: |simd|::Lanes<f32, 4> = |f32x4|::splat(-1.0f32);
    let hi32: |simd|::Lanes<f32, 4> = |f32x4|::splat(4.0f32);
    let clamped32: |simd|::Lanes<f32, 4> = |f32x4|::min(@|f32x4|::max(@a32, @lo32), @hi32);

    // NaN & infinity edge cases for f32x4: [NaN, 1.0, -inf, +inf] vs [NaN, NaN, +inf, +inf]
    let e32_a_arr: [f32; 4] = [nan32, 1.0f32, ninf32, inf32];
    let e32_b_arr: [f32; 4] = [nan32, nan32, inf32, inf32];
    let e32_a: |simd|::Lanes<f32, 4> = |f32x4|::load(@e32_a_arr);
    let e32_b: |simd|::Lanes<f32, 4> = |f32x4|::load(@e32_b_arr);
    // Ordered predicates must be false on lanes 0, 1 (NaN):
    // eq: lane 3 => 8; ne: lanes 0, 1, 2 => 7; lt: lane 2 => 4; le: lanes 2, 3 => 12; gt: 0; ge: lane 3 => 8
    let e32_eq: |mask|::Mask<u32, 4> = |f32x4|::cmp_eq(@e32_a, @e32_b);
    let e32_ne: |mask|::Mask<u32, 4> = |f32x4|::cmp_ne(@e32_a, @e32_b);
    let e32_lt: |mask|::Mask<u32, 4> = |f32x4|::cmp_lt(@e32_a, @e32_b);
    let e32_le: |mask|::Mask<u32, 4> = |f32x4|::cmp_le(@e32_a, @e32_b);
    let e32_gt: |mask|::Mask<u32, 4> = |f32x4|::cmp_gt(@e32_a, @e32_b);
    let e32_ge: |mask|::Mask<u32, 4> = |f32x4|::cmp_ge(@e32_a, @e32_b);

    // 2. f64x2 normal, signed-zero, and NaN/inf edge cases
    let a64_arr: [f64; 2] = [neg_zero64, 7.5f64];
    let b64_arr: [f64; 2] = [0.0f64, 2.25f64];
    let a64: |simd|::Lanes<f64, 2> = |f64x2|::load(@a64_arr);
    let b64: |simd|::Lanes<f64, 2> = |f64x2|::load(@b64_arr);
    // eq: lane 0 => 1; ne: lane 1 => 2; lt: 0; le: lane 0 => 1; gt: lane 1 => 2; ge: lanes 0, 1 => 3
    let m64_eq: |mask|::Mask<u64, 2> = |f64x2|::cmp_eq(@a64, @b64);
    let m64_ne: |mask|::Mask<u64, 2> = |f64x2|::cmp_ne(@a64, @b64);
    let m64_lt: |mask|::Mask<u64, 2> = |f64x2|::cmp_lt(@a64, @b64);
    let m64_le: |mask|::Mask<u64, 2> = |f64x2|::cmp_le(@a64, @b64);
    let m64_gt: |mask|::Mask<u64, 2> = |f64x2|::cmp_gt(@a64, @b64);
    let m64_ge: |mask|::Mask<u64, 2> = |f64x2|::cmp_ge(@a64, @b64);
    let min64: |simd|::Lanes<f64, 2> = |f64x2|::min(@a64, @b64);
    let max64: |simd|::Lanes<f64, 2> = |f64x2|::max(@a64, @b64);

    let e64_a_arr: [f64; 2] = [nan64, inf64];
    let e64_b_arr: [f64; 2] = [1.0f64, inf64];
    let e64_a: |simd|::Lanes<f64, 2> = |f64x2|::load(@e64_a_arr);
    let e64_b: |simd|::Lanes<f64, 2> = |f64x2|::load(@e64_b_arr);
    // eq: lane 1 => 2; ne: lane 0 => 1; lt: 0; le: lane 1 => 2; gt: 0; ge: lane 1 => 2
    let e64_eq: |mask|::Mask<u64, 2> = |f64x2|::cmp_eq(@e64_a, @e64_b);
    let e64_ne: |mask|::Mask<u64, 2> = |f64x2|::cmp_ne(@e64_a, @e64_b);
    let e64_lt: |mask|::Mask<u64, 2> = |f64x2|::cmp_lt(@e64_a, @e64_b);
    let e64_le: |mask|::Mask<u64, 2> = |f64x2|::cmp_le(@e64_a, @e64_b);
    let e64_gt: |mask|::Mask<u64, 2> = |f64x2|::cmp_gt(@e64_a, @e64_b);
    let e64_ge: |mask|::Mask<u64, 2> = |f64x2|::cmp_ge(@e64_a, @e64_b);

    // 3. Per-architecture wrappers: x86_64 & aarch64
    let xa32: |x86|::M128 = |x86|::M128 { lanes: a32_arr };
    let xb32: |x86|::M128 = |x86|::M128 { lanes: b32_arr };
    let x32_eq: |x86|::M128 = |x86_sse2|::mm_cmpeq_ps(@xa32, @xb32);
    let x32_lt: |x86|::M128 = |x86_sse2|::mm_cmplt_ps(@xa32, @xb32);
    let x32_le: |x86|::M128 = |x86_sse2|::mm_cmple_ps(@xa32, @xb32);
    let x32_gt: |x86|::M128 = |x86_sse2|::mm_cmpgt_ps(@xa32, @xb32);
    let x32_ge: |x86|::M128 = |x86_sse2|::mm_cmpge_ps(@xa32, @xb32);
    let x32_ne: |x86|::M128 = |x86_sse2|::mm_cmpneq_ps(@xa32, @xb32);

    let xa64: |x86|::M128d = |x86|::M128d { lanes: a64_arr };
    let xb64: |x86|::M128d = |x86|::M128d { lanes: b64_arr };
    let x64_eq: |x86|::M128d = |x86_sse2|::mm_cmpeq_pd(@xa64, @xb64);
    let x64_lt: |x86|::M128d = |x86_sse2|::mm_cmplt_pd(@xa64, @xb64);
    let x64_le: |x86|::M128d = |x86_sse2|::mm_cmple_pd(@xa64, @xb64);
    let x64_gt: |x86|::M128d = |x86_sse2|::mm_cmpgt_pd(@xa64, @xb64);
    let x64_ge: |x86|::M128d = |x86_sse2|::mm_cmpge_pd(@xa64, @xb64);
    let x64_ne: |x86|::M128d = |x86_sse2|::mm_cmpneq_pd(@xa64, @xb64);

    let aa32: |arm|::Float32x4 = |arm|::Float32x4 { lanes: a32_arr };
    let ab32: |arm|::Float32x4 = |arm|::Float32x4 { lanes: b32_arr };
    let arm32_eq: |arm|::Uint32x4 = |arm_neon|::vceqq_f32(@aa32, @ab32);
    let arm32_lt: |arm|::Uint32x4 = |arm_neon|::vcltq_f32(@aa32, @ab32);
    let arm32_le: |arm|::Uint32x4 = |arm_neon|::vcleq_f32(@aa32, @ab32);
    let arm32_gt: |arm|::Uint32x4 = |arm_neon|::vcgtq_f32(@aa32, @ab32);
    let arm32_ge: |arm|::Uint32x4 = |arm_neon|::vcgeq_f32(@aa32, @ab32);

    let aa64: |arm|::Float64x2 = |arm|::Float64x2 { lanes: a64_arr };
    let ab64: |arm|::Float64x2 = |arm|::Float64x2 { lanes: b64_arr };
    let arm64_eq: |arm|::Uint64x2 = |arm_neon|::vceqq_f64(@aa64, @ab64);
    let arm64_lt: |arm|::Uint64x2 = |arm_neon|::vcltq_f64(@aa64, @ab64);
    let arm64_le: |arm|::Uint64x2 = |arm_neon|::vcleq_f64(@aa64, @ab64);
    let arm64_gt: |arm|::Uint64x2 = |arm_neon|::vcgtq_f64(@aa64, @ab64);
    let arm64_ge: |arm|::Uint64x2 = |arm_neon|::vcgeq_f64(@aa64, @ab64);

    let ok_f32: bool8 =
        |mask|::to_bitmask_u32x4(@m32_eq) == 3u64
        && |mask|::to_bitmask_u32x4(@m32_ne) == 12u64
        && |mask|::to_bitmask_u32x4(@m32_lt) == 4u64
        && |mask|::to_bitmask_u32x4(@m32_le) == 7u64
        && |mask|::to_bitmask_u32x4(@m32_gt) == 8u64
        && |mask|::to_bitmask_u32x4(@m32_ge) == 11u64
        && clamped32.values[0] == -1.0f32
        && clamped32.values[1] == 0.0f32
        && clamped32.values[2] == 3.0f32
        && clamped32.values[3] == 4.0f32
        && |mask|::to_bitmask_u32x4(@e32_eq) == 8u64
        && |mask|::to_bitmask_u32x4(@e32_ne) == 7u64
        && |mask|::to_bitmask_u32x4(@e32_lt) == 4u64
        && |mask|::to_bitmask_u32x4(@e32_le) == 12u64
        && |mask|::to_bitmask_u32x4(@e32_gt) == 0u64
        && |mask|::to_bitmask_u32x4(@e32_ge) == 8u64;

    let ok_f64: bool8 =
        |mask|::to_bitmask_u64x2(@m64_eq) == 1u64
        && |mask|::to_bitmask_u64x2(@m64_ne) == 2u64
        && |mask|::to_bitmask_u64x2(@m64_lt) == 0u64
        && |mask|::to_bitmask_u64x2(@m64_le) == 1u64
        && |mask|::to_bitmask_u64x2(@m64_gt) == 2u64
        && |mask|::to_bitmask_u64x2(@m64_ge) == 3u64
        && min64.values[0] == 0.0f64 && min64.values[1] == 2.25f64
        && max64.values[0] == 0.0f64 && max64.values[1] == 7.5f64
        && |mask|::to_bitmask_u64x2(@e64_eq) == 2u64
        && |mask|::to_bitmask_u64x2(@e64_ne) == 1u64
        && |mask|::to_bitmask_u64x2(@e64_lt) == 0u64
        && |mask|::to_bitmask_u64x2(@e64_le) == 2u64
        && |mask|::to_bitmask_u64x2(@e64_gt) == 0u64
        && |mask|::to_bitmask_u64x2(@e64_ge) == 2u64;

    let ok_x86: bool8 =
        |flt|::to_bits(x32_eq.lanes[0]) == all32
        && |flt|::to_bits(x32_eq.lanes[1]) == all32
        && |flt|::to_bits(x32_eq.lanes[2]) == 0u32
        && |flt|::to_bits(x32_lt.lanes[2]) == all32
        && |flt|::to_bits(x32_le.lanes[1]) == all32
        && |flt|::to_bits(x32_gt.lanes[3]) == all32
        && |flt|::to_bits(x32_ge.lanes[3]) == all32
        && |flt|::to_bits(x32_ne.lanes[2]) == all32
        && |flt|::to_bits(x32_ne.lanes[0]) == 0u32
        && |flt|::to_bits(x64_eq.lanes[0]) == all64
        && |flt|::to_bits(x64_lt.lanes[1]) == 0u64
        && |flt|::to_bits(x64_le.lanes[0]) == all64
        && |flt|::to_bits(x64_gt.lanes[1]) == all64
        && |flt|::to_bits(x64_ge.lanes[0]) == all64
        && |flt|::to_bits(x64_ne.lanes[1]) == all64;

    let ok_arm: bool8 =
        arm32_eq.lanes[0] == all32 && arm32_eq.lanes[1] == all32 && arm32_eq.lanes[2] == 0u32
        && arm32_lt.lanes[2] == all32 && arm32_lt.lanes[3] == 0u32
        && arm32_le.lanes[0] == all32 && arm32_le.lanes[3] == 0u32
        && arm32_gt.lanes[3] == all32 && arm32_gt.lanes[2] == 0u32
        && arm32_ge.lanes[1] == all32 && arm32_ge.lanes[2] == 0u32
        && arm64_eq.lanes[0] == all64 && arm64_eq.lanes[1] == 0u64
        && arm64_lt.lanes[0] == 0u64 && arm64_lt.lanes[1] == 0u64
        && arm64_le.lanes[0] == all64 && arm64_le.lanes[1] == 0u64
        && arm64_gt.lanes[0] == 0u64 && arm64_gt.lanes[1] == all64
        && arm64_ge.lanes[0] == all64 && arm64_ge.lanes[1] == all64;

    transition ok_f32 && ok_f64 && ok_x86 && ok_arm {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_silent_return_under_each_selection(source);

    for selected in SELECTIONS {
        let scratch = selected_project_source(source, selected);
        let build = scratch.path().join("build.omg");
        let base = fs::read_to_string(&build).unwrap();
        for target in ["linux_x86_64", "linux_arm64"] {
            let build_source = base
                .lines()
                .filter(|line| !line.contains("Build::bind(") || line.contains(target))
                .collect::<Vec<_>>()
                .join("\n");
            fs::write(&build, build_source).unwrap();
            let (output, report) =
                observations::run(&scratch, &["build", "--target", target], &["build.omg"]);
            assert!(
                output.status.success(),
                "{target} build ({selected:?}): {report}"
            );
        }
    }
}

#[test]
fn hardware_vfmaddpd_vpabsb_vpabsd_ops_match_psi_and_native() {
    let source = r#"
use {omega}/language/core/float/float.omg as flt;
use {hardware}/aarch64/aarch64.omg as arm;
use {hardware}/aarch64/neon.omg as arm_neon;
use {hardware}/x86_64/fma.omg as x86_fma;
use {hardware}/x86_64/ssse3.omg as x86_ssse3;
use {hardware}/x86_64/x86_64.omg as x86;
use {hardware}/simd/f64x2.omg as f64x2;
use {hardware}/simd/f64x4.omg as f64x4;
use {hardware}/simd/f64x8.omg as f64x8;
use {hardware}/simd/i32x4.omg as i32x4;
use {hardware}/simd/i8x16.omg as i8x16;
use {hardware}/simd/simd.omg as simd;

use {omega}/language/core/hardware/x86_64.omg as cpu;

public machine main() crashes? Trap {
    // 1. Single-rounding f64 FMA proof:
    // (1 + 2^-52) * (1 - 2^-52) + (-1.0) = -2^-104 (0xb970_0000_0000_0000),
    // whereas unfused (a * b) + (-1.0) rounds a*b to 1.0 and yields 0.0.
    let one_plus_eps: f64 = |flt|::from_bits(4607182418800017409u64);
    let one_minus_eps: f64 = |flt|::from_bits(4607182418800017406u64);
    let neg_2_m104_bits: u64 = 13362180094408261632u64;

    let fa: |simd|::Lanes<f64, 2> = |f64x2|::load(@[one_plus_eps, 3.5f64]);
    let fb: |simd|::Lanes<f64, 2> = |f64x2|::load(@[one_minus_eps, -4.0f64]);
    let fc: |simd|::Lanes<f64, 2> = |f64x2|::load(@[-1.0f64, 20.0f64]);
    let fma2: |simd|::Lanes<f64, 2> = |f64x2|::fma(@fa, @fb, @fc);
    // Chain a second FMA so register promotion exercises PackedFmaF64x2Reg.
    let fma2_chain: |simd|::Lanes<f64, 2> = |f64x2|::fma(@fma2, @|f64x2|::splat(2.0f64), @fc);

    let fa4: |simd|::Lanes<f64, 4> = |f64x4|::load(@[one_plus_eps, 2.0f64, -3.0f64, 0.5f64]);
    let fb4: |simd|::Lanes<f64, 4> = |f64x4|::load(@[one_minus_eps, 5.0f64, 4.0f64, 8.0f64]);
    let fc4: |simd|::Lanes<f64, 4> = |f64x4|::load(@[-1.0f64, 1.0f64, 12.0f64, -1.0f64]);
    let fma4: |simd|::Lanes<f64, 4> = |f64x4|::fma(@fa4, @fb4, @fc4);

    let fa8: |simd|::Lanes<f64, 8> = |f64x8|::from_halves(@fa4, @fa4);
    let fb8: |simd|::Lanes<f64, 8> = |f64x8|::from_halves(@fb4, @fb4);
    let fc8: |simd|::Lanes<f64, 8> = |f64x8|::from_halves(@fc4, @fc4);
    let fma8: |simd|::Lanes<f64, 8> = |f64x8|::fma(@fa8, @fb8, @fc8);

    let ok_fma: bool8 =
        |flt|::to_bits(fma2.values[0]) == neg_2_m104_bits
        && fma2.values[1] == 6.0f64
        && fma2_chain.values[1] == 32.0f64
        && |flt|::to_bits(fma4.values[0]) == neg_2_m104_bits
        && fma4.values[1] == 11.0f64
        && fma4.values[2] == 0.0f64
        && fma4.values[3] == 3.0f64
        && |flt|::to_bits(fma8.values[4]) == neg_2_m104_bits
        && fma8.values[5] == 11.0f64
        && fma8.values[7] == 3.0f64;

    // 2. Hardware vpabsb via portable i8x16::wrapping_abs (with i8::MIN wraparound)
    let sb: |simd|::Lanes<i8, 16> = |i8x16|::load(@[
        -128i8, -127i8, -1i8, 0i8, 1i8, 127i8, -42i8, 42i8,
        -100i8, 100i8, -64i8, 64i8, -2i8, 2i8, -128i8, -7i8
    ]);
    let ab: |simd|::Lanes<i8, 16> = |i8x16|::wrapping_abs(@sb);
    let ab_add: |simd|::Lanes<i8, 16> = |i8x16|::wrapping_add(@ab, @|i8x16|::splat(1i8));
    let ok_absb: bool8 =
        ab.values[0] == -128i8
        && ab.values[1] == 127i8
        && ab.values[2] == 1i8
        && ab.values[3] == 0i8
        && ab.values[5] == 127i8
        && ab.values[6] == 42i8
        && ab.values[8] == 100i8
        && ab.values[14] == -128i8
        && ab.values[15] == 7i8
        && ab_add.values[0] == -127i8
        && ab_add.values[6] == 43i8;

    // 3. Hardware vpabsd via portable i32x4::wrapping_abs (with i32::MIN wraparound)
    let sd: |simd|::Lanes<i32, 4> = |i32x4|::load(@[
        -2147483648i32, -2147483647i32, 0i32, -42i32
    ]);
    let ad: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_abs(@sd);
    let ad_add: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@ad, @|i32x4|::splat(1i32));
    let ok_absd: bool8 =
        ad.values[0] == -2147483648i32
        && ad.values[1] == 2147483647i32
        && ad.values[2] == 0i32
        && ad.values[3] == 42i32
        && ad_add.values[0] == -2147483647i32
        && ad_add.values[3] == 43i32;

    // 4. Per-architecture x86_64 & aarch64 wrappers
    let af_a: |arm|::Float64x2 = |arm|::Float64x2 { lanes: [one_plus_eps, 2.5f64] };
    let af_b: |arm|::Float64x2 = |arm|::Float64x2 { lanes: [one_minus_eps, 4.0f64] };
    let af_acc: |arm|::Float64x2 = |arm|::Float64x2 { lanes: [-1.0f64, 3.0f64] };
    let af_fma: |arm|::Float64x2 = |arm_neon|::vfmaq_f64(@af_acc, @af_a, @af_b);
    let ai8_in: |arm|::Int8x16 = |arm|::Int8x16 {
        lanes: [-128i8, -127i8, -1i8, 0i8, 1i8, 127i8, -42i8, 42i8, 0i8, 0i8, 0i8, 0i8, 0i8, 0i8, 0i8, -7i8]
    };
    let ai8_abs: |arm|::Int8x16 = |arm_neon|::vabsq_s8(@ai8_in);
    let ai32_in: |arm|::Int32x4 = |arm|::Int32x4 { lanes: [-2147483648i32, -99i32, 0i32, 17i32] };
    let ai32_abs: |arm|::Int32x4 = |arm_neon|::vabsq_s32(@ai32_in);

    let ok_arch: bool8 =
        |flt|::to_bits(af_fma.lanes[0]) == neg_2_m104_bits
        && af_fma.lanes[1] == 13.0f64
        && ai8_abs.lanes[0] == -128i8
        && ai8_abs.lanes[1] == 127i8
        && ai8_abs.lanes[6] == 42i8
        && ai8_abs.lanes[15] == 7i8
        && ai32_abs.lanes[0] == -2147483648i32
        && ai32_abs.lanes[1] == 99i32
        && ai32_abs.lanes[3] == 17i32;

    check_x86(one_plus_eps, one_minus_eps, neg_2_m104_bits);
    transition ok_fma && ok_absb && ok_absd && ok_arch {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}

machine check_x86(one_plus_eps: f64, one_minus_eps: f64, neg_2_m104_bits: u64) crashes? Trap {
    match |cpu|::cpu_supports(|cpu|::Feature::Fma) &&
        |cpu|::cpu_supports(|cpu|::Feature::Ssse3) {
        true -> exercise(one_plus_eps, one_minus_eps, neg_2_m104_bits),
        false -> unavailable()
    };
    machine unavailable() {}
}

machine exercise(one_plus_eps: f64, one_minus_eps: f64, neg_2_m104_bits: u64)
    requires |cpu|::cpu_supports(|cpu|::Feature::Fma) &&
        |cpu|::cpu_supports(|cpu|::Feature::Ssse3)
    crashes? Trap
{
    let xd_a: |x86|::M128d = |x86|::mm_setr_pd(one_plus_eps, 2.5f64);
    let xd_b: |x86|::M128d = |x86|::mm_setr_pd(one_minus_eps, 4.0f64);
    let xd_c: |x86|::M128d = |x86|::mm_setr_pd(-1.0f64, 3.0f64);
    let xd_fma: |x86|::M128d = |x86_fma|::mm_fmadd_pd(@xd_a, @xd_b, @xd_c);
    let xb_in: |x86|::M128i = |x86|::M128i {
        bytes: [128u8, 129u8, 255u8, 0u8, 1u8, 127u8, 214u8, 42u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 249u8]
    };
    let xb_abs: |x86|::M128i = |x86_ssse3|::mm_abs_epi8(@xb_in);
    let xi32_in: |x86|::M128i = |x86|::mm_setr_epi32(-2147483648i32, -99i32, 0i32, 17i32);
    let xi32_abs: |x86|::M128i = |x86_ssse3|::mm_abs_epi32(@xi32_in);
    let ok: bool8 =
        |flt|::to_bits(xd_fma.lanes[0]) == neg_2_m104_bits
        && xd_fma.lanes[1] == 13.0f64
        && xb_abs.bytes[0] == 128u8
        && xb_abs.bytes[1] == 127u8
        && xb_abs.bytes[2] == 1u8
        && xb_abs.bytes[6] == 42u8
        && xb_abs.bytes[15] == 7u8
        && xi32_abs.bytes[3] == 128u8
        && xi32_abs.bytes[4] == 99u8
        && xi32_abs.bytes[12] == 17u8;
    transition ok {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_silent_return_under_each_selection(source);

    for selected in SELECTIONS {
        let scratch = selected_project_source(source, selected);
        let build = scratch.path().join("build.omg");
        let base = fs::read_to_string(&build).unwrap();
        for target in ["linux_x86_64", "linux_arm64"] {
            let build_source = base
                .lines()
                .filter(|line| !line.contains("Build::bind(") || line.contains(target))
                .collect::<Vec<_>>()
                .join("\n");
            fs::write(&build, build_source).unwrap();
            let (output, report) =
                observations::run(&scratch, &["build", "--target", target], &["build.omg"]);
            assert!(
                output.status.success(),
                "{target} build ({selected:?}): {report}"
            );
        }
    }
}

#[test]
fn unaligned_u32_u64_le_load_store_match_psi_and_native() {
    let source = r#"
use {omega}/language/core/collections/byte_observation.omg as bytes;

public machine read_u64_dyn(buf: @[u8], off: u64) -> u64
requires embed(off) + 8 <= embed(buf.length)
reaches none {
    |bytes|::load_u64_le(buf, off)
}

public machine read_u32_dyn(buf: @[u8], off: u64) -> u32
requires buf.length >= 4u64 && off <= buf.length - 4u64
reaches none {
    |bytes|::load_u32_le(buf, off)
}

public machine write_u64_dyn(buf: @mutable [u8], off: u64, val: u64)
requires embed(off) + 8 <= embed(buf.length)
reaches none {
    |bytes|::store_u64_le(buf, off, val);
}

public machine write_u32_dyn(buf: @mutable [u8], off: u64, val: u32)
requires buf.length >= 4u64 && off <= buf.length - 4u64
reaches none {
    |bytes|::store_u32_le(buf, off, val);
}

public machine main() crashes? Trap {
    let src: [u8; 16] = [
        0x01u8, 0x23u8, 0x45u8, 0x67u8,
        0x89u8, 0xabu8, 0xcdu8, 0xefu8,
        0xfeu8, 0xdcu8, 0xbau8, 0x98u8,
        0x76u8, 0x54u8, 0x32u8, 0x10u8
    ];

    // Aligned and unaligned u64 loads (offsets 0, 1, 3, 5, 8 = len - 8)
    let q0: u64 = read_u64_dyn(@src[..], 0u64);
    let q1: u64 = read_u64_dyn(@src[..], 1u64);
    let q3: u64 = read_u64_dyn(@src[..], 3u64);
    let q5: u64 = read_u64_dyn(@src[..], 5u64);
    let q8: u64 = read_u64_dyn(@src[..], 8u64);

    // Aligned and unaligned u32 loads (offsets 0, 1, 2, 3, 12 = len - 4)
    let d0: u32 = read_u32_dyn(@src[..], 0u64);
    let d1: u32 = read_u32_dyn(@src[..], 1u64);
    let d2: u32 = read_u32_dyn(@src[..], 2u64);
    let d3: u32 = read_u32_dyn(@src[..], 3u64);
    let d12: u32 = read_u32_dyn(@src[..], 12u64);

    // Subslice unaligned loads
    let sub: @[u8] = @src[3u64..15u64];
    let sub_q: u64 = |bytes|::load_u64_le(sub, 2u64);
    let sub_d: u32 = |bytes|::load_u32_le(sub, 1u64);

    // Unaligned u64 and u32 stores + byte-level & word-level readback
    mutable dst: [u8; 16] = [
        0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8,
        0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8
    ];
    write_u64_dyn(@mutable dst[..], 1u64, 0x1122_3344_5566_7788u64);
    write_u32_dyn(@mutable dst[..], 11u64, 0xdead_beefu32);
    let rb_q1: u64 = |bytes|::load_u64_le(@dst[..], 1u64);
    let rb_d11: u32 = |bytes|::load_u32_le(@dst[..], 11u64);

    let ok_loads: bool8 =
        q0 == 0xefcd_ab89_6745_2301u64
        && q1 == 0xfeef_cdab_8967_4523u64
        && q3 == 0xbadc_feef_cdab_8967u64
        && q5 == 0x7698_badc_feef_cdabu64
        && q8 == 0x1032_5476_98ba_dcfeu64
        && d0 == 0x6745_2301u32
        && d1 == 0x8967_4523u32
        && d2 == 0xab89_6745u32
        && d3 == 0xcdab_8967u32
        && d12 == 0x1032_5476u32
        && sub_q == 0x7698_badc_feef_cdabu64
        && sub_d == 0xefcd_ab89u32;

    let ok_stores: bool8 =
        rb_q1 == 0x1122_3344_5566_7788u64
        && rb_d11 == 0xdead_beefu32
        && dst[0] == 0u8
        && dst[1] == 0x88u8
        && dst[2] == 0x77u8
        && dst[8] == 0x11u8
        && dst[9] == 0u8
        && dst[11] == 0xefu8
        && dst[14] == 0xdeu8
        && dst[15] == 0u8;

    transition ok_loads && ok_stores {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_silent_return_under_each_selection(source);

    for selected in SELECTIONS {
        let scratch = selected_project_source(source, selected);
        let build = scratch.path().join("build.omg");
        let base = fs::read_to_string(&build).unwrap();
        for target in ["linux_x86_64", "linux_arm64"] {
            let build_source = base
                .lines()
                .filter(|line| !line.contains("Build::bind(") || line.contains(target))
                .collect::<Vec<_>>()
                .join("\n");
            fs::write(&build, build_source).unwrap();
            let (output, report) =
                observations::run(&scratch, &["build", "--target", target], &["build.omg"]);
            assert!(
                output.status.success(),
                "{target} build ({selected:?}): {report}"
            );
        }
    }
}

#[test]
fn portable_simd_hardware_cmp_bitwise_sqrt_and_clamp_parity_match_psi_and_native() {
    let source = r#"
use {hardware}/simd/f32x16.omg as f32x16;
use {hardware}/simd/f32x4.omg as f32x4;
use {hardware}/simd/f32x8.omg as f32x8;
use {hardware}/simd/f64x2.omg as f64x2;
use {hardware}/simd/f64x4.omg as f64x4;
use {hardware}/simd/f64x8.omg as f64x8;
use {hardware}/simd/i16x8.omg as i16x8;
use {hardware}/simd/i32x4.omg as i32x4;
use {hardware}/simd/i64x2.omg as i64x2;
use {hardware}/simd/i8x16.omg as i8x16;
use {hardware}/simd/mask.omg as mask;
use {hardware}/simd/simd.omg as simd;
use {hardware}/simd/u16x8.omg as u16x8;
use {hardware}/simd/u32x16.omg as u32x16;
use {hardware}/simd/u32x4.omg as u32x4;
use {hardware}/simd/u32x8.omg as u32x8;
use {hardware}/simd/u64x2.omg as u64x2;
use {hardware}/simd/u64x4.omg as u64x4;
use {hardware}/simd/u64x8.omg as u64x8;
use {hardware}/simd/u8x16.omg as u8x16;
use {hardware}/simd/u8x32.omg as u8x32;
use {hardware}/simd/u8x64.omg as u8x64;

public machine main() crashes? Trap {
    // 1. u8x16 / i8x16 hardware cmp_ge / cmp_le / clamp
    let u8a: |simd|::Lanes<u8, 16> = |u8x16|::load(@[
        0u8, 127u8, 128u8, 255u8, 10u8, 10u8, 200u8, 50u8,
        0u8, 1u8, 2u8, 3u8, 4u8, 5u8, 6u8, 7u8
    ]);
    let u8b: |simd|::Lanes<u8, 16> = |u8x16|::load(@[
        0u8, 128u8, 127u8, 254u8, 10u8, 11u8, 100u8, 250u8,
        1u8, 1u8, 1u8, 3u8, 5u8, 5u8, 5u8, 8u8
    ]);
    let u8_ge: u64 = |mask|::to_bitmask_u8x16(@|u8x16|::cmp_ge(@u8a, @u8b));
    let u8_le: u64 = |mask|::to_bitmask_u8x16(@|u8x16|::cmp_le(@u8a, @u8b));
    let u8_clamped: |simd|::Lanes<u8, 16> = |u8x16|::clamp(@u8a, @|u8x16|::splat(10u8), @|u8x16|::splat(200u8));
    let i8_clamped: |simd|::Lanes<i8, 16> = |i8x16|::clamp(
        @|i8x16|::load(@[-128i8, -50i8, 0i8, 50i8, 127i8, 0i8, 0i8, 0i8, 0i8, 0i8, 0i8, 0i8, 0i8, 0i8, 0i8, 0i8]),
        @|i8x16|::splat(-20i8),
        @|i8x16|::splat(20i8)
    );
    let ok_8: bool8 =
        (u8_ge & 255u64) == 93u64
        && (u8_le & 255u64) == 179u64
        && u8_clamped.values[0] == 10u8
        && u8_clamped.values[2] == 128u8
        && u8_clamped.values[3] == 200u8
        && i8_clamped.values[0] == -20i8
        && i8_clamped.values[2] == 0i8
        && i8_clamped.values[4] == 20i8;

    // 2. u16x8 hardware cmp_gt/ge/le, bit_not, bit_and_not, clamp + i16x8 clamp
    let u16a: |simd|::Lanes<u16, 8> = |u16x8|::load(@[0u16, 32767u16, 32768u16, 65535u16, 100u16, 100u16, 500u16, 10u16]);
    let u16b: |simd|::Lanes<u16, 8> = |u16x8|::load(@[0u16, 32768u16, 32767u16, 65534u16, 100u16, 101u16, 400u16, 20u16]);
    let u16_gt: u64 = |mask|::to_bitmask_u16x8(@|u16x8|::cmp_gt(@u16a, @u16b));
    let u16_ge: u64 = |mask|::to_bitmask_u16x8(@|u16x8|::cmp_ge(@u16a, @u16b));
    let u16_le: u64 = |mask|::to_bitmask_u16x8(@|u16x8|::cmp_le(@u16a, @u16b));
    let u16_not: |simd|::Lanes<u16, 8> = |u16x8|::bit_not(@u16a);
    let u16_andn: |simd|::Lanes<u16, 8> = |u16x8|::bit_and_not(@|u16x8|::splat(255u16), @|u16x8|::splat(4660u16));
    let u16_clamped: |simd|::Lanes<u16, 8> = |u16x8|::clamp(@u16a, @|u16x8|::splat(100u16), @|u16x8|::splat(40000u16));
    let i16_clamped: |simd|::Lanes<i16, 8> = |i16x8|::clamp(
        @|i16x8|::load(@[-32768i16, -10i16, 0i16, 10i16, 32767i16, 5i16, -5i16, 100i16]),
        @|i16x8|::splat(-100i16),
        @|i16x8|::splat(50i16)
    );
    let ok_16: bool8 =
        u16_gt == 76u64
        && u16_ge == 93u64
        && u16_le == 179u64
        && u16_not.values[0] == 65535u16
        && u16_not.values[3] == 0u16
        && u16_andn.values[0] == 4608u16
        && u16_clamped.values[0] == 100u16
        && u16_clamped.values[2] == 32768u16
        && u16_clamped.values[3] == 40000u16
        && i16_clamped.values[0] == -100i16
        && i16_clamped.values[4] == 50i16;

    // 3. u32x4 hardware wrapping_mul, cmp_gt/ge/le, clamp + i32x4 bitwise/shift/clamp
    let u32a: |simd|::Lanes<u32, 4> = |u32x4|::load(@[0u32, 2147483647u32, 2147483648u32, 4294967295u32]);
    let u32b: |simd|::Lanes<u32, 4> = |u32x4|::load(@[0u32, 2147483648u32, 2147483647u32, 4294967294u32]);
    let u32_mul: |simd|::Lanes<u32, 4> = |u32x4|::wrapping_mul(@|u32x4|::load(@[3u32, 65536u32, 4294967295u32, 7u32]), @|u32x4|::load(@[5u32, 65536u32, 2u32, 11u32]));
    let u32_gt: u64 = |mask|::to_bitmask_u32x4(@|u32x4|::cmp_gt(@u32a, @u32b));
    let u32_ge: u64 = |mask|::to_bitmask_u32x4(@|u32x4|::cmp_ge(@u32a, @u32b));
    let u32_le: u64 = |mask|::to_bitmask_u32x4(@|u32x4|::cmp_le(@u32a, @u32b));
    let u32_clamped: |simd|::Lanes<u32, 4> = |u32x4|::clamp(@u32a, @|u32x4|::splat(100u32), @|u32x4|::splat(3000000000u32));

    let i32a: |simd|::Lanes<i32, 4> = |i32x4|::load(@[-1i32, 15i32, -2147483648i32, 240i32]);
    let i32b: |simd|::Lanes<i32, 4> = |i32x4|::load(@[255i32, 240i32, 1i32, 15i32]);
    let i32_and: |simd|::Lanes<i32, 4> = |i32x4|::bit_and(@i32a, @i32b);
    let i32_andn: |simd|::Lanes<i32, 4> = |i32x4|::bit_and_not(@i32b, @i32a);
    let i32_or: |simd|::Lanes<i32, 4> = |i32x4|::bit_or(@i32a, @i32b);
    let i32_xor: |simd|::Lanes<i32, 4> = |i32x4|::bit_xor(@i32a, @i32b);
    let i32_not: |simd|::Lanes<i32, 4> = |i32x4|::bit_not(@i32a);
    let i32_shl: |simd|::Lanes<i32, 4> = |i32x4|::shift_left::<2u64>(@i32a);
    let i32_lshr: |simd|::Lanes<i32, 4> = |i32x4|::shift_right_logical::<31u64>(@i32a);
    let i32_clamped: |simd|::Lanes<i32, 4> = |i32x4|::clamp(@i32a, @|i32x4|::splat(-10i32), @|i32x4|::splat(100i32));

    let ok_32: bool8 =
        u32_mul.values[0] == 15u32
        && u32_mul.values[1] == 0u32
        && u32_mul.values[2] == 4294967294u32
        && u32_mul.values[3] == 77u32
        && u32_gt == 12u64
        && u32_ge == 13u64
        && u32_le == 3u64
        && u32_clamped.values[0] == 100u32
        && u32_clamped.values[2] == 2147483648u32
        && u32_clamped.values[3] == 3000000000u32
        && i32_and.values[0] == 255i32
        && i32_andn.values[0] == -256i32
        && i32_or.values[1] == 255i32
        && i32_xor.values[1] == 255i32
        && i32_not.values[0] == 0i32
        && i32_shl.values[1] == 60i32
        && i32_lshr.values[2] == 1i32
        && i32_lshr.values[1] == 0i32
        && i32_clamped.values[2] == -10i32
        && i32_clamped.values[3] == 100i32;

    // 4. u64x2 / i64x2 bitwise & clamp
    let u64_clamped: |simd|::Lanes<u64, 2> = |u64x2|::clamp(@|u64x2|::load(@[5u64, 500u64]), @|u64x2|::splat(10u64), @|u64x2|::splat(100u64));
    let i64a: |simd|::Lanes<i64, 2> = |i64x2|::load(@[-1i64, 15i64]);
    let i64b: |simd|::Lanes<i64, 2> = |i64x2|::load(@[255i64, 240i64]);
    let i64_clamped: |simd|::Lanes<i64, 2> = |i64x2|::clamp(@|i64x2|::load(@[-100i64, 100i64]), @|i64x2|::splat(-10i64), @|i64x2|::splat(10i64));
    let ok_64: bool8 =
        u64_clamped.values[0] == 10u64
        && u64_clamped.values[1] == 100u64
        && |i64x2|::bit_and(@i64a, @i64b).values[0] == 255i64
        && |i64x2|::bit_or(@i64a, @i64b).values[1] == 255i64
        && |i64x2|::bit_xor(@i64a, @i64b).values[1] == 255i64
        && |i64x2|::bit_not(@i64a).values[0] == 0i64
        && i64_clamped.values[0] == -10i64
        && i64_clamped.values[1] == 10i64;

    // 5. Wider integer parity + u32x8/u32x16::from_le_bytes bug fix
    let raw64: [u8; 64] = [
        1u8, 0u8, 0u8, 0u8, 2u8, 0u8, 0u8, 0u8, 3u8, 0u8, 0u8, 0u8, 4u8, 0u8, 0u8, 0u8,
        5u8, 0u8, 0u8, 0u8, 6u8, 0u8, 0u8, 0u8, 7u8, 0u8, 0u8, 0u8, 8u8, 0u8, 0u8, 0u8,
        9u8, 0u8, 0u8, 0u8, 10u8, 0u8, 0u8, 0u8, 11u8, 0u8, 0u8, 0u8, 12u8, 0u8, 0u8, 0u8,
        13u8, 0u8, 0u8, 0u8, 14u8, 0u8, 0u8, 0u8, 15u8, 0u8, 0u8, 0u8, 16u8, 0u8, 0u8, 0u8
    ];
    let w32_8: |simd|::Lanes<u32, 8> = |u32x8|::from_le_bytes(@raw64[..], 0u64);
    let w32_8_sh: |simd|::Lanes<u32, 8> = |u32x8|::shift_right::<1u64>(@|u32x8|::shift_left::<2u64>(@w32_8));
    let w32_8_cl: |simd|::Lanes<u32, 8> = |u32x8|::clamp(@w32_8, @|u32x8|::splat(3u32), @|u32x8|::splat(6u32));
    let w32_16: |simd|::Lanes<u32, 16> = |u32x16|::from_le_bytes(@raw64[..], 0u64);
    let w32_16_cl: |simd|::Lanes<u32, 16> = |u32x16|::clamp(@w32_16, @|u32x16|::splat(4u32), @|u32x16|::splat(12u32));
    let w32_16_sum: u32 = |u32x16|::reduce_sum(@w32_16);

    let w8_32: |simd|::Lanes<u8, 32> = |u8x32|::saturating_add(@|u8x32|::splat(250u8), @|u8x32|::splat(20u8));
    let w8_32_sub: |simd|::Lanes<u8, 32> = |u8x32|::saturating_sub(@|u8x32|::splat(10u8), @|u8x32|::splat(20u8));
    let w8_32_avg: |simd|::Lanes<u8, 32> = |u8x32|::avg(@|u8x32|::splat(10u8), @|u8x32|::splat(11u8));
    let w8_64: |simd|::Lanes<u8, 64> = |u8x64|::clamp(@|u8x64|::from_slice(@raw64[..], 0u64), @|u8x64|::splat(2u8), @|u8x64|::splat(10u8));

    let w64_4: |simd|::Lanes<u64, 4> = |u64x4|::shift_right::<1u64>(@|u64x4|::shift_left::<2u64>(@|u64x4|::load(@[1u64, 2u64, 3u64, 4u64])));
    let w64_8: |simd|::Lanes<u64, 8> = |u64x8|::clamp(@|u64x8|::load(@[1u64, 2u64, 3u64, 4u64, 5u64, 6u64, 7u64, 8u64]), @|u64x8|::splat(3u64), @|u64x8|::splat(6u64));
    let w64_8_sum: u64 = |u64x8|::reduce_sum(@w64_8);

    let ok_wide_int: bool8 =
        w32_8.values[7] == 8u32
        && w32_8_sh.values[3] == 8u32
        && w32_8_cl.values[0] == 3u32
        && w32_8_cl.values[7] == 6u32
        && w32_16.values[15] == 16u32
        && w32_16_cl.values[0] == 4u32
        && w32_16_cl.values[15] == 12u32
        && w32_16_sum == 136u32
        && w8_32.values[31] == 255u8
        && w8_32_sub.values[0] == 0u8
        && w8_32_avg.values[0] == 11u8
        && w8_64.values[0] == 2u8
        && w8_64.values[60] == 10u8
        && w64_4.values[3] == 8u64
        && w64_8.values[0] == 3u64
        && w64_8.values[7] == 6u64
        && w64_8_sum == 36u64;

    // 6. Float 128/256/512-bit sqrt, div, neg, min, max, clamp, cmp_ne parity
    let f32_4_cl: |simd|::Lanes<f32, 4> = |f32x4|::clamp(@|f32x4|::load(@[-5.0f32, 0.5f32, 2.0f32, 9.0f32]), @|f32x4|::splat(0.0f32), @|f32x4|::splat(4.0f32));
    let f32_8_sq: |simd|::Lanes<f32, 8> = |f32x8|::sqrt(@|f32x8|::load(@[1.0f32, 4.0f32, 9.0f32, 16.0f32, 25.0f32, 36.0f32, 49.0f32, 64.0f32]));
    let f32_16_sq: |simd|::Lanes<f32, 16> = |f32x16|::sqrt(@|f32x16|::from_halves(@f32_8_sq, @|f32x8|::splat(16.0f32)));
    let f32_16_cl: |simd|::Lanes<f32, 16> = |f32x16|::clamp(@|f32x16|::neg(@f32_16_sq), @|f32x16|::splat(-3.0f32), @|f32x16|::splat(-1.5f32));
    let f64_2_cl: |simd|::Lanes<f64, 2> = |f64x2|::clamp(@|f64x2|::load(@[-2.0f64, 10.0f64]), @|f64x2|::splat(0.0f64), @|f64x2|::splat(5.0f64));
    let f64_4_sq: |simd|::Lanes<f64, 4> = |f64x4|::sqrt(@|f64x4|::load(@[4.0f64, 9.0f64, 16.0f64, 25.0f64]));
    let f64_8_div: |simd|::Lanes<f64, 8> = |f64x8|::div(@|f64x8|::from_halves(@f64_4_sq, @f64_4_sq), @|f64x8|::splat(2.0f64));
    let f64_8_cl: |simd|::Lanes<f64, 8> = |f64x8|::clamp(@f64_8_div, @|f64x8|::splat(1.5f64), @|f64x8|::splat(2.0f64));
    let f64_8_ne: u64 = |mask|::to_bitmask_u64x8(@|f64x8|::cmp_ne(@f64_8_cl, @|f64x8|::splat(2.0f64)));

    let ok_flt: bool8 =
        f32_4_cl.values[0] == 0.0f32
        && f32_4_cl.values[3] == 4.0f32
        && f32_8_sq.values[7] == 8.0f32
        && f32_16_sq.values[15] == 4.0f32
        && f32_16_cl.values[0] == -1.5f32
        && f32_16_cl.values[15] == -3.0f32
        && f64_2_cl.values[0] == 0.0f64
        && f64_2_cl.values[1] == 5.0f64
        && f64_4_sq.values[3] == 5.0f64
        && f64_8_cl.values[0] == 1.5f64
        && f64_8_cl.values[7] == 2.0f64
        && f64_8_ne == 51u64;

    transition ok_8 && ok_16 && ok_32 && ok_64 && ok_wide_int && ok_flt {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_silent_return_under_each_selection(source);

    for selected in SELECTIONS {
        let scratch = selected_project_source(source, selected);
        let build = scratch.path().join("build.omg");
        let base = fs::read_to_string(&build).unwrap();
        for target in ["linux_x86_64", "linux_arm64"] {
            let build_source = base
                .lines()
                .filter(|line| !line.contains("Build::bind(") || line.contains(target))
                .collect::<Vec<_>>()
                .join("\n");
            fs::write(&build, build_source).unwrap();
            let (output, report) =
                observations::run(&scratch, &["build", "--target", target], &["build.omg"]);
            assert!(
                output.status.success(),
                "{target} build ({selected:?}): {report}"
            );
        }
    }
}

#[test]
fn unaligned_u32_u64_le_rejects_unproven_bounds() {
    let cases = [
        (
            "load_u64_le with off + 7 <= len",
            r#"
use {omega}/language/core/collections/byte_observation.omg as bytes;
public machine bad(buf: @[u8], off: u64) -> u64
requires embed(off) + 7 <= embed(buf.length)
reaches none {
    |bytes|::load_u64_le(buf, off)
}
public machine main() {}
"#,
        ),
        (
            "store_u32_le with off + 3 <= len",
            r#"
use {omega}/language/core/collections/byte_observation.omg as bytes;
public machine bad(buf: @mutable [u8], off: u64)
requires embed(off) + 3 <= embed(buf.length)
reaches none {
    |bytes|::store_u32_le(buf, off, 0u32);
}
public machine main() {}
"#,
        ),
        (
            "store_u64_le on shared slice",
            r#"
use {omega}/language/core/collections/byte_observation.omg as bytes;
public machine bad(buf: @[u8])
requires buf.length >= 8u64
reaches none {
    |bytes|::store_u64_le(buf, 0u64, 0u64);
}
public machine main() {}
"#,
        ),
    ];
    for (label, source) in cases {
        let scratch = project_source(source);
        let (output, report) = observations::run(&scratch, &["build"], &["build.omg"]);
        assert!(
            !output.status.success(),
            "{label} must be refused, but succeeded:\n{report}"
        );
    }
}

#[test]
fn hardware_vpslldq_vpsrldq_byte_shift_ops_match_psi_and_native() {
    let source = r#"
use {hardware}/simd/simd.omg as simd;
use {hardware}/simd/u8x16.omg as u8x16;
use {hardware}/simd/i8x16.omg as i8x16;
use {hardware}/x86_64/sse2.omg as x86_sse2;
use {hardware}/x86_64/x86_64.omg as x86;

public machine main() crashes? Trap {
    let raw: [u8; 16] = [
        10u8, 11u8, 12u8, 13u8, 14u8, 15u8, 16u8, 17u8,
        18u8, 19u8, 20u8, 21u8, 22u8, 23u8, 24u8, 25u8
    ];
    let v: |simd|::Lanes<u8, 16> = |u8x16|::load(@raw);

    // Count 0 (identity)
    let shl0: |simd|::Lanes<u8, 16> = |u8x16|::shift_elements_right_const::<0u64>(@v);
    let shr0: |simd|::Lanes<u8, 16> = |u8x16|::shift_elements_left_const::<0u64>(@v);

    // Count 1 and Count 4: must match dynamic shift_elements_{left,right}
    let shl1: |simd|::Lanes<u8, 16> = |u8x16|::shift_elements_right_const::<1u64>(@v);
    let shr1: |simd|::Lanes<u8, 16> = |u8x16|::shift_elements_left_const::<1u64>(@v);
    let shl4: |simd|::Lanes<u8, 16> = |u8x16|::shift_elements_right_const::<4u64>(@v);
    let shr4: |simd|::Lanes<u8, 16> = |u8x16|::shift_elements_left_const::<4u64>(@v);
    let dyn_shl4: |simd|::Lanes<u8, 16> = |u8x16|::shift_elements_right(@v, 4u64);
    let dyn_shr4: |simd|::Lanes<u8, 16> = |u8x16|::shift_elements_left(@v, 4u64);

    // Count 15 (maximum valid immediate)
    let shl15: |simd|::Lanes<u8, 16> = |u8x16|::shift_elements_right_const::<15u64>(@v);
    let shr15: |simd|::Lanes<u8, 16> = |u8x16|::shift_elements_left_const::<15u64>(@v);

    // Chained register-promoted shifts: shift right by 4, then shift left by 2 -> net right by 2 with top 2 zeroed
    let chained: |simd|::Lanes<u8, 16> = |u8x16|::shift_elements_left_const::<2u64>(@shl4);

    // x86_64 arch API wrappers
    let m: |x86|::M128i = |x86|::M128i { bytes: raw };
    let xm_l: |x86|::M128i = |x86_sse2|::mm_bslli_si128::<4u64>(@m);
    let xm_l2: |x86|::M128i = |x86_sse2|::mm_bslli_si128::<4u64>(@m);
    let xm_r: |x86|::M128i = |x86_sse2|::mm_bsrli_si128::<4u64>(@m);
    let xm_r2: |x86|::M128i = |x86_sse2|::mm_bsrli_si128::<4u64>(@m);

    // i8x16 wrappers
    let iv: |simd|::Lanes<i8, 16> = |i8x16|::load(@[
        -8i8, -7i8, -6i8, -5i8, -4i8, -3i8, -2i8, -1i8,
        1i8, 2i8, 3i8, 4i8, 5i8, 6i8, 7i8, 8i8
    ]);
    let i_left: |simd|::Lanes<i8, 16> = |i8x16|::shift_elements_left_const::<3u64>(@iv);
    let i_right: |simd|::Lanes<i8, 16> = |i8x16|::shift_elements_right_const::<3u64>(@iv);

    let ok: bool8 =
        shl0.values[0] == 10u8 && shl0.values[15] == 25u8
        && shr0.values[0] == 10u8 && shr0.values[15] == 25u8
        && shl1.values[0] == 0u8 && shl1.values[1] == 10u8 && shl1.values[15] == 24u8
        && shr1.values[0] == 11u8 && shr1.values[14] == 25u8 && shr1.values[15] == 0u8
        && shl4.values[0] == 0u8 && shl4.values[3] == 0u8 && shl4.values[4] == 10u8 && shl4.values[15] == 21u8
        && shr4.values[0] == 14u8 && shr4.values[11] == 25u8 && shr4.values[12] == 0u8 && shr4.values[15] == 0u8
        && shl4.values[4] == dyn_shl4.values[4] && shl4.values[15] == dyn_shl4.values[15]
        && shr4.values[0] == dyn_shr4.values[0] && shr4.values[11] == dyn_shr4.values[11]
        && shl15.values[0] == 0u8 && shl15.values[14] == 0u8 && shl15.values[15] == 10u8
        && shr15.values[0] == 25u8 && shr15.values[1] == 0u8 && shr15.values[15] == 0u8
        && chained.values[0] == 0u8 && chained.values[1] == 0u8 && chained.values[2] == 10u8
        && chained.values[13] == 21u8 && chained.values[14] == 0u8 && chained.values[15] == 0u8
        && xm_l.bytes[0] == 0u8 && xm_l.bytes[4] == 10u8 && xm_l.bytes[15] == 21u8
        && xm_l2.bytes[4] == 10u8
        && xm_r.bytes[0] == 14u8 && xm_r.bytes[11] == 25u8 && xm_r.bytes[12] == 0u8
        && xm_r2.bytes[0] == 14u8
        && i_left.values[0] == -5i8 && i_left.values[12] == 8i8 && i_left.values[13] == 0i8
        && i_right.values[0] == 0i8 && i_right.values[2] == 0i8 && i_right.values[3] == -8i8 && i_right.values[15] == 5i8;

    transition ok {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_silent_return_under_each_selection(source);

    for selected in SELECTIONS {
        let scratch = selected_project_source(source, selected);
        let build = scratch.path().join("build.omg");
        let base = fs::read_to_string(&build).unwrap();
        for target in ["linux_x86_64", "linux_arm64"] {
            let build_source = base
                .lines()
                .filter(|line| !line.contains("Build::bind(") || line.contains(target))
                .collect::<Vec<_>>()
                .join("\n");
            fs::write(&build, build_source).unwrap();
            let (output, report) =
                observations::run(&scratch, &["build", "--target", target], &["build.omg"]);
            assert!(
                output.status.success(),
                "{target} build ({selected:?}): {report}"
            );
        }
    }
}

#[test]
fn hardware_vpslldq_vpsrldq_rejects_count_16() {
    let cases = [
        (
            "mm_bslli_si128 count 16",
            r#"
use {hardware}/x86_64/sse2.omg as x86_sse2;
use {hardware}/x86_64/x86_64.omg as x86;
public machine bad(a: @|x86|::M128i) -> |x86|::M128i {
    |x86_sse2|::mm_bslli_si128::<16u64>(a)
}
public machine main() {}
"#,
        ),
        (
            "u8x16 shift_elements_left_const count 16",
            r#"
use {hardware}/simd/simd.omg as simd;
use {hardware}/simd/u8x16.omg as u8x16;
public machine bad(a: @|simd|::Lanes<u8, 16>) -> |simd|::Lanes<u8, 16> {
    |u8x16|::shift_elements_left_const::<16u64>(a)
}
public machine main() {}
"#,
        ),
    ];
    for (label, source) in cases {
        let scratch = project_source(source);
        let (output, report) = observations::run(&scratch, &["build"], &["build.omg"]);
        assert!(
            !output.status.success(),
            "{label} must be refused, but succeeded:\n{report}"
        );
        assert!(
            !report.contains("expected an installed"),
            "{label} failed on import instead of shift-count contract:\n{report}"
        );
    }
}

#[test]
fn portable_simd_unaligned_le_slice_loads_stores_and_swap_bytes_match_psi_and_native() {
    let source = r#"
use {hardware}/simd/f32x16.omg as f32x16;
use {hardware}/simd/f32x4.omg as f32x4;
use {hardware}/simd/f32x8.omg as f32x8;
use {hardware}/simd/f64x2.omg as f64x2;
use {hardware}/simd/f64x4.omg as f64x4;
use {hardware}/simd/f64x8.omg as f64x8;
use {hardware}/simd/i16x8.omg as i16x8;
use {hardware}/simd/i32x4.omg as i32x4;
use {hardware}/simd/i64x2.omg as i64x2;
use {hardware}/simd/simd.omg as simd;
use {hardware}/simd/u16x8.omg as u16x8;
use {hardware}/simd/u32x16.omg as u32x16;
use {hardware}/simd/u32x4.omg as u32x4;
use {hardware}/simd/u32x8.omg as u32x8;
use {hardware}/simd/u64x2.omg as u64x2;
use {hardware}/simd/u64x4.omg as u64x4;
use {hardware}/simd/u64x8.omg as u64x8;

public machine main() crashes? Trap {
    mutable buf: [u8; 67] = [
        0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8,
        0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8,
        0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8,
        0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8,
        0u8, 0u8, 0u8
    ];

    // Use unaligned offset = 3 across every lane width to exercise unaligned word loads/stores.
    let v_u16: |simd|::Lanes<u16, 8> = |u16x8|::load(@[
        1u16, 258u16, 4660u16, 65535u16, 32768u16, 1000u16, 42u16, 61680u16
    ]);
    |u16x8|::store_le_bytes(@mutable buf[..], 3u64, @v_u16);
    let r_u16: |simd|::Lanes<u16, 8> = |u16x8|::from_le_bytes(@buf[..], 3u64);
    let ok_u16: bool8 =
        r_u16.values[0] == 1u16
        && r_u16.values[1] == 258u16
        && r_u16.values[3] == 65535u16
        && r_u16.values[7] == 61680u16
        && buf[3] == 1u8 && buf[4] == 0u8 && buf[5] == 2u8 && buf[6] == 1u8;

    let v_i16: |simd|::Lanes<i16, 8> = |i16x8|::load(@[
        -32768i16, -1i16, 0i16, 1i16, 32767i16, -12345i16, 23456i16, -42i16
    ]);
    |i16x8|::store_le_bytes(@mutable buf[..], 3u64, @v_i16);
    let r_i16: |simd|::Lanes<i16, 8> = |i16x8|::from_le_bytes(@buf[..], 3u64);
    let ok_i16: bool8 =
        r_i16.values[0] == -32768i16
        && r_i16.values[1] == -1i16
        && r_i16.values[4] == 32767i16
        && r_i16.values[5] == -12345i16
        && r_i16.values[7] == -42i16;

    let v_u32: |simd|::Lanes<u32, 4> = |u32x4|::load(@[
        16909060u32, 305419896u32, 4294967295u32, 2147483648u32
    ]);
    |u32x4|::store_slice_le(@mutable buf[..], 3u64, @v_u32);
    let r_u32: |simd|::Lanes<u32, 4> = |u32x4|::from_slice_le(@buf[..], 3u64);
    let sw_u32: |simd|::Lanes<u32, 4> = |u32x4|::swap_bytes(@r_u32);
    let ok_u32: bool8 =
        r_u32.values[0] == 16909060u32
        && r_u32.values[1] == 305419896u32
        && r_u32.values[2] == 4294967295u32
        && r_u32.values[3] == 2147483648u32
        && sw_u32.values[0] == 67305985u32
        && sw_u32.values[1] == 2018915346u32
        && sw_u32.values[3] == 128u32;

    let v_i32: |simd|::Lanes<i32, 4> = |i32x4|::load(@[
        -2147483648i32, -1i32, 16909060i32, 2147483647i32
    ]);
    |i32x4|::store_le_bytes(@mutable buf[..], 3u64, @v_i32);
    let r_i32: |simd|::Lanes<i32, 4> = |i32x4|::from_le_bytes(@buf[..], 3u64);
    let sw_i32: |simd|::Lanes<i32, 4> = |i32x4|::swap_bytes(@r_i32);
    let ok_i32: bool8 =
        r_i32.values[0] == -2147483648i32
        && r_i32.values[1] == -1i32
        && r_i32.values[2] == 16909060i32
        && r_i32.values[3] == 2147483647i32
        && sw_i32.values[0] == 128i32
        && sw_i32.values[2] == 67305985i32;

    let v_f32: |simd|::Lanes<f32, 4> = |f32x4|::load(@[-3.5f32, 0.25f32, 128.0f32, 42.125f32]);
    |f32x4|::store_le_bytes(@mutable buf[..], 3u64, @v_f32);
    let r_f32: |simd|::Lanes<f32, 4> = |f32x4|::from_le_bytes(@buf[..], 3u64);
    let ok_f32: bool8 =
        r_f32.values[0] == -3.5f32
        && r_f32.values[1] == 0.25f32
        && r_f32.values[2] == 128.0f32
        && r_f32.values[3] == 42.125f32;

    let v_u64: |simd|::Lanes<u64, 2> = |u64x2|::load(@[
        72623859790382856u64, 18446744073709551615u64
    ]);
    |u64x2|::store_le_bytes(@mutable buf[..], 3u64, @v_u64);
    let r_u64: |simd|::Lanes<u64, 2> = |u64x2|::from_le_bytes(@buf[..], 3u64);
    let sw_u64: |simd|::Lanes<u64, 2> = |u64x2|::swap_bytes(@r_u64);
    let ok_u64: bool8 =
        r_u64.values[0] == 72623859790382856u64
        && r_u64.values[1] == 18446744073709551615u64
        && sw_u64.values[0] == 578437695752307201u64
        && sw_u64.values[1] == 18446744073709551615u64;

    let v_i64: |simd|::Lanes<i64, 2> = |i64x2|::load(@[-9223372036854775808i64, 72623859790382856i64]);
    |i64x2|::store_le_bytes(@mutable buf[..], 3u64, @v_i64);
    let r_i64: |simd|::Lanes<i64, 2> = |i64x2|::from_le_bytes(@buf[..], 3u64);
    let ok_i64: bool8 =
        r_i64.values[0] == -9223372036854775808i64
        && r_i64.values[1] == 72623859790382856i64;

    let v_f64: |simd|::Lanes<f64, 2> = |f64x2|::load(@[-12.75f64, 1024.0625f64]);
    |f64x2|::store_le_bytes(@mutable buf[..], 3u64, @v_f64);
    let r_f64: |simd|::Lanes<f64, 2> = |f64x2|::from_le_bytes(@buf[..], 3u64);
    let ok_f64: bool8 = r_f64.values[0] == -12.75f64 && r_f64.values[1] == 1024.0625f64;

    // Wider 256/512-bit store_le_bytes -> from_le_bytes roundtrips at unaligned offset = 3.
    let w_u32_16: |simd|::Lanes<u32, 16> = |u32x16|::from_halves(
        @|u32x8|::from_halves(@v_u32, @sw_u32),
        @|u32x8|::from_halves(@sw_u32, @v_u32)
    );
    |u32x16|::store_le_bytes(@mutable buf[..], 3u64, @w_u32_16);
    let r_u32_16: |simd|::Lanes<u32, 16> = |u32x16|::from_le_bytes(@buf[..], 3u64);

    let w_f32_16: |simd|::Lanes<f32, 16> = |f32x16|::from_halves(
        @|f32x8|::from_halves(@v_f32, @v_f32),
        @|f32x8|::from_halves(@v_f32, @v_f32)
    );
    |f32x16|::store_le_bytes(@mutable buf[..], 3u64, @w_f32_16);
    let r_f32_16: |simd|::Lanes<f32, 16> = |f32x16|::from_le_bytes(@buf[..], 3u64);

    let w_u64_8: |simd|::Lanes<u64, 8> = |u64x8|::from_halves(
        @|u64x4|::from_halves(@v_u64, @sw_u64),
        @|u64x4|::from_halves(@sw_u64, @v_u64)
    );
    |u64x8|::store_le_bytes(@mutable buf[..], 3u64, @w_u64_8);
    let r_u64_8: |simd|::Lanes<u64, 8> = |u64x8|::from_le_bytes(@buf[..], 3u64);

    let w_f64_8: |simd|::Lanes<f64, 8> = |f64x8|::from_halves(
        @|f64x4|::from_halves(@v_f64, @v_f64),
        @|f64x4|::from_halves(@v_f64, @v_f64)
    );
    |f64x8|::store_le_bytes(@mutable buf[..], 3u64, @w_f64_8);
    let r_f64_8: |simd|::Lanes<f64, 8> = |f64x8|::from_le_bytes(@buf[..], 3u64);

    let ok_wide: bool8 =
        r_u32_16.values[0] == 16909060u32
        && r_u32_16.values[4] == 67305985u32
        && r_u32_16.values[15] == 2147483648u32
        && r_f32_16.values[0] == -3.5f32
        && r_f32_16.values[15] == 42.125f32
        && r_u64_8.values[0] == 72623859790382856u64
        && r_u64_8.values[2] == 578437695752307201u64
        && r_u64_8.values[7] == 18446744073709551615u64
        && r_f64_8.values[0] == -12.75f64
        && r_f64_8.values[7] == 1024.0625f64;

    transition ok_u16 && ok_i16 && ok_u32 && ok_i32 && ok_f32 && ok_u64 && ok_i64 && ok_f64 && ok_wide {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_silent_return_under_each_selection(source);

    for selected in SELECTIONS {
        let scratch = selected_project_source(source, selected);
        let build = scratch.path().join("build.omg");
        let base = fs::read_to_string(&build).unwrap();
        for target in ["linux_x86_64", "linux_arm64"] {
            let build_source = base
                .lines()
                .filter(|line| !line.contains("Build::bind(") || line.contains(target))
                .collect::<Vec<_>>()
                .join("\n");
            fs::write(&build, build_source).unwrap();
            let (output, report) =
                observations::run(&scratch, &["build", "--target", target], &["build.omg"]);
            assert!(
                output.status.success(),
                "{target} build ({selected:?}): {report}"
            );
        }
    }
}

#[test]
fn portable_simd_store_le_bytes_rejects_short_buffer() {
    let source = r#"
use {hardware}/simd/simd.omg as simd;
use {hardware}/simd/u64x2.omg as u64x2;

public machine bad(dst: @mutable [u8], v: @|simd|::Lanes<u64, 2>)
requires dst.length >= 15u64 {
    |u64x2|::store_le_bytes(dst, 0u64, v);
}
public machine main() {}
"#;
    let scratch = project_source(source);
    let (output, report) = observations::run(&scratch, &["build"], &["build.omg"]);
    assert!(
        !output.status.success(),
        "store_le_bytes with length >= 15 must be refused, but succeeded:\n{report}"
    );
    assert!(
        !report.contains("expected an installed"),
        "store_le_bytes failed on import instead of buffer length contract:\n{report}"
    );
}

#[test]
fn packed_vcvtdq2ps_and_saturating_vcvttps2dq_match_psi_and_native() {
    let source = r#"
use {hardware}/aarch64/aarch64.omg as aarch64;
use {hardware}/aarch64/neon.omg as aarch64_neon;
use {hardware}/x86_64/sse2.omg as x86_64_sse2;
use {hardware}/x86_64/x86_64.omg as x86_64;
use {hardware}/simd/f32x16.omg as f32x16;
use {hardware}/simd/f32x4.omg as f32x4;
use {hardware}/simd/f32x8.omg as f32x8;
use {hardware}/simd/i32x4.omg as i32x4;
use {hardware}/simd/simd.omg as simd;

public machine main() crashes? Trap {
    // 1. i32x4 -> f32x4 (including exact, rounding, i32::MAX, i32::MIN).
    let i_a: |simd|::Lanes<i32, 4> = |i32x4|::load(@[0i32, -42i32, 16777217i32, 2147483647i32]);
    let f_a: |simd|::Lanes<f32, 4> = |f32x4|::from_i32x4(@i_a);
    let i_b: |simd|::Lanes<i32, 4> = |i32x4|::load(@[-2147483648i32, 1i32, -1i32, 123456i32]);
    let f_b: |simd|::Lanes<f32, 4> = |f32x4|::from_i32x4(@i_b);

    let ok_i2f: bool8 =
        f_a.values[0] == 0.0f32
        && f_a.values[1] == -42.0f32
        && f_a.values[2] == 16777216.0f32
        && f_a.values[3] == 2147483648.0f32
        && f_b.values[0] == -2147483648.0f32
        && f_b.values[1] == 1.0f32
        && f_b.values[2] == -1.0f32
        && f_b.values[3] == 123456.0f32;

    // 2. f32x4 -> i32x4 saturating truncation (in-range, boundaries, +/-inf, NaN).
    let f_inrange: |simd|::Lanes<f32, 4> = |f32x4|::load(@[0.0f32, -0.0f32, 3.9f32, -3.9f32]);
    let r_inrange: |simd|::Lanes<i32, 4> = |f32x4|::to_i32x4_saturating(@f_inrange);

    let f_bounds: |simd|::Lanes<f32, 4> = |f32x4|::load(@[
        2147483520.0f32, 2147483648.0f32, -2147483648.0f32, -1.0e20f32
    ]);
    let r_bounds: |simd|::Lanes<i32, 4> = |f32x4|::to_i32x4_saturating(@f_bounds);

    let f_special_num: |simd|::Lanes<f32, 4> = |f32x4|::load(@[1.0f32, -1.0f32, 0.0f32, 1.0e20f32]);
    let f_special_den: |simd|::Lanes<f32, 4> = |f32x4|::load(@[0.0f32, 0.0f32, 0.0f32, 1.0f32]);
    let f_special: |simd|::Lanes<f32, 4> = |f32x4|::div(@f_special_num, @f_special_den);
    let r_special: |simd|::Lanes<i32, 4> = |f32x4|::to_i32x4_saturating(@f_special);

    // Also test sqrt(-1.0) -> NaN -> 0.
    let f_neg_sqrt: |simd|::Lanes<f32, 4> = |f32x4|::sqrt(@|f32x4|::load(@[-1.0f32, 4.0f32, 9.0f32, -9.0f32]));
    let r_neg_sqrt: |simd|::Lanes<i32, 4> = |f32x4|::to_i32x4_saturating(@f_neg_sqrt);

    let ok_f2i: bool8 =
        r_inrange.values[0] == 0i32
        && r_inrange.values[1] == 0i32
        && r_inrange.values[2] == 3i32
        && r_inrange.values[3] == -3i32
        && r_bounds.values[0] == 2147483520i32
        && r_bounds.values[1] == 2147483647i32
        && r_bounds.values[2] == -2147483648i32
        && r_bounds.values[3] == -2147483648i32
        && r_special.values[0] == 2147483647i32
        && r_special.values[1] == -2147483648i32
        && r_special.values[2] == 0i32
        && r_special.values[3] == 2147483647i32
        && r_neg_sqrt.values[0] == 0i32
        && r_neg_sqrt.values[1] == 2i32
        && r_neg_sqrt.values[2] == 3i32
        && r_neg_sqrt.values[3] == 0i32;

    // 3. Wider f32x8 and f32x16 conversions.
    let i8_in: |simd|::Lanes<i32, 8> = |simd|::Lanes {
        values: [-10i32, -1i32, 0i32, 7i32, 100i32, -500i32, 2147483647i32, -2147483648i32]
    };
    let f8_out: |simd|::Lanes<f32, 8> = |f32x8|::from_i32x8(@i8_in);
    let i8_rt: |simd|::Lanes<i32, 8> = |f32x8|::to_i32x8_saturating(@f8_out);

    let i16_in: |simd|::Lanes<i32, 16> = |simd|::Lanes {
        values: [
            1i32, -2i32, 3i32, -4i32, 5i32, -6i32, 7i32, -8i32,
            9i32, -10i32, 11i32, -12i32, 13i32, -14i32, 2147483647i32, -2147483648i32
        ]
    };
    let f16_out: |simd|::Lanes<f32, 16> = |f32x16|::from_i32x16(@i16_in);
    let i16_rt: |simd|::Lanes<i32, 16> = |f32x16|::to_i32x16_saturating(@f16_out);

    let ok_wide: bool8 =
        f8_out.values[0] == -10.0f32
        && i8_rt.values[0] == -10i32
        && i8_rt.values[6] == 2147483647i32
        && i8_rt.values[7] == -2147483648i32
        && f16_out.values[13] == -14.0f32
        && i16_rt.values[0] == 1i32
        && i16_rt.values[14] == 2147483647i32
        && i16_rt.values[15] == -2147483648i32;

    // 4. Per-arch x86_64 and aarch64 intrinsic wrappers.
    let x_i: |x86_64|::M128i = |x86_64|::mm_setr_epi32(-7i32, 0i32, 19i32, 2147483647i32);
    let x_f: |x86_64|::M128 = |x86_64_sse2|::mm_cvtepi32_ps(@x_i);
    let x_rt: |x86_64|::M128i = |x86_64_sse2|::mm_cvttps_epi32(@x_f);
    let x_rt_f: |x86_64|::M128 = |x86_64_sse2|::mm_cvtepi32_ps(@x_rt);

    let a_i: |aarch64|::Int32x4 = |aarch64|::Int32x4 {
        lanes: [-7i32, 0i32, 19i32, 2147483647i32]
    };
    let a_f: |aarch64|::Float32x4 = |aarch64_neon|::vcvtq_f32_s32(@a_i);
    let a_rt: |aarch64|::Int32x4 = |aarch64_neon|::vcvtq_s32_f32(@a_f);

    let ok_arch: bool8 =
        x_f.lanes[0] == -7.0f32
        && x_f.lanes[2] == 19.0f32
        && x_f.lanes[3] == 2147483648.0f32
        && x_rt_f.lanes[0] == -7.0f32
        && x_rt_f.lanes[3] == 2147483648.0f32
        && a_f.lanes[0] == -7.0f32
        && a_f.lanes[3] == 2147483648.0f32
        && a_rt.lanes[0] == -7i32
        && a_rt.lanes[2] == 19i32
        && a_rt.lanes[3] == 2147483647i32;

    transition ok_i2f && ok_f2i && ok_wide && ok_arch {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_silent_return_under_each_selection(source);

    for selected in SELECTIONS {
        let scratch = selected_project_source(source, selected);
        let build = scratch.path().join("build.omg");
        let base = fs::read_to_string(&build).unwrap();
        for target in ["linux_x86_64", "linux_arm64"] {
            let build_source = base
                .lines()
                .filter(|line| !line.contains("Build::bind(") || line.contains(target))
                .collect::<Vec<_>>()
                .join("\n");
            fs::write(&build, build_source).unwrap();
            let (output, report) =
                observations::run(&scratch, &["build", "--target", target], &["build.omg"]);
            assert!(
                output.status.success(),
                "{target} build ({selected:?}): {report}"
            );
        }
    }
}

#[test]
fn packed_vcvtdq2ps_rejects_unsigned_lane_type() {
    let source = r#"
asm machine perform_vcvtdq2ps(dst: @write [f32; 4], src: @[u32; 4]) {
    vcvtdq2ps $dst, src;
    ret;
}
public machine bad(src: @[u32; 4]) -> [f32; 4] {
    mutable dst: [f32; 4];
    perform_vcvtdq2ps(@write dst, src);
    dst
}
public machine main() {}
"#;
    let scratch = project_source(source);
    let (output, report) = observations::run(&scratch, &["build"], &["build.omg"]);
    assert!(
        !output.status.success(),
        "vcvtdq2ps with [u32; 4] must be refused, but succeeded:\n{report}"
    );
}

#[test]
fn packed_vpalignr_byte_align_and_rotate_match_psi_and_native() {
    let source = r#"
use {hardware}/aarch64/aarch64.omg as aarch64;
use {hardware}/aarch64/neon.omg as aarch64_neon;
use {hardware}/x86_64/ssse3.omg as x86_64_ssse3;
use {hardware}/x86_64/x86_64.omg as x86_64;
use {hardware}/simd/i8x16.omg as i8x16;
use {hardware}/simd/simd.omg as simd;
use {hardware}/simd/u8x16.omg as u8x16;

use {omega}/language/core/hardware/x86_64.omg as cpu;

public machine main() crashes? Trap {
    let lo_arr: [u8; 16] = [
        0u8, 1u8, 2u8, 3u8, 4u8, 5u8, 6u8, 7u8,
        8u8, 9u8, 10u8, 11u8, 12u8, 13u8, 14u8, 15u8
    ];
    let hi_arr: [u8; 16] = [
        16u8, 17u8, 18u8, 19u8, 20u8, 21u8, 22u8, 23u8,
        24u8, 25u8, 26u8, 27u8, 28u8, 29u8, 30u8, 31u8
    ];
    let lo: |simd|::Lanes<u8, 16> = |u8x16|::load(@lo_arr);
    let hi: |simd|::Lanes<u8, 16> = |u8x16|::load(@hi_arr);

    // Portable align_right_const for counts 0, 1, 4, 15.
    let a0: |simd|::Lanes<u8, 16> = |u8x16|::align_right_const::<0u64>(@hi, @lo);
    let a1: |simd|::Lanes<u8, 16> = |u8x16|::align_right_const::<1u64>(@hi, @lo);
    let a4: |simd|::Lanes<u8, 16> = |u8x16|::align_right_const::<4u64>(@hi, @lo);
    let a15: |simd|::Lanes<u8, 16> = |u8x16|::align_right_const::<15u64>(@hi, @lo);

    // Portable rotate_elements_left_const and rotate_elements_right_const (u8x16 + i8x16).
    let rl3: |simd|::Lanes<u8, 16> = |u8x16|::rotate_elements_left_const::<3u64>(@lo);
    let rr3: |simd|::Lanes<u8, 16> = |u8x16|::rotate_elements_right_const::<3u64>(@lo);
    let rr0: |simd|::Lanes<u8, 16> = |u8x16|::rotate_elements_right_const::<0u64>(@lo);
    let rr_rt: |simd|::Lanes<u8, 16> = |u8x16|::rotate_elements_right_const::<3u64>(@rl3);

    let s_lo: |simd|::Lanes<i8, 16> = |simd|::Lanes {
        values: [
            -8i8, -7i8, -6i8, -5i8, -4i8, -3i8, -2i8, -1i8,
            0i8, 1i8, 2i8, 3i8, 4i8, 5i8, 6i8, 7i8
        ]
    };
    let s_hi: |simd|::Lanes<i8, 16> = |simd|::Lanes {
        values: [
            10i8, 11i8, 12i8, 13i8, 14i8, 15i8, 16i8, 17i8,
            18i8, 19i8, 20i8, 21i8, 22i8, 23i8, 24i8, 25i8
        ]
    };
    let s_al: |simd|::Lanes<i8, 16> = |i8x16|::align_right_const::<5u64>(@s_hi, @s_lo);
    let s_rl: |simd|::Lanes<i8, 16> = |i8x16|::rotate_elements_left_const::<2u64>(@s_lo);
    let s_rr: |simd|::Lanes<i8, 16> = |i8x16|::rotate_elements_right_const::<2u64>(@s_lo);

    // Per-arch wrappers: Intel mm_alignr_epi8(high, low) vs Arm vextq_u8(low, high).
    let arm_lo: |aarch64|::Uint8x16 = |aarch64|::Uint8x16 { lanes: lo_arr };
    let arm_hi: |aarch64|::Uint8x16 = |aarch64|::Uint8x16 { lanes: hi_arr };
    let arm_res: |aarch64|::Uint8x16 = |aarch64_neon|::vextq_u8::<4u64>(@arm_lo, @arm_hi);

    let arm_slo: |aarch64|::Int8x16 = |aarch64|::Int8x16 { lanes: s_lo.values };
    let arm_shi: |aarch64|::Int8x16 = |aarch64|::Int8x16 { lanes: s_hi.values };
    let arm_sres: |aarch64|::Int8x16 = |aarch64_neon|::vextq_s8::<5u64>(@arm_slo, @arm_shi);

    let ok: bool8 =
        a0.values[0] == 0u8 && a0.values[15] == 15u8
        && a1.values[0] == 1u8 && a1.values[14] == 15u8 && a1.values[15] == 16u8
        && a4.values[0] == 4u8 && a4.values[11] == 15u8 && a4.values[12] == 16u8 && a4.values[15] == 19u8
        && a15.values[0] == 15u8 && a15.values[1] == 16u8 && a15.values[15] == 30u8
        && rl3.values[0] == 3u8 && rl3.values[12] == 15u8 && rl3.values[13] == 0u8 && rl3.values[15] == 2u8
        && rr3.values[0] == 13u8 && rr3.values[2] == 15u8 && rr3.values[3] == 0u8 && rr3.values[15] == 12u8
        && rr0.values[0] == 0u8 && rr0.values[15] == 15u8
        && rr_rt.values[0] == 0u8 && rr_rt.values[7] == 7u8 && rr_rt.values[15] == 15u8
        && s_al.values[0] == -3i8 && s_al.values[10] == 7i8 && s_al.values[11] == 10i8 && s_al.values[15] == 14i8
        && s_rl.values[0] == -6i8 && s_rl.values[14] == -8i8 && s_rl.values[15] == -7i8
        && s_rr.values[0] == 6i8 && s_rr.values[1] == 7i8 && s_rr.values[2] == -8i8
        && arm_res.lanes[0] == 4u8 && arm_res.lanes[12] == 16u8 && arm_res.lanes[15] == 19u8
        && arm_sres.lanes[0] == -3i8 && arm_sres.lanes[11] == 10i8 && arm_sres.lanes[15] == 14i8;

    check_x86(hi_arr, lo_arr);
    transition ok {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}

machine check_x86(hi_arr: [u8; 16], lo_arr: [u8; 16]) crashes? Trap {
    match |cpu|::cpu_supports(|cpu|::Feature::Ssse3) {
        true -> exercise(hi_arr, lo_arr),
        false -> unavailable()
    };
    machine unavailable() {}
}

machine exercise(hi_arr: [u8; 16], lo_arr: [u8; 16])
    requires |cpu|::cpu_supports(|cpu|::Feature::Ssse3)
    crashes? Trap
{
    let x_hi: |x86_64|::M128i = |x86_64|::M128i { bytes: hi_arr };
    let x_lo: |x86_64|::M128i = |x86_64|::M128i { bytes: lo_arr };
    let x_res: |x86_64|::M128i = |x86_64_ssse3|::mm_alignr_epi8::<4u64>(@x_hi, @x_lo);
    let ok: bool8 =
        x_res.bytes[0] == 4u8 && x_res.bytes[12] == 16u8 && x_res.bytes[15] == 19u8;
    transition ok {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_silent_return_under_each_selection(source);

    for selected in SELECTIONS {
        let scratch = selected_project_source(source, selected);
        let build = scratch.path().join("build.omg");
        let base = fs::read_to_string(&build).unwrap();
        for target in ["linux_x86_64", "linux_arm64"] {
            let build_source = base
                .lines()
                .filter(|line| !line.contains("Build::bind(") || line.contains(target))
                .collect::<Vec<_>>()
                .join("\n");
            fs::write(&build, build_source).unwrap();
            let (output, report) =
                observations::run(&scratch, &["build", "--target", target], &["build.omg"]);
            assert!(
                output.status.success(),
                "{target} build ({selected:?}): {report}"
            );
        }
    }
}

#[test]
fn packed_vpalignr_rejects_out_of_range_count() {
    let source = r#"
asm machine perform_vpalignr(dst: @write [u8; 16], hi: @[u8; 16], lo: @[u8; 16]) {
    vpalignr $dst, hi, lo, 16;
    ret;
}
public machine bad(hi: @[u8; 16], lo: @[u8; 16]) -> [u8; 16] {
    mutable dst: [u8; 16];
    perform_vpalignr(@write dst, hi, lo);
    dst
}
public machine main() {}
"#;
    let scratch = project_source(source);
    let (output, report) = observations::run(&scratch, &["build"], &["build.omg"]);
    assert!(
        !output.status.success(),
        "vpalignr with count 16 must be refused, but succeeded:\n{report}"
    );
}

#[test]
fn packed_vpshufd_lane_shuffle_and_arch_wrappers_match_psi_and_native() {
    let source = r#"
use {hardware}/aarch64/aarch64.omg as aarch64;
use {hardware}/aarch64/neon.omg as aarch64_neon;
use {hardware}/x86_64/sse2.omg as x86_64_sse2;
use {hardware}/x86_64/x86_64.omg as x86_64;
use {hardware}/simd/f32x4.omg as f32x4;
use {hardware}/simd/i32x4.omg as i32x4;
use {hardware}/simd/simd.omg as simd;
use {hardware}/simd/u32x4.omg as u32x4;

public machine main() crashes? Trap {
    let u_arr: [u32; 4] = [10u32, 20u32, 30u32, 40u32];
    let u: |simd|::Lanes<u32, 4> = |u32x4|::load(@u_arr);

    // Portable u32x4 shuffles exercising all NEON fast paths (dup, mov, rev64, ext, rev64+ext) and general ins.
    let u_rev: |simd|::Lanes<u32, 4> = |u32x4|::reverse(@u);
    let u_splat2: |simd|::Lanes<u32, 4> = |u32x4|::splat_lane::<2u64>(@u);
    let u_id: |simd|::Lanes<u32, 4> = |u32x4|::shuffle_const::<228u64>(@u);
    let u_pair: |simd|::Lanes<u32, 4> = |u32x4|::shuffle_const::<177u64>(@u);
    let u_halves: |simd|::Lanes<u32, 4> = |u32x4|::shuffle_const::<78u64>(@u);
    let u_gen: |simd|::Lanes<u32, 4> = |u32x4|::shuffle_const::<114u64>(@u);
    let u_rl1: |simd|::Lanes<u32, 4> = |u32x4|::rotate_elements_left_const::<1u64>(@u);
    let u_rt: |simd|::Lanes<u32, 4> = |u32x4|::rotate_elements_right_const::<1u64>(@u_rl1);

    // Portable i32x4 and f32x4 shuffles.
    let s_arr: [i32; 4] = [-10i32, 20i32, -30i32, 40i32];
    let s: |simd|::Lanes<i32, 4> = |i32x4|::load(@s_arr);
    let s_rev: |simd|::Lanes<i32, 4> = |i32x4|::reverse(@s);
    let s_splat1: |simd|::Lanes<i32, 4> = |i32x4|::splat_lane::<1u64>(@s);
    let s_rl2: |simd|::Lanes<i32, 4> = |i32x4|::rotate_elements_left_const::<2u64>(@s);

    let f_arr: [f32; 4] = [1.5f32, -2.5f32, 3.25f32, 4.75f32];
    let f: |simd|::Lanes<f32, 4> = |f32x4|::load(@f_arr);
    let f_rev: |simd|::Lanes<f32, 4> = |f32x4|::reverse(@f);
    let f_splat3: |simd|::Lanes<f32, 4> = |f32x4|::splat_lane::<3u64>(@f);
    let f_rr1: |simd|::Lanes<f32, 4> = |f32x4|::rotate_elements_right_const::<1u64>(@f);

    // Per-arch x86_64 wrappers.
    let xi: |x86_64|::M128i = |x86_64|::mm_setr_epi32(10i32, 20i32, 30i32, 40i32);
    let xi_rev: |x86_64|::M128i = |x86_64_sse2|::mm_shuffle_epi32::<27u64>(@xi);
    let xf: |x86_64|::M128 = |x86_64|::M128 { lanes: f_arr };
    let xf_perm: |x86_64|::M128 = |x86_64_sse2|::mm_permute_ps::<114u64>(@xf);

    // Per-arch aarch64 wrappers.
    let au: |aarch64|::Uint32x4 = |aarch64|::Uint32x4 { lanes: u_arr };
    let as_: |aarch64|::Int32x4 = |aarch64|::Int32x4 { lanes: s_arr };
    let af: |aarch64|::Float32x4 = |aarch64|::Float32x4 { lanes: f_arr };
    let au_rev64: |aarch64|::Uint32x4 = |aarch64_neon|::vrev64q_u32(@au);
    let as_rev64: |aarch64|::Int32x4 = |aarch64_neon|::vrev64q_s32(@as_);
    let af_rev64: |aarch64|::Float32x4 = |aarch64_neon|::vrev64q_f32(@af);
    let au_dup0: |aarch64|::Uint32x4 = |aarch64_neon|::vdupq_laneq_u32::<0u64>(@au);
    let as_dup2: |aarch64|::Int32x4 = |aarch64_neon|::vdupq_laneq_s32::<2u64>(@as_);
    let af_dup1: |aarch64|::Float32x4 = |aarch64_neon|::vdupq_laneq_f32::<1u64>(@af);

    let ok: bool8 =
        u_rev.values[0] == 40u32 && u_rev.values[1] == 30u32 && u_rev.values[2] == 20u32 && u_rev.values[3] == 10u32
        && u_splat2.values[0] == 30u32 && u_splat2.values[1] == 30u32 && u_splat2.values[2] == 30u32 && u_splat2.values[3] == 30u32
        && u_id.values[0] == 10u32 && u_id.values[3] == 40u32
        && u_pair.values[0] == 20u32 && u_pair.values[1] == 10u32 && u_pair.values[2] == 40u32 && u_pair.values[3] == 30u32
        && u_halves.values[0] == 30u32 && u_halves.values[1] == 40u32 && u_halves.values[2] == 10u32 && u_halves.values[3] == 20u32
        && u_gen.values[0] == 30u32 && u_gen.values[1] == 10u32 && u_gen.values[2] == 40u32 && u_gen.values[3] == 20u32
        && u_rl1.values[0] == 20u32 && u_rl1.values[3] == 10u32
        && u_rt.values[0] == 10u32 && u_rt.values[1] == 20u32 && u_rt.values[2] == 30u32 && u_rt.values[3] == 40u32
        && s_rev.values[0] == 40i32 && s_rev.values[3] == -10i32
        && s_splat1.values[0] == 20i32 && s_splat1.values[3] == 20i32
        && s_rl2.values[0] == -30i32 && s_rl2.values[1] == 40i32 && s_rl2.values[2] == -10i32 && s_rl2.values[3] == 20i32
        && f_rev.values[0] == 4.75f32 && f_rev.values[3] == 1.5f32
        && f_splat3.values[0] == 4.75f32 && f_splat3.values[2] == 4.75f32
        && f_rr1.values[0] == 4.75f32 && f_rr1.values[1] == 1.5f32 && f_rr1.values[2] == -2.5f32 && f_rr1.values[3] == 3.25f32
        && xi_rev.bytes[0] == 40u8 && xi_rev.bytes[12] == 10u8
        && xf_perm.lanes[0] == 3.25f32 && xf_perm.lanes[1] == 1.5f32 && xf_perm.lanes[2] == 4.75f32 && xf_perm.lanes[3] == -2.5f32
        && au_rev64.lanes[0] == 20u32 && au_rev64.lanes[1] == 10u32 && au_rev64.lanes[2] == 40u32 && au_rev64.lanes[3] == 30u32
        && as_rev64.lanes[0] == 20i32 && as_rev64.lanes[1] == -10i32 && as_rev64.lanes[2] == 40i32 && as_rev64.lanes[3] == -30i32
        && af_rev64.lanes[0] == -2.5f32 && af_rev64.lanes[1] == 1.5f32 && af_rev64.lanes[2] == 4.75f32 && af_rev64.lanes[3] == 3.25f32
        && au_dup0.lanes[0] == 10u32 && au_dup0.lanes[3] == 10u32
        && as_dup2.lanes[0] == -30i32 && as_dup2.lanes[3] == -30i32
        && af_dup1.lanes[0] == -2.5f32 && af_dup1.lanes[3] == -2.5f32;

    transition ok {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_silent_return_under_each_selection(source);

    for selected in SELECTIONS {
        let scratch = selected_project_source(source, selected);
        let build = scratch.path().join("build.omg");
        let base = fs::read_to_string(&build).unwrap();
        for target in ["linux_x86_64", "linux_arm64"] {
            let build_source = base
                .lines()
                .filter(|line| !line.contains("Build::bind(") || line.contains(target))
                .collect::<Vec<_>>()
                .join("\n");
            fs::write(&build, build_source).unwrap();
            let (output, report) =
                observations::run(&scratch, &["build", "--target", target], &["build.omg"]);
            assert!(
                output.status.success(),
                "{target} build ({selected:?}): {report}"
            );
        }
    }
}

#[test]
fn packed_vpshufd_rejects_out_of_range_control() {
    let source = r#"
asm machine perform_vpshufd(dst: @write [u32; 4], src: @[u32; 4]) {
    vpshufd $dst, src, 256;
    ret;
}
public machine bad(src: @[u32; 4]) -> [u32; 4] {
    mutable dst: [u32; 4];
    perform_vpshufd(@write dst, src);
    dst
}
public machine main() {}
"#;
    let scratch = project_source(source);
    let (output, report) = observations::run(&scratch, &["build"], &["build.omg"]);
    assert!(
        !output.status.success(),
        "vpshufd with control 256 must be refused, but succeeded:\n{report}"
    );
}

#[test]
fn hardware_vminps_vmaxps_vminpd_vmaxpd_match_psi_and_native() {
    let source = r#"
use {omega}/language/core/float/float.omg as flt;
use {hardware}/aarch64/aarch64.omg as arm;
use {hardware}/aarch64/neon.omg as arm_neon;
use {hardware}/x86_64/sse2.omg as x86_sse2;
use {hardware}/x86_64/x86_64.omg as x86;
use {hardware}/simd/f32x4.omg as f32x4;
use {hardware}/simd/f32x8.omg as f32x8;
use {hardware}/simd/f64x2.omg as f64x2;
use {hardware}/simd/f64x4.omg as f64x4;
use {hardware}/simd/simd.omg as simd;

public machine main() crashes? Trap {
    let pos0_32: f32 = 0.0f32;
    let neg0_32: f32 = |flt|::from_bits(2147483648u32);
    let inf_32: f32 = |flt|::from_bits(2139095040u32);
    let ninf_32: f32 = |flt|::from_bits(4286578688u32);
    let nan_32: f32 = |flt|::from_bits(2143289344u32);

    // 1. f32x4 normal, signed zeros, infinities, and NaN (both operand orders + both NaN)
    let a32: |simd|::Lanes<f32, 4> = |f32x4|::load(@[-3.5f32, neg0_32, pos0_32, inf_32]);
    let b32: |simd|::Lanes<f32, 4> = |f32x4|::load(@[2.25f32, pos0_32, neg0_32, ninf_32]);
    let mn32: |simd|::Lanes<f32, 4> = |f32x4|::min(@a32, @b32);
    let mx32: |simd|::Lanes<f32, 4> = |f32x4|::max(@a32, @b32);
    let cl32: |simd|::Lanes<f32, 4> = |f32x4|::clamp(@a32, @|f32x4|::splat(-1.0f32), @|f32x4|::splat(1.0f32));

    let na32: |simd|::Lanes<f32, 4> = |f32x4|::load(@[nan_32, 4.5f32, nan_32, -2.0f32]);
    let nb32: |simd|::Lanes<f32, 4> = |f32x4|::load(@[7.25f32, nan_32, nan_32, 3.0f32]);
    let nmn32: |simd|::Lanes<f32, 4> = |f32x4|::min(@na32, @nb32);
    let nmx32: |simd|::Lanes<f32, 4> = |f32x4|::max(@na32, @nb32);

    // 2. f64x2 normal, signed zeros, infinities, and NaN
    let pos0_64: f64 = 0.0f64;
    let neg0_64: f64 = |flt|::from_bits(9223372036854775808u64);
    let inf_64: f64 = |flt|::from_bits(9218868437227405312u64);
    let ninf_64: f64 = |flt|::from_bits(18442240474082181120u64);
    let nan_64: f64 = |flt|::from_bits(9221120237041090560u64);

    let a64: |simd|::Lanes<f64, 2> = |f64x2|::load(@[neg0_64, inf_64]);
    let b64: |simd|::Lanes<f64, 2> = |f64x2|::load(@[pos0_64, ninf_64]);
    let mn64: |simd|::Lanes<f64, 2> = |f64x2|::min(@a64, @b64);
    let mx64: |simd|::Lanes<f64, 2> = |f64x2|::max(@a64, @b64);

    let na64: |simd|::Lanes<f64, 2> = |f64x2|::load(@[nan_64, -5.5f64]);
    let nb64: |simd|::Lanes<f64, 2> = |f64x2|::load(@[9.25f64, nan_64]);
    let nmn64: |simd|::Lanes<f64, 2> = |f64x2|::min(@na64, @nb64);
    let nmx64: |simd|::Lanes<f64, 2> = |f64x2|::max(@na64, @nb64);

    let nn64: |simd|::Lanes<f64, 2> = |f64x2|::load(@[nan_64, pos0_64]);
    let nn64_b: |simd|::Lanes<f64, 2> = |f64x2|::load(@[nan_64, neg0_64]);
    let nn_mn64: |simd|::Lanes<f64, 2> = |f64x2|::min(@nn64, @nn64_b);
    let nn_mx64: |simd|::Lanes<f64, 2> = |f64x2|::max(@nn64, @nn64_b);

    // 3. Wider portable vectors & per-architecture wrappers
    let w32_a: |simd|::Lanes<f32, 8> = |f32x8|::from_halves(@a32, @na32);
    let w32_b: |simd|::Lanes<f32, 8> = |f32x8|::from_halves(@b32, @nb32);
    let w32_mn: |simd|::Lanes<f32, 8> = |f32x8|::min(@w32_a, @w32_b);
    let w64_a: |simd|::Lanes<f64, 4> = |f64x4|::from_halves(@a64, @na64);
    let w64_b: |simd|::Lanes<f64, 4> = |f64x4|::from_halves(@b64, @nb64);
    let w64_mx: |simd|::Lanes<f64, 4> = |f64x4|::max(@w64_a, @w64_b);

    let arm32_a: |arm|::Float32x4 = |arm|::Float32x4 { lanes: a32.values };
    let arm32_b: |arm|::Float32x4 = |arm|::Float32x4 { lanes: b32.values };
    let arm32_mn: |arm|::Float32x4 = |arm_neon|::vminnmq_f32(@arm32_a, @arm32_b);
    let arm32_mx: |arm|::Float32x4 = |arm_neon|::vmaxnmq_f32(@arm32_a, @arm32_b);
    let arm64_a: |arm|::Float64x2 = |arm|::Float64x2 { lanes: a64.values };
    let arm64_b: |arm|::Float64x2 = |arm|::Float64x2 { lanes: b64.values };
    let arm64_mn: |arm|::Float64x2 = |arm_neon|::vminnmq_f64(@arm64_a, @arm64_b);
    let arm64_mx: |arm|::Float64x2 = |arm_neon|::vmaxnmq_f64(@arm64_a, @arm64_b);

    let x32_a: |x86|::M128 = |x86|::M128 { lanes: a32.values };
    let x32_b: |x86|::M128 = |x86|::M128 { lanes: b32.values };
    let x32_mn: |x86|::M128 = |x86_sse2|::mm_min_ps(@x32_a, @x32_b);
    let x32_mx: |x86|::M128 = |x86_sse2|::mm_max_ps(@x32_a, @x32_b);
    let x64_a: |x86|::M128d = |x86|::M128d { lanes: a64.values };
    let x64_b: |x86|::M128d = |x86|::M128d { lanes: b64.values };
    let x64_mn: |x86|::M128d = |x86_sse2|::mm_min_pd(@x64_a, @x64_b);
    let x64_mx: |x86|::M128d = |x86_sse2|::mm_max_pd(@x64_a, @x64_b);

    let ok32: bool8 =
        mn32.values[0] == -3.5f32
        && |flt|::to_bits(mn32.values[1]) == 2147483648u32
        && |flt|::to_bits(mn32.values[2]) == 2147483648u32
        && mn32.values[3] == ninf_32
        && mx32.values[0] == 2.25f32
        && |flt|::to_bits(mx32.values[1]) == 0u32
        && |flt|::to_bits(mx32.values[2]) == 0u32
        && mx32.values[3] == inf_32
        && cl32.values[0] == -1.0f32
        && cl32.values[3] == 1.0f32
        && nmn32.values[0] == 7.25f32
        && nmn32.values[1] == 4.5f32
        && nmn32.values[2] != nmn32.values[2]
        && nmn32.values[3] == -2.0f32
        && nmx32.values[0] == 7.25f32
        && nmx32.values[1] == 4.5f32
        && nmx32.values[2] != nmx32.values[2]
        && nmx32.values[3] == 3.0f32;

    let ok64: bool8 =
        |flt|::to_bits(mn64.values[0]) == 9223372036854775808u64
        && mn64.values[1] == ninf_64
        && |flt|::to_bits(mx64.values[0]) == 0u64
        && mx64.values[1] == inf_64
        && nmn64.values[0] == 9.25f64
        && nmn64.values[1] == -5.5f64
        && nmx64.values[0] == 9.25f64
        && nmx64.values[1] == -5.5f64
        && nn_mn64.values[0] != nn_mn64.values[0]
        && |flt|::to_bits(nn_mn64.values[1]) == 9223372036854775808u64
        && nn_mx64.values[0] != nn_mx64.values[0]
        && |flt|::to_bits(nn_mx64.values[1]) == 0u64;

    let ok_wrappers: bool8 =
        w32_mn.values[0] == -3.5f32
        && w32_mn.values[4] == 7.25f32
        && w64_mx.values[1] == inf_64
        && w64_mx.values[3] == -5.5f64
        && arm32_mn.lanes[0] == -3.5f32
        && arm32_mx.lanes[0] == 2.25f32
        && arm64_mn.lanes[1] == ninf_64
        && arm64_mx.lanes[1] == inf_64
        && x32_mn.lanes[0] == -3.5f32
        && x32_mx.lanes[0] == 2.25f32
        && x64_mn.lanes[1] == ninf_64
        && x64_mx.lanes[1] == inf_64;

    transition ok32 && ok64 && ok_wrappers {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_silent_return_under_each_selection(source);

    for selected in SELECTIONS {
        let scratch = selected_project_source(source, selected);
        let build = scratch.path().join("build.omg");
        let base = fs::read_to_string(&build).unwrap();
        for target in ["linux_x86_64", "linux_arm64"] {
            let build_source = base
                .lines()
                .filter(|line| !line.contains("Build::bind(") || line.contains(target))
                .collect::<Vec<_>>()
                .join("\n");
            fs::write(&build, build_source).unwrap();
            let (output, report) = observations::run(
                &scratch,
                &["build", "--every-validator", "--target", target],
                &["build.omg"],
            );
            assert!(
                output.status.success(),
                "{target} build ({selected:?}): {report}"
            );
        }
    }
}

#[test]
fn if_convert_trampoline_diamond_and_flag_reuse_match_psi_and_native() {
    let source = r#"
machine step(off_s: u64, rng1: u64, pos_state: u64, neg_state: u64) -> u64 {
    let ge: bool8 = off_s >= rng1;
    let next_off: u64 = match ge {
        true -> off_s -% rng1,
        false -> off_s
    };
    let next_state: u64 = match ge {
        true -> neg_state,
        false -> pos_state
    };
    next_off +% (next_state <<% 16u64)
}

public machine main() crashes? Trap {
    let r0: u64 = step(10u64, 25u64, 3u64, 7u64);
    let r1: u64 = step(25u64, 25u64, 3u64, 7u64);
    let r2: u64 = step(40u64, 25u64, 3u64, 7u64);
    let ok: bool8 =
        r0 == (10u64 +% (3u64 <<% 16u64))
        && r1 == (0u64 +% (7u64 <<% 16u64))
        && r2 == (15u64 +% (7u64 <<% 16u64));
    transition ok {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_silent_return_under_each_selection(source);

    for selected in SELECTIONS {
        let scratch = selected_project_source(source, selected);
        let build = scratch.path().join("build.omg");
        let base = fs::read_to_string(&build).unwrap();
        for target in ["linux_x86_64", "macos_arm64"] {
            let build_source = base
                .lines()
                .filter(|line| !line.contains("Build::bind(") || line.contains(target))
                .collect::<Vec<_>>()
                .join("\n");
            fs::write(&build, build_source).unwrap();
            let (output, report) = observations::run(
                &scratch,
                &["build", "--every-validator", "--target", target],
                &["build.omg"],
            );
            assert!(
                output.status.success(),
                "{target} build ({selected:?}): {report}"
            );
        }
    }
}

#[test]
fn hardware_vnegps_vbslps_and_indexed_loads_match_psi_and_native() {
    let source = r#"
use {omega}/language/core/float/float.omg as flt;
use {hardware}/aarch64/aarch64.omg as arm;
use {hardware}/aarch64/neon.omg as arm_neon;
use {hardware}/x86_64/sse2.omg as x86_sse2;
use {hardware}/x86_64/x86_64.omg as x86;
use {hardware}/simd/f32x4.omg as f32x4;
use {hardware}/simd/mask.omg as mask;
use {hardware}/simd/simd.omg as simd;

machine slice_i32_sum(xs: @[i32], i0: u64, i1: u64) -> i32
requires i0 < xs.length && i1 < xs.length {
    xs[i0] +% xs[i1]
}

machine slice_f32_copy_add(src: @[f32], dst: @mutable [f32], i: u64, j: u64)
requires i < src.length && j < src.length && j < dst.length {
    dst[j] = src[i] + src[j];
}

public machine main() crashes? Trap {
    let pos0: f32 = 0.0f32;
    let neg0: f32 = |flt|::from_bits(2147483648u32);
    let ninf: f32 = |flt|::from_bits(4286578688u32);
    let pos_nan: f32 = |flt|::from_bits(2143289344u32);
    let neg_nan: f32 = |flt|::from_bits(4290772992u32);

    // 1. f32x4::neg: exact IEEE-754 sign-bit flip on +0.0, -0.0, 1.5, -inf, +NaN, -NaN
    let v0: |simd|::Lanes<f32, 4> = |f32x4|::load(@[pos0, neg0, 1.5f32, ninf]);
    let n0: |simd|::Lanes<f32, 4> = |f32x4|::neg(@v0);
    let v1: |simd|::Lanes<f32, 4> = |f32x4|::load(@[pos_nan, neg_nan, -3.25f32, 42.0f32]);
    let n1: |simd|::Lanes<f32, 4> = |f32x4|::neg(@v1);

    // 2. f32x4::select: canonical mask from cmp_lt
    let a: |simd|::Lanes<f32, 4> = |f32x4|::load(@[1.0f32, -2.0f32, 3.0f32, -4.0f32]);
    let b: |simd|::Lanes<f32, 4> = |f32x4|::load(@[10.0f32, 20.0f32, 30.0f32, 40.0f32]);
    let zero: |simd|::Lanes<f32, 4> = |f32x4|::splat(0.0f32);
    let m: |mask|::Mask<u32, 4> = |f32x4|::cmp_lt(@a, @zero);
    let sel: |simd|::Lanes<f32, 4> = |f32x4|::select(@m, @a, @b);

    // 3. Per-arch wrappers (aarch64::vnegq_f32/vbslq_f32 and x86_64::mm_neg_ps/mm_bitselect_ps)
    let arm_a: |arm|::Float32x4 = |arm|::Float32x4 { lanes: a.values };
    let arm_b: |arm|::Float32x4 = |arm|::Float32x4 { lanes: b.values };
    let arm_m: |arm|::Uint32x4 = |arm|::Uint32x4 { lanes: m.lanes };
    let arm_neg: |arm|::Float32x4 = |arm_neon|::vnegq_f32(@arm_a);
    let arm_sel: |arm|::Float32x4 = |arm_neon|::vbslq_f32(@arm_m, @arm_a, @arm_b);

    let x_a: |x86|::M128 = |x86|::M128 { lanes: a.values };
    let x_b: |x86|::M128 = |x86|::M128 { lanes: b.values };
    let x_neg: |x86|::M128 = |x86_sse2|::mm_neg_ps(@x_a);
    let x_sel: |x86|::M128 = |x86_sse2|::mm_bitselect_ps(@m.lanes, @x_a, @x_b);

    // 4. Slice-indexed i32 load and f32 load/store
    let i32_arr: [i32; 4] = [11i32, 22i32, 33i32, 44i32];
    let s_i32: i32 = slice_i32_sum(@i32_arr[..], 1u64, 3u64);
    let f32_src: [f32; 4] = [1.25f32, 2.5f32, 3.75f32, 5.0f32];
    mutable f32_dst: [f32; 4] = [0.0f32, 0.0f32, 0.0f32, 0.0f32];
    slice_f32_copy_add(@f32_src[..], @mutable f32_dst[..], 1u64, 3u64);

    let ok_neg: bool8 =
        |flt|::to_bits(n0.values[0]) == 2147483648u32
        && |flt|::to_bits(n0.values[1]) == 0u32
        && n0.values[2] == -1.5f32
        && |flt|::to_bits(n0.values[3]) == 2139095040u32
        && |flt|::to_bits(n1.values[0]) == 4290772992u32
        && |flt|::to_bits(n1.values[1]) == 2143289344u32
        && n1.values[2] == 3.25f32
        && n1.values[3] == -42.0f32;

    let ok_sel: bool8 =
        sel.values[0] == 10.0f32
        && sel.values[1] == -2.0f32
        && sel.values[2] == 30.0f32
        && sel.values[3] == -4.0f32
        && arm_neg.lanes[0] == -1.0f32
        && arm_sel.lanes[1] == -2.0f32
        && arm_sel.lanes[2] == 30.0f32
        && x_neg.lanes[1] == 2.0f32
        && x_sel.lanes[0] == 10.0f32
        && x_sel.lanes[3] == -4.0f32;

    let ok_idx: bool8 = s_i32 == 66i32 && f32_dst[3] == 7.5f32;

    transition ok_neg && ok_sel && ok_idx {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_silent_return_under_each_selection(source);

    for selected in SELECTIONS {
        let scratch = selected_project_source(source, selected);
        let build = scratch.path().join("build.omg");
        let base = fs::read_to_string(&build).unwrap();
        for target in ["linux_x86_64", "macos_arm64"] {
            let build_source = base
                .lines()
                .filter(|line| !line.contains("Build::bind(") || line.contains(target))
                .collect::<Vec<_>>()
                .join("\n");
            fs::write(&build, build_source).unwrap();
            let (output, report) = observations::run(
                &scratch,
                &["build", "--every-validator", "--target", target],
                &["build.omg"],
            );
            assert!(
                output.status.success(),
                "{target} build ({selected:?}): {report}"
            );
        }
    }
}

#[test]
fn dynamic_simd_splats_broadcast_in_register_and_match_psi_and_native() {
    let source = r#"
use {omega}/language/core/float/float.omg as flt;
use {hardware}/simd/simd.omg as simd;
use {hardware}/simd/u8x16.omg as u8x16;
use {hardware}/simd/i8x16.omg as i8x16;
use {hardware}/simd/i16x8.omg as i16x8;
use {hardware}/simd/u16x8.omg as u16x8;
use {hardware}/simd/i32x4.omg as i32x4;
use {hardware}/simd/u32x4.omg as u32x4;
use {hardware}/simd/f32x4.omg as f32x4;

machine check_u8(x: u8) -> bool8 {
    let z: [u8; 16] = [0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8];
    let zv: |simd|::Lanes<u8, 16> = |u8x16|::load(@z);
    let sv: |simd|::Lanes<u8, 16> = |u8x16|::splat(x);
    let r: |simd|::Lanes<u8, 16> = |u8x16|::wrapping_add(@zv, @sv);
    mutable out: [u8; 16];
    |u8x16|::store(@mutable out, @r);
    out[0] == x && out[1] == x && out[7] == x && out[8] == x && out[15] == x
}

machine check_i8(x: i8) -> bool8 {
    let z: [i8; 16] = [0i8, 0i8, 0i8, 0i8, 0i8, 0i8, 0i8, 0i8, 0i8, 0i8, 0i8, 0i8, 0i8, 0i8, 0i8, 0i8];
    let zv: |simd|::Lanes<i8, 16> = |i8x16|::load(@z);
    let sv: |simd|::Lanes<i8, 16> = |i8x16|::splat(x);
    let r: |simd|::Lanes<i8, 16> = |i8x16|::wrapping_add(@zv, @sv);
    mutable out: [i8; 16];
    |i8x16|::store(@mutable out, @r);
    out[0] == x && out[1] == x && out[7] == x && out[8] == x && out[15] == x
}

machine check_i16(x: i16) -> bool8 {
    let z: [i16; 8] = [0i16, 0i16, 0i16, 0i16, 0i16, 0i16, 0i16, 0i16];
    let zv: |simd|::Lanes<i16, 8> = |i16x8|::load(@z);
    let sv: |simd|::Lanes<i16, 8> = |i16x8|::splat(x);
    let r: |simd|::Lanes<i16, 8> = |i16x8|::wrapping_add(@zv, @sv);
    mutable out: [i16; 8];
    |i16x8|::store(@mutable out, @r);
    out[0] == x && out[1] == x && out[3] == x && out[4] == x && out[7] == x
}

machine check_u16(x: u16) -> bool8 {
    let z: [u16; 8] = [0u16, 0u16, 0u16, 0u16, 0u16, 0u16, 0u16, 0u16];
    let zv: |simd|::Lanes<u16, 8> = |u16x8|::load(@z);
    let sv: |simd|::Lanes<u16, 8> = |u16x8|::splat(x);
    let r: |simd|::Lanes<u16, 8> = |u16x8|::wrapping_add(@zv, @sv);
    mutable out: [u16; 8];
    |u16x8|::store(@mutable out, @r);
    out[0] == x && out[1] == x && out[3] == x && out[4] == x && out[7] == x
}

machine check_i32(x: i32) -> bool8 {
    let z: [i32; 4] = [0i32, 0i32, 0i32, 0i32];
    let zv: |simd|::Lanes<i32, 4> = |i32x4|::load(@z);
    let sv: |simd|::Lanes<i32, 4> = |i32x4|::splat(x);
    let r: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@zv, @sv);
    mutable out: [i32; 4];
    |i32x4|::store(@mutable out, @r);
    out[0] == x && out[1] == x && out[2] == x && out[3] == x
}

machine check_u32(x: u32) -> bool8 {
    let z: [u32; 4] = [0u32, 0u32, 0u32, 0u32];
    let zv: |simd|::Lanes<u32, 4> = |u32x4|::load(@z);
    let sv: |simd|::Lanes<u32, 4> = |u32x4|::splat(x);
    let r: |simd|::Lanes<u32, 4> = |u32x4|::wrapping_add(@zv, @sv);
    mutable out: [u32; 4];
    |u32x4|::store(@mutable out, @r);
    out[0] == x && out[1] == x && out[2] == x && out[3] == x
}

machine check_f32_bits(bits: u32) -> bool8 {
    let x: f32 = |flt|::from_bits(bits);
    let one: [f32; 4] = [1.0f32, 1.0f32, 1.0f32, 1.0f32];
    let ov: |simd|::Lanes<f32, 4> = |f32x4|::load(@one);
    let sv: |simd|::Lanes<f32, 4> = |f32x4|::splat(x);
    let r: |simd|::Lanes<f32, 4> = |f32x4|::mul(@ov, @sv);
    mutable out: [f32; 4];
    |f32x4|::store(@mutable out, @r);
    |flt|::to_bits(out[0]) == bits
        && |flt|::to_bits(out[1]) == bits
        && |flt|::to_bits(out[2]) == bits
        && |flt|::to_bits(out[3]) == bits
}

public machine main() crashes? Trap {
    let ok_u8: bool8 = check_u8(0u8) && check_u8(1u8) && check_u8(127u8) && check_u8(255u8);
    let ok_i8: bool8 = check_i8(-128i8) && check_i8(-1i8) && check_i8(0i8) && check_i8(127i8);
    let ok_i16: bool8 = check_i16(-32768i16)
        && check_i16(-1i16)
        && check_i16(0i16)
        && check_i16(1234i16)
        && check_i16(32767i16);
    let ok_u16: bool8 = check_u16(0u16) && check_u16(1u16) && check_u16(32768u16) && check_u16(65535u16);
    let ok_i32: bool8 = check_i32(-2147483648i32)
        && check_i32(-1i32)
        && check_i32(0i32)
        && check_i32(2147483647i32);
    let ok_u32: bool8 = check_u32(0u32)
        && check_u32(1u32)
        && check_u32(2147483648u32)
        && check_u32(4294967295u32);
    // +0.0, -0.0, +1.5, -42.25, canonical quiet NaN
    let ok_f32: bool8 = check_f32_bits(0u32)
        && check_f32_bits(2147483648u32)
        && check_f32_bits(1069547520u32)
        && check_f32_bits(3257466880u32)
        && check_f32_bits(2143289344u32);

    transition ok_u8 && ok_i8 && ok_i16 && ok_u16 && ok_i32 && ok_u32 && ok_f32 {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_silent_return_under_each_selection(source);

    for selected in SELECTIONS {
        let scratch = selected_project_source(source, selected);
        let build = scratch.path().join("build.omg");
        let base = fs::read_to_string(&build).unwrap();
        for target in ["linux_x86_64", "macos_arm64"] {
            let build_source = base
                .lines()
                .filter(|line| !line.contains("Build::bind(") || line.contains(target))
                .collect::<Vec<_>>()
                .join("\n");
            fs::write(&build, build_source).unwrap();
            let (output, report) = observations::run(
                &scratch,
                &["build", "--every-validator", "--target", target],
                &["build.omg"],
            );
            assert!(
                output.status.success(),
                "{target} build ({selected:?}): {report}"
            );
        }
    }
}

#[test]
fn packed_i32x4_unpack_transpose_matches_psi_and_native() {
    let source = r#"
use {hardware}/simd/i32x4.omg as i32x4;
use {hardware}/simd/simd.omg as simd;

public machine main() crashes? Trap {
    let a0: [i32; 4] = [-2147483648i32, -1i32, 0i32, 2147483647i32];
    let a1: [i32; 4] = [10i32, -20i32, 30i32, -40i32];
    let a2: [i32; 4] = [-100i32, 200i32, -300i32, 400i32];
    let a3: [i32; 4] = [7i32, 8i32, -9i32, -10i32];

    let r0: |simd|::Lanes<i32, 4> = |i32x4|::load(@a0);
    let r1: |simd|::Lanes<i32, 4> = |i32x4|::load(@a1);
    let r2: |simd|::Lanes<i32, 4> = |i32x4|::load(@a2);
    let r3: |simd|::Lanes<i32, 4> = |i32x4|::load(@a3);

    // 4x4 transpose in 8 unpack ops:
    // t0 = [a0[0], a1[0], a0[1], a1[1]]
    // t1 = [a0[2], a1[2], a0[3], a1[3]]
    // t2 = [a2[0], a3[0], a2[1], a3[1]]
    // t3 = [a2[2], a3[2], a2[3], a3[3]]
    let t0: |simd|::Lanes<i32, 4> = |i32x4|::unpack_low_i32(@r0, @r1);
    let t1: |simd|::Lanes<i32, 4> = |i32x4|::unpack_high_i32(@r0, @r1);
    let t2: |simd|::Lanes<i32, 4> = |i32x4|::unpack_low_i32(@r2, @r3);
    let t3: |simd|::Lanes<i32, 4> = |i32x4|::unpack_high_i32(@r2, @r3);

    let c0: |simd|::Lanes<i32, 4> = |i32x4|::unpack_low_i64(@t0, @t2);
    let c1: |simd|::Lanes<i32, 4> = |i32x4|::unpack_high_i64(@t0, @t2);
    let c2: |simd|::Lanes<i32, 4> = |i32x4|::unpack_low_i64(@t1, @t3);
    let c3: |simd|::Lanes<i32, 4> = |i32x4|::unpack_high_i64(@t1, @t3);

    mutable out0: [i32; 4];
    mutable out1: [i32; 4];
    mutable out2: [i32; 4];
    mutable out3: [i32; 4];
    |i32x4|::store(@mutable out0, @c0);
    |i32x4|::store(@mutable out1, @c1);
    |i32x4|::store(@mutable out2, @c2);
    |i32x4|::store(@mutable out3, @c3);

    let ok0: bool8 = out0[0] == -2147483648i32 && out0[1] == 10i32 && out0[2] == -100i32 && out0[3] == 7i32;
    let ok1: bool8 = out1[0] == -1i32 && out1[1] == -20i32 && out1[2] == 200i32 && out1[3] == 8i32;
    let ok2: bool8 = out2[0] == 0i32 && out2[1] == 30i32 && out2[2] == -300i32 && out2[3] == -9i32;
    let ok3: bool8 = out3[0] == 2147483647i32 && out3[1] == -40i32 && out3[2] == 400i32 && out3[3] == -10i32;

    transition ok0 && ok1 && ok2 && ok3 {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_silent_return_under_each_selection(source);

    for selected in SELECTIONS {
        let scratch = selected_project_source(source, selected);
        let build = scratch.path().join("build.omg");
        let base = fs::read_to_string(&build).unwrap();
        for target in ["linux_x86_64", "linux_arm64", "macos_arm64"] {
            let build_source = base
                .lines()
                .filter(|line| !line.contains("Build::bind(") || line.contains(target))
                .collect::<Vec<_>>()
                .join("\n");
            fs::write(&build, build_source).unwrap();
            let (output, report) = observations::run(
                &scratch,
                &["build", "--every-validator", "--target", target],
                &["build.omg"],
            );
            assert!(
                output.status.success(),
                "{target} build ({selected:?}): {report}"
            );
        }
    }
}

#[test]
fn packed_4x32_external_stores_coalesce_and_f32x4_shuffle_const_no_spills() {
    let source = r#"
use {hardware}/simd/u32x4.omg as u32x4;
use {hardware}/simd/i32x4.omg as i32x4;
use {hardware}/simd/i16x8.omg as i16x8;
use {hardware}/simd/f32x4.omg as f32x4;
use {hardware}/simd/simd.omg as simd;

public machine store_u32_le(
    dst: @mutable [u8],
    offset: u64,
    src: @[u8],
    src_off: u64,
    steps: u64
)
requires dst.length >= 16u64 && offset <= dst.length - 16u64
    && src.length >= 16u64 && src_off <= src.length - 16u64
terminates by steps {
    let v: |simd|::Lanes<u32, 4> = |u32x4|::from_slice_le(src, src_off);
    let doubled: |simd|::Lanes<u32, 4> = |u32x4|::wrapping_add(@v, @v);
    |u32x4|::store_slice_le(dst, offset, @doubled);
    transition steps > 1u64 {
        true -> store_u32_le(dst, offset, src, src_off, steps - 1u64),
        false -> {}
    }
}

public machine store_i32_le(
    dst: @mutable [u8],
    offset: u64,
    src: @[u8],
    src_off: u64,
    steps: u64
)
requires dst.length >= 16u64 && offset <= dst.length - 16u64
    && src.length >= 16u64 && src_off <= src.length - 16u64
terminates by steps {
    let v: |simd|::Lanes<i32, 4> = |i32x4|::from_le_bytes(src, src_off);
    let doubled: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v, @v);
    |i32x4|::store_le_bytes(dst, offset, @doubled);
    transition steps > 1u64 {
        true -> store_i32_le(dst, offset, src, src_off, steps - 1u64),
        false -> {}
    }
}

public machine store_f32_le(
    dst: @mutable [u8],
    offset: u64,
    src: @[u8],
    src_off: u64,
    steps: u64
)
requires dst.length >= 16u64 && offset <= dst.length - 16u64
    && src.length >= 16u64 && src_off <= src.length - 16u64
terminates by steps {
    let v: |simd|::Lanes<f32, 4> = |f32x4|::from_le_bytes(src, src_off);
    let doubled: |simd|::Lanes<f32, 4> = |f32x4|::add(@v, @v);
    |f32x4|::store_le_bytes(dst, offset, @doubled);
    transition steps > 1u64 {
        true -> store_f32_le(dst, offset, src, src_off, steps - 1u64),
        false -> {}
    }
}

public machine store_i16_le(
    dst: @mutable [u8],
    offset: u64,
    src: @[u8],
    src_off: u64,
    steps: u64
)
requires dst.length >= 16u64 && offset <= dst.length - 16u64
    && src.length >= 16u64 && src_off <= src.length - 16u64
terminates by steps {
    let v: |simd|::Lanes<i16, 8> = |i16x8|::from_le_bytes(src, src_off);
    let doubled: |simd|::Lanes<i16, 8> = |i16x8|::wrapping_add(@v, @v);
    |i16x8|::store_le_bytes(dst, offset, @doubled);
    transition steps > 1u64 {
        true -> store_i16_le(dst, offset, src, src_off, steps - 1u64),
        false -> {}
    }
}

public machine reverse_f32x4_helper(
    src: @[f32; 4],
    dst: @mutable [f32; 4],
    steps: u64
)
terminates by steps {
    let v: |simd|::Lanes<f32, 4> = |f32x4|::load(src);
    let doubled: |simd|::Lanes<f32, 4> = |f32x4|::add(@v, @v);
    let rev: |simd|::Lanes<f32, 4> = |f32x4|::reverse(@doubled);
    |f32x4|::store(dst, @rev);
    transition steps > 1u64 {
        true -> reverse_f32x4_helper(src, dst, steps - 1u64),
        false -> {}
    }
}

public machine main() crashes? Trap {
    let src_u32: [u8; 16] = [
        1u8, 0u8, 0u8, 0u8,
        2u8, 0u8, 0u8, 0u8,
        3u8, 0u8, 0u8, 0u8,
        4u8, 0u8, 0u8, 0u8
    ];
    mutable dst: [u8; 16];
    store_u32_le(@mutable dst[..], 0u64, @src_u32[..], 0u64, 1u64);
    let u_ok: bool8 = dst[0] == 2u8 && dst[4] == 4u8 && dst[8] == 6u8 && dst[12] == 8u8;

    let src_i32: [u8; 16] = [
        255u8, 255u8, 255u8, 255u8,
        5u8, 0u8, 0u8, 0u8,
        10u8, 0u8, 0u8, 0u8,
        20u8, 0u8, 0u8, 0u8
    ];
    store_i32_le(@mutable dst[..], 0u64, @src_i32[..], 0u64, 1u64);
    let i_ok: bool8 = dst[0] == 254u8 && dst[3] == 255u8 && dst[4] == 10u8 && dst[8] == 20u8 && dst[12] == 40u8;

    mutable f_in: [u8; 16];
    let vf_arr: [f32; 4] = [1.0f32, -2.0f32, 3.0f32, 4.0f32];
    let vf_init: |simd|::Lanes<f32, 4> = |f32x4|::load(@vf_arr);
    |f32x4|::store_le_bytes(@mutable f_in[..], 0u64, @vf_init);
    store_f32_le(@mutable dst[..], 0u64, @f_in[..], 0u64, 1u64);
    let f_loaded: |simd|::Lanes<f32, 4> = |f32x4|::from_le_bytes(@dst[..], 0u64);
    let f_ok: bool8 = f_loaded.values[0] == 2.0f32
        && f_loaded.values[1] == -4.0f32
        && f_loaded.values[2] == 6.0f32
        && f_loaded.values[3] == 8.0f32;

    let src_i16: [u8; 16] = [
        1u8, 0u8, 255u8, 255u8, 3u8, 0u8, 4u8, 0u8,
        5u8, 0u8, 6u8, 0u8, 7u8, 0u8, 8u8, 0u8
    ];
    store_i16_le(@mutable dst[..], 0u64, @src_i16[..], 0u64, 1u64);
    let i16_ok: bool8 = dst[0] == 2u8 && dst[2] == 254u8 && dst[3] == 255u8 && dst[14] == 16u8;

    let rev_in: [f32; 4] = [1.0f32, -2.0f32, 3.0f32, 4.0f32];
    mutable rev_out: [f32; 4];
    reverse_f32x4_helper(@rev_in, @mutable rev_out, 1u64);
    let rev: |simd|::Lanes<f32, 4> = |f32x4|::load(@rev_out);
    let splat2: |simd|::Lanes<f32, 4> = |f32x4|::splat_lane::<2>(@rev);
    let rot_l: |simd|::Lanes<f32, 4> = |f32x4|::rotate_elements_left_const::<1>(@rev);
    let rot_r: |simd|::Lanes<f32, 4> = |f32x4|::rotate_elements_right_const::<1>(@rev);
    let shuf_ok: bool8 = rev_out[0] == 8.0f32
        && rev_out[1] == 6.0f32
        && rev_out[2] == -4.0f32
        && rev_out[3] == 2.0f32
        && splat2.values[0] == -4.0f32
        && splat2.values[3] == -4.0f32
        && rot_l.values[0] == 6.0f32
        && rot_l.values[3] == 8.0f32
        && rot_r.values[0] == 2.0f32
        && rot_r.values[1] == 8.0f32;

    transition u_ok && i_ok && f_ok && i16_ok && shuf_ok {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_silent_return_under_each_selection(source);

    // The execution checks above include inlining. Keep these helpers
    // separate so each store and its own stack frame can be inspected.
    let scratch = selected_project_source(source, &["SelectedPackedVectorPromotion"]);
    let build = scratch.path().join("build.omg");
    let base = fs::read_to_string(&build).unwrap().replacen(
        "    Optimizations::enable(",
        "    Optimizations::disable(@mutable builder.optimizations, Optimization::SelectedAcyclicCallInlining);\n    Optimizations::enable(",
        1,
    );
    for target in ["linux_x86_64", "linux_arm64", "macos_arm64"] {
        let build_source = base
            .lines()
            .filter(|line| !line.contains("Build::bind(") || line.contains(target))
            .collect::<Vec<_>>()
            .join("\n");
        fs::write(&build, build_source).unwrap();
        let output_directory = format!("out-{target}");
        let (output, report) = observations::run(
            &scratch,
            &[
                "build",
                "--every-validator",
                "--target",
                target,
                "--build-dir",
                &output_directory,
            ],
            &["build.omg"],
        );
        assert!(output.status.success(), "{target} build failed:\n{report}");
    }

    if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
        let executable = scratch.path().join("out-macos_arm64/simd_lane_add");
        let run = std::process::Command::new(&executable).output().unwrap();
        assert_eq!(
            run.status.code(),
            Some(0),
            "macos_arm64 run failed: {run:?}"
        );

        let disassembler_output = std::process::Command::new("otool")
            .args(["-tV"])
            .arg(&executable)
            .output()
            .unwrap();
        assert!(disassembler_output.status.success());
        let text = String::from_utf8_lossy(&disassembler_output.stdout);
        let mut store16_zero_spill_count = 0usize;
        let mut saw_reverse = false;
        for section in text.split("\n_omega_terminal_machine_").skip(1) {
            let is_store_helper = (section.contains("add.4s")
                || section.contains("fadd.4s")
                || section.contains("add.8h"))
                && !section.contains("rev64.4s")
                && section.contains("ldr\tx")
                && section.contains("str\tq");
            if is_store_helper {
                assert!(
                    !section.contains("sub\tsp, sp"),
                    "expected zero-spill stack frame in store helper:\n{section}"
                );
                assert!(
                    !section.contains("str\tw"),
                    "expected coalesced 16B store with zero scalar `str w` in store helper:\n{section}"
                );
                store16_zero_spill_count += 1;
            }
            if section.contains("fadd.4s") && section.contains("rev64.4s") {
                saw_reverse = true;
                assert!(
                    !section.contains("sub\tsp, sp"),
                    "expected zero-spill stack frame in reverse_f32x4_helper:\n{section}"
                );
                assert!(
                    !section.contains("fmov"),
                    "expected register-only SIMD reverse with zero scalar fmov:\n{section}"
                );
                assert!(
                    section.contains("ext.16b"),
                    "expected rev64.4s + ext.16b in reverse_f32x4_helper:\n{section}"
                );
            }
        }
        assert!(
            store16_zero_spill_count >= 4,
            "expected all 4 store helpers (u32x4, i32x4, f32x4, i16x8) to emit 16B `str q` with zero spills, got {store16_zero_spill_count}:\n{text}"
        );
        assert!(
            saw_reverse,
            "expected reverse_f32x4_helper with rev64.4s in disassembly:\n{text}"
        );
    } else if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        let executable = scratch.path().join("out-linux_x86_64/simd_lane_add");
        let run = std::process::Command::new(&executable).output().unwrap();
        assert_eq!(
            run.status.code(),
            Some(0),
            "linux_x86_64 run failed: {run:?}"
        );
        let text = disassemble_linux_x86_64(&executable);
        assert!(
            text.contains("vpshufd"),
            "expected register-only vpshufd in linux_x86_64 disassembly:\n{text}"
        );
    }
}

#[test]
fn packed_i16x8_mul_add_sub_widen_add_and_u8x16_ext_match_psi_and_native() {
    let source = r#"
use {hardware}/simd/i16x8.omg as i16x8;
use {hardware}/simd/simd.omg as simd;
use {hardware}/simd/u8x16.omg as u8x16;
use {hardware}/simd/u8x8.omg as u8x8;

public machine main() crashes? Trap {
    // 1. i16x8::mul_add and i16x8::mul_sub (including negative values and wrapping overflow)
    let acc_arr: [i16; 8] = [100i16, -50i16, 32760i16, -32760i16, 10i16, 20i16, 30i16, 40i16];
    let a_arr: [i16; 8]   = [5i16, -3i16, 4i16, 5i16, 20i16, -20i16, 0i16, 100i16];
    let b_arr: [i16; 8]   = [7i16, 10i16, 4i16, 4i16, 3i16, 3i16, 123i16, -2i16];
    let acc: |simd|::Lanes<i16, 8> = |i16x8|::load(@acc_arr);
    let a: |simd|::Lanes<i16, 8> = |i16x8|::load(@a_arr);
    let b: |simd|::Lanes<i16, 8> = |i16x8|::load(@b_arr);

    let mla: |simd|::Lanes<i16, 8> = |i16x8|::mul_add(@acc, @a, @b);
    let mls: |simd|::Lanes<i16, 8> = |i16x8|::mul_sub(@acc, @a, @b);

    // Automatic NEON fusion paths: wrapping_add(acc, wrapping_mul(a, b)) and wrapping_sub(acc, wrapping_mul(a, b))
    let prod_add: |simd|::Lanes<i16, 8> = |i16x8|::wrapping_mul(@a, @b);
    let fused_mla: |simd|::Lanes<i16, 8> = |i16x8|::wrapping_add(@acc, @prod_add);
    let prod_sub: |simd|::Lanes<i16, 8> = |i16x8|::wrapping_mul(@a, @b);
    let fused_mls: |simd|::Lanes<i16, 8> = |i16x8|::wrapping_sub(@acc, @prod_sub);

    // 2. i16x8::widen_add_u8x8, widen_add_u8x8_lanes, and automatic widen_u8x8 + wrapping_add fusion
    let p0: [u8; 8] = [0u8, 1u8, 127u8, 128u8, 200u8, 255u8, 10u8, 42u8];
    let p1: [u8; 8] = [0u8, 255u8, 128u8, 128u8, 100u8, 255u8, 20u8, 58u8];
    let wa: |simd|::Lanes<i16, 8> = |i16x8|::widen_add_u8x8(@p0, @p1);
    let p0_lanes: |simd|::Lanes<u8, 8> = |u8x8|::load(@p0);
    let p1_lanes: |simd|::Lanes<u8, 8> = |u8x8|::load(@p1);
    let wa_lanes: |simd|::Lanes<i16, 8> = |i16x8|::widen_add_u8x8_lanes(@p0_lanes, @p1_lanes);
    let w0: |simd|::Lanes<i16, 8> = |i16x8|::widen_u8x8(@p0);
    let w1: |simd|::Lanes<i16, 8> = |i16x8|::widen_u8x8(@p1);
    let wa_fused: |simd|::Lanes<i16, 8> = |i16x8|::wrapping_add(@w0, @w1);

    // 3. u8x16::ext::<Imm> + i16x8::widen_add_low_u8x16 / widen_add_high_u8x16 (H.264 6-tap MC pattern)
    let lo_arr: [u8; 16] = [
        10u8, 20u8, 30u8, 40u8, 50u8, 60u8, 70u8, 80u8,
        90u8, 100u8, 110u8, 120u8, 130u8, 140u8, 150u8, 160u8
    ];
    let hi_arr: [u8; 16] = [
        170u8, 180u8, 190u8, 200u8, 210u8, 220u8, 230u8, 240u8,
        250u8, 255u8, 5u8, 15u8, 25u8, 35u8, 45u8, 55u8
    ];
    let v_lo: |simd|::Lanes<u8, 16> = |u8x16|::load(@lo_arr);
    let v_hi: |simd|::Lanes<u8, 16> = |u8x16|::load(@hi_arr);
    let t1: |simd|::Lanes<u8, 16> = |u8x16|::ext::<1u64>(@v_lo, @v_hi);
    let t2: |simd|::Lanes<u8, 16> = |u8x16|::ext::<2u64>(@v_lo, @v_hi);
    let t3: |simd|::Lanes<u8, 16> = |u8x16|::ext::<3u64>(@v_lo, @v_hi);
    let t4: |simd|::Lanes<u8, 16> = |u8x16|::ext::<4u64>(@v_lo, @v_hi);
    let t5: |simd|::Lanes<u8, 16> = |u8x16|::ext::<5u64>(@v_lo, @v_hi);
    let e15: |simd|::Lanes<u8, 16> = |u8x16|::ext::<15u64>(@v_lo, @v_hi);

    let k5: |simd|::Lanes<i16, 8> = |i16x8|::splat(5i16);
    let k20: |simd|::Lanes<i16, 8> = |i16x8|::splat(20i16);

    // 6-tap filter: (t0 + t5) - 5*(t1 + t4) + 20*(t2 + t3)
    let s05_lo: |simd|::Lanes<i16, 8> = |i16x8|::widen_add_low_u8x16(@v_lo, @t5);
    let s14_lo: |simd|::Lanes<i16, 8> = |i16x8|::widen_add_low_u8x16(@t1, @t4);
    let s23_lo: |simd|::Lanes<i16, 8> = |i16x8|::widen_add_low_u8x16(@t2, @t3);
    let tmp_lo: |simd|::Lanes<i16, 8> = |i16x8|::mul_sub(@s05_lo, @s14_lo, @k5);
    let tap_lo: |simd|::Lanes<i16, 8> = |i16x8|::mul_add(@tmp_lo, @s23_lo, @k20);

    let s05_hi: |simd|::Lanes<i16, 8> = |i16x8|::widen_add_high_u8x16(@v_lo, @t5);
    let s14_hi: |simd|::Lanes<i16, 8> = |i16x8|::widen_add_high_u8x16(@t1, @t4);
    let s23_hi: |simd|::Lanes<i16, 8> = |i16x8|::widen_add_high_u8x16(@t2, @t3);
    let tmp_hi: |simd|::Lanes<i16, 8> = |i16x8|::mul_sub(@s05_hi, @s14_hi, @k5);
    let tap_hi: |simd|::Lanes<i16, 8> = |i16x8|::mul_add(@tmp_hi, @s23_hi, @k20);

    let ok_mla: bool8 =
        mla.values[0] == 135i16 && mla.values[1] == -80i16
        && mla.values[2] == -32760i16 && mla.values[3] == -32740i16
        && mla.values[4] == 70i16 && mla.values[5] == -40i16
        && mla.values[6] == 30i16 && mla.values[7] == -160i16
        && fused_mla.values[0] == mla.values[0] && fused_mla.values[2] == mla.values[2]
        && fused_mla.values[7] == mla.values[7];

    let ok_mls: bool8 =
        mls.values[0] == 65i16 && mls.values[1] == -20i16
        && mls.values[2] == 32744i16 && mls.values[3] == 32756i16
        && mls.values[4] == -50i16 && mls.values[5] == 80i16
        && mls.values[6] == 30i16 && mls.values[7] == 240i16
        && fused_mls.values[0] == mls.values[0] && fused_mls.values[3] == mls.values[3]
        && fused_mls.values[7] == mls.values[7];

    let ok_wa: bool8 =
        wa.values[0] == 0i16 && wa.values[1] == 256i16 && wa.values[2] == 255i16
        && wa.values[3] == 256i16 && wa.values[4] == 300i16 && wa.values[5] == 510i16
        && wa.values[6] == 30i16 && wa.values[7] == 100i16
        && wa_lanes.values[5] == 510i16 && wa_lanes.values[7] == 100i16
        && wa_fused.values[0] == 0i16 && wa_fused.values[5] == 510i16;

    // For linear ramp step 10: (10+60) - 5*(20+50) + 20*(30+40) = 70 - 350 + 1400 = 1120 = 32 * 35
    // Lane 0 of tap_lo: 1120, lane 7 of tap_lo (base=80): 32 * 105 = 3360
    // Lane 0 of tap_hi (base=90): 32 * 115 = 3680
    // e15 = [160, 170, 180, ..., 250, 255, 5, 15, 25, 35, 45]
    let ok_ext_mc: bool8 =
        t1.values[0] == 20u8 && t1.values[15] == 170u8
        && t5.values[0] == 60u8 && t5.values[15] == 210u8
        && e15.values[0] == 160u8 && e15.values[1] == 170u8 && e15.values[15] == 45u8
        && s05_lo.values[0] == 70i16 && s05_hi.values[0] == 230i16
        && tap_lo.values[0] == 1120i16 && tap_lo.values[7] == 3360i16
        && tap_hi.values[0] == 3680i16;

    transition ok_mla && ok_mls && ok_wa && ok_ext_mc {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_silent_return_under_each_selection(source);

    for selected in SELECTIONS {
        let scratch = selected_project_source(source, selected);
        let build = scratch.path().join("build.omg");
        let base = fs::read_to_string(&build).unwrap();
        for target in ["linux_x86_64", "linux_arm64", "macos_arm64"] {
            let build_source = base
                .lines()
                .filter(|line| !line.contains("Build::bind(") || line.contains(target))
                .collect::<Vec<_>>()
                .join("\n");
            fs::write(&build, build_source).unwrap();
            let (output, report) = observations::run(
                &scratch,
                &["build", "--every-validator", "--target", target],
                &["build.omg"],
            );
            assert!(
                output.status.success(),
                "{target} build ({selected:?}): {report}"
            );
        }
    }
}

#[test]
fn packed_vmovmskps_and_vmovmskpd_match_psi_and_native() {
    let source = r#"
use {hardware}/simd/mask.omg as smask;
use {hardware}/simd/simd.omg as simd;
use {hardware}/simd/u32x4.omg as u32x4;
use {hardware}/simd/u64x2.omg as u64x2;

public machine main() crashes? Trap {
    let a32: |simd|::Lanes<u32, 4> = |u32x4|::load(@[10u32, 20u32, 30u32, 40u32]);
    let b32: |simd|::Lanes<u32, 4> = |u32x4|::load(@[10u32, 99u32, 30u32, 40u32]);
    let m32_eq: |smask|::Mask<u32, 4> = |u32x4|::cmp_eq(@a32, @b32);
    let m32_none: |smask|::Mask<u32, 4> = |smask|::splat_u32x4(false);
    let m32_all: |smask|::Mask<u32, 4> = |smask|::splat_u32x4(true);
    // Non-canonical inputs: only MSB (bit 31) selects each mask bit.
    let m32_msb: |smask|::Mask<u32, 4> = |smask|::Mask {
        lanes: [2147483647u32, 2147483648u32, 0u32, 2147483648u32]
    };

    let a64: |simd|::Lanes<u64, 2> = |u64x2|::load(@[100u64, 200u64]);
    let b64: |simd|::Lanes<u64, 2> = |u64x2|::load(@[999u64, 200u64]);
    let m64_eq: |smask|::Mask<u64, 2> = |u64x2|::cmp_eq(@a64, @b64);
    let m64_none: |smask|::Mask<u64, 2> = |smask|::splat_u64x2(false);
    let m64_all: |smask|::Mask<u64, 2> = |smask|::splat_u64x2(true);
    // Non-canonical inputs: only MSB (bit 63) selects each mask bit.
    let m64_msb: |smask|::Mask<u64, 2> = |smask|::Mask {
        lanes: [9223372036854775808u64, 9223372036854775807u64]
    };

    let ok32: bool8 =
        |smask|::to_bitmask_u32x4(@m32_eq) == 13u64
        && |smask|::any_u32x4(@m32_eq)
        && !|smask|::all_u32x4(@m32_eq)
        && |smask|::to_bitmask_u32x4(@m32_none) == 0u64
        && !|smask|::any_u32x4(@m32_none)
        && |smask|::to_bitmask_u32x4(@m32_all) == 15u64
        && |smask|::all_u32x4(@m32_all)
        && |smask|::to_bitmask_u32x4(@m32_msb) == 10u64;

    let ok64: bool8 =
        |smask|::to_bitmask_u64x2(@m64_eq) == 2u64
        && |smask|::any_u64x2(@m64_eq)
        && !|smask|::all_u64x2(@m64_eq)
        && |smask|::to_bitmask_u64x2(@m64_none) == 0u64
        && !|smask|::any_u64x2(@m64_none)
        && |smask|::to_bitmask_u64x2(@m64_all) == 3u64
        && |smask|::all_u64x2(@m64_all)
        && |smask|::to_bitmask_u64x2(@m64_msb) == 1u64;

    transition ok32 && ok64 {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_silent_return_under_each_selection(source);

    for selected in SELECTIONS {
        let scratch = selected_project_source(source, selected);
        let build = scratch.path().join("build.omg");
        let base = fs::read_to_string(&build).unwrap();
        for target in ["linux_x86_64", "linux_arm64", "macos_arm64"] {
            let build_source = base
                .lines()
                .filter(|line| !line.contains("Build::bind(") || line.contains(target))
                .collect::<Vec<_>>()
                .join("\n");
            fs::write(&build, build_source).unwrap();
            let (output, report) = observations::run(
                &scratch,
                &["build", "--every-validator", "--target", target],
                &["build.omg"],
            );
            assert!(
                output.status.success(),
                "{target} build ({selected:?}): {report}"
            );
        }
    }
}
#[test]
fn packed_u8x16_ext_rejects_out_of_range_imm() {
    let source = r#"
use {hardware}/simd/simd.omg as simd;
use {hardware}/simd/u8x16.omg as u8x16;

public machine main() {
    let a: |simd|::Lanes<u8, 16> = |u8x16|::splat(1u8);
    let b: |simd|::Lanes<u8, 16> = |u8x16|::splat(2u8);
    let _bad: |simd|::Lanes<u8, 16> = |u8x16|::ext::<16u64>(@a, @b);
}
"#;
    let scratch = project_source(source);
    let (output, report) = observations::run(&scratch, &["--check"], &["build.omg"]);
    assert!(
        !output.status.success(),
        "out-of-range u8x16::ext::<16> must be refused at compile time:\n{report}"
    );
}

#[test]
fn packed_ubfx_umull_umlal_uqrshrn_and_mla_coalescing_match_psi_and_native() {
    let source = r#"
use {hardware}/simd/i16x8.omg as i16x8;
use {hardware}/simd/simd.omg as simd;
use {hardware}/simd/u16x8.omg as u16x8;
use {hardware}/simd/u8x8.omg as u8x8;

machine cabac_ubfx(rng: u64) -> u64 {
    let q: u64 = (rng >> 6u64) & 3u64;
    let b: u64 = (rng >> 8u64) & 255u64;
    q + b
}

machine chroma_mla_loop(
    src: @[u8], src_stride: u64, dst: @mutable [u8], dst_stride: u64,
    rem: u64, s1: u64, d_off: u64,
    top_h: |simd|::Lanes<i16, 8>,
    w_ix: |simd|::Lanes<i16, 8>, w_fx: |simd|::Lanes<i16, 8>,
    w_iy: |simd|::Lanes<i16, 8>, w_fy: |simd|::Lanes<i16, 8>, c32: |simd|::Lanes<i16, 8>,
    lim_s: u64, lim_d: u64
)
requires src_stride <= 16384u64 && dst_stride <= 16384u64
    && src.length >= 9u64 && src.length <= 268435456u64 && lim_s == src.length - 9u64
    && dst.length >= 8u64 && dst.length <= 268435456u64 && lim_d == dst.length - 8u64
crashes? Trap
terminates by rem {
    transition rem > 0u64 && s1 <= lim_s && d_off <= lim_d {
        true -> chroma_mla_loop_advance(src, src_stride, dst, dst_stride, rem, s1, d_off, top_h, w_ix, w_fx, w_iy, w_fy, c32, lim_s, lim_d),
        false -> {}
    }

    machine chroma_mla_loop_advance(src: @[u8], src_stride: u64, dst: @mutable [u8], dst_stride: u64, rem: u64, s1: u64, d_off: u64, top_h: |simd|::Lanes<i16, 8>, w_ix: |simd|::Lanes<i16, 8>, w_fx: |simd|::Lanes<i16, 8>, w_iy: |simd|::Lanes<i16, 8>, w_fy: |simd|::Lanes<i16, 8>, c32: |simd|::Lanes<i16, 8>, lim_s: u64, lim_d: u64)
requires src_stride <= 16384u64 && dst_stride <= 16384u64
    && src.length >= 9u64 && src.length <= 268435456u64 && lim_s == src.length - 9u64
    && dst.length >= 8u64 && dst.length <= 268435456u64 && lim_d == dst.length - 8u64
crashes? Trap
terminates by rem
        requires rem > 0u64 && s1 <= lim_s && d_off <= lim_d {
            let vc: @[u8; 8] = @src[s1..(s1 + 8u64)] as @[u8; 8];
            let c: |simd|::Lanes<i16, 8> = |i16x8|::widen_u8x8(vc);
            let vd: @[u8; 8] = @src[(s1 + 1u64)..(s1 + 9u64)] as @[u8; 8];
            let d: |simd|::Lanes<i16, 8> = |i16x8|::widen_u8x8(vd);
            let pc: |simd|::Lanes<i16, 8> = |i16x8|::wrapping_mul(@c, @w_ix);
            let bot_h: |simd|::Lanes<i16, 8> = |i16x8|::mul_add(@pc, @d, @w_fx);
            let pt: |simd|::Lanes<i16, 8> = |i16x8|::wrapping_mul(@top_h, @w_iy);
            let sum: |simd|::Lanes<i16, 8> = |i16x8|::mul_add(@pt, @bot_h, @w_fy);
            let biased: |simd|::Lanes<i16, 8> = |i16x8|::wrapping_add(@sum, @c32);
            let sh: |simd|::Lanes<i16, 8> = |i16x8|::shift_right_arithmetic::<6>(@biased);
            let dv: @mutable [u8; 8] = @mutable dst[d_off..(d_off + 8u64)] as @mutable [u8; 8];
            $dv = |i16x8|::saturating_narrow_u8x8(@sh);
            chroma_mla_loop(src, src_stride, dst, dst_stride, rem - 1u64, s1 + src_stride, d_off + dst_stride,
                bot_h, w_ix, w_fx, w_iy, w_fy, c32, lim_s, lim_d)
        }
}

machine chroma_umlal_loop(
    src: @[u8], src_stride: u64, dst: @mutable [u8], dst_stride: u64,
    rem: u64, s0: u64, s1: u64, d_off: u64,
    w00: |simd|::Lanes<u8, 8>, w01: |simd|::Lanes<u8, 8>,
    w10: |simd|::Lanes<u8, 8>, w11: |simd|::Lanes<u8, 8>,
    lim_s: u64, lim_d: u64
)
requires src_stride <= 16384u64 && dst_stride <= 16384u64
    && src.length >= 9u64 && src.length <= 268435456u64 && lim_s == src.length - 9u64
    && dst.length >= 8u64 && dst.length <= 268435456u64 && lim_d == dst.length - 8u64
crashes? Trap
terminates by rem {
    transition rem > 0u64 && s0 <= lim_s && s1 <= lim_s && d_off <= lim_d {
        true -> chroma_umlal_loop_advance(src, src_stride, dst, dst_stride, rem, s0, s1, d_off, w00, w01, w10, w11, lim_s, lim_d),
        false -> {}
    }

    machine chroma_umlal_loop_advance(src: @[u8], src_stride: u64, dst: @mutable [u8], dst_stride: u64, rem: u64, s0: u64, s1: u64, d_off: u64, w00: |simd|::Lanes<u8, 8>, w01: |simd|::Lanes<u8, 8>, w10: |simd|::Lanes<u8, 8>, w11: |simd|::Lanes<u8, 8>, lim_s: u64, lim_d: u64)
requires src_stride <= 16384u64 && dst_stride <= 16384u64
    && src.length >= 9u64 && src.length <= 268435456u64 && lim_s == src.length - 9u64
    && dst.length >= 8u64 && dst.length <= 268435456u64 && lim_d == dst.length - 8u64
crashes? Trap
terminates by rem
        requires rem > 0u64 && s0 <= lim_s && s1 <= lim_s && d_off <= lim_d {
            let r00: @[u8; 8] = @src[s0..(s0 + 8u64)] as @[u8; 8];
            let r01: @[u8; 8] = @src[(s0 + 1u64)..(s0 + 9u64)] as @[u8; 8];
            let r10: @[u8; 8] = @src[s1..(s1 + 8u64)] as @[u8; 8];
            let r11: @[u8; 8] = @src[(s1 + 1u64)..(s1 + 9u64)] as @[u8; 8];
            let a0: |simd|::Lanes<u16, 8> = |u16x8|::widen_mul_u8x8(r00, @w00.values);
            let a1: |simd|::Lanes<u16, 8> = |u16x8|::widen_mul_add_u8x8(@a0, r01, @w01.values);
            let a2: |simd|::Lanes<u16, 8> = |u16x8|::widen_mul_add_u8x8(@a1, r10, @w10.values);
            let a3: |simd|::Lanes<u16, 8> = |u16x8|::widen_mul_add_u8x8(@a2, r11, @w11.values);
            let dv: @mutable [u8; 8] = @mutable dst[d_off..(d_off + 8u64)] as @mutable [u8; 8];
            $dv = |u16x8|::shift_right_round_narrow_u8x8::<6>(@a3);
            chroma_umlal_loop(src, src_stride, dst, dst_stride, rem - 1u64, s1, s1 + src_stride, d_off + dst_stride,
                w00, w01, w10, w11, lim_s, lim_d)
        }
}

public machine main() crashes? Trap {
    mutable src: [u8; 32] = [
        10u8, 20u8, 30u8, 40u8, 50u8, 60u8, 70u8, 80u8, 90u8, 100u8,
        15u8, 25u8, 35u8, 45u8, 55u8, 65u8, 75u8, 85u8, 95u8, 105u8,
        20u8, 30u8, 40u8, 50u8, 60u8, 70u8, 80u8, 90u8, 100u8, 255u8,
        250u8, 240u8
    ];
    mutable dst1: [u8; 16] = [0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8];
    mutable dst2: [u8; 16] = [0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8];

    // 1. Chroma MC: mla.8h path vs umull.8h + 3x umlal.8h + uqrshrn.8b #6 path.
    let w_ix: |simd|::Lanes<i16, 8> = |i16x8|::splat(5i16);
    let w_fx: |simd|::Lanes<i16, 8> = |i16x8|::splat(3i16);
    let w_iy: |simd|::Lanes<i16, 8> = |i16x8|::splat(6i16);
    let w_fy: |simd|::Lanes<i16, 8> = |i16x8|::splat(2i16);
    let c32: |simd|::Lanes<i16, 8> = |i16x8|::splat(32i16);
    let r0: @[u8; 8] = @src[0u64..8u64] as @[u8; 8];
    let r1: @[u8; 8] = @src[1u64..9u64] as @[u8; 8];
    let top_h: |simd|::Lanes<i16, 8> = |i16x8|::mul_add(
        @|i16x8|::wrapping_mul(@|i16x8|::widen_u8x8(r0), @w_ix),
        @|i16x8|::widen_u8x8(r1),
        @w_fx
    );
    chroma_mla_loop(@src[..], 10u64, @mutable dst1[..], 8u64, 2u64, 10u64, 0u64,
        top_h, w_ix, w_fx, w_iy, w_fy, c32, 23u64, 8u64);

    let w00: |simd|::Lanes<u8, 8> = |u8x8|::splat(30u8);
    let w01: |simd|::Lanes<u8, 8> = |u8x8|::splat(18u8);
    let w10: |simd|::Lanes<u8, 8> = |u8x8|::splat(10u8);
    let w11: |simd|::Lanes<u8, 8> = |u8x8|::splat(6u8);
    chroma_umlal_loop(@src[..], 10u64, @mutable dst2[..], 8u64, 2u64, 0u64, 10u64, 0u64,
        w00, w01, w10, w11, 23u64, 8u64);

    // 2. u8x8::from_slice / store_slice, u16x8::widen_mul_u8x8_lanes / widen_mul_add_u8x8_lanes,
    //    saturating_narrow_u8x8, and shift_right_round_narrow_u8x8 saturation/rounding edges.
    let v_lo: |simd|::Lanes<u8, 8> = |u8x8|::from_slice(@src[..], 22u64);
    let v_hi: |simd|::Lanes<u8, 8> = |u8x8|::splat(255u8);
    let v_w6: |simd|::Lanes<u8, 8> = |u8x8|::splat(6u8);
    let prod_lanes: |simd|::Lanes<u16, 8> = |u16x8|::widen_mul_u8x8_lanes(@v_lo, @v_hi);
    let acc_lanes: |simd|::Lanes<u16, 8> = |u16x8|::widen_mul_add_u8x8_lanes(@prod_lanes, @v_lo, @v_w6);
    let sat0: [u8; 8] = |u16x8|::saturating_narrow_u8x8(@prod_lanes);
    let sat8: [u8; 8] = |u16x8|::shift_right_round_narrow_u8x8::<8>(@prod_lanes);
    mutable scratch_out: [u8; 8] = [0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8];
    |u8x8|::store_slice(@mutable scratch_out[..], 0u64, @|u8x8|::load(@sat8));

    // 3. Runtime ubfx check (fed from dst2 so it is not constant-folded, with
    //    bits above bit 15 populated so `& 255u64` is not elided as redundant).
    let rng: u64 = ((dst2[2] as u64) << 16u64) | ((dst2[0] as u64) << 8u64) | ((dst2[1] as u64) << 6u64) | 19u64;
    let u: u64 = cabac_ubfx(rng);
    let expected_u: u64 = ((dst2[1] as u64) & 3u64) + (((dst2[0] as u64) | ((dst2[1] as u64) >> 2u64)) & 255u64);

    // Check lane values:
    // v_lo[0] = src[22] = 40; prod_lanes[0] = 40 * 255 = 10200; acc_lanes[0] = 10200 + 40*6 = 10440.
    // v_lo[7] = src[29] = 255; prod_lanes[7] = 65025; sat0[7] = 255; sat8[7] = min((65025 + 128) >> 8, 255) = 254.
    // prod_lanes[0] = 10200 -> sat0[0] = 255; sat8[0] = (10200 + 128) >> 8 = 40.
    let ok: bool8 =
        u == expected_u
        && prod_lanes.values[0] == 10200u16
        && acc_lanes.values[0] == 10440u16
        && prod_lanes.values[7] == 65025u16
        && sat0[0] == 255u8 && sat0[7] == 255u8
        && scratch_out[0] == 40u8 && scratch_out[7] == 254u8
        && dst1[0] == dst2[0] && dst1[1] == dst2[1] && dst1[2] == dst2[2] && dst1[3] == dst2[3]
        && dst1[4] == dst2[4] && dst1[5] == dst2[5] && dst1[6] == dst2[6] && dst1[7] == dst2[7]
        && dst1[8] == dst2[8] && dst1[9] == dst2[9] && dst1[10] == dst2[10] && dst1[11] == dst2[11]
        && dst1[12] == dst2[12] && dst1[13] == dst2[13] && dst1[14] == dst2[14] && dst1[15] == dst2[15];

    transition ok {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_silent_return_under_each_selection(source);

    let scratch = selected_project_source(
        source,
        &[
            "SelectedAcyclicCallInlining",
            "SelectedPackedVectorPromotion",
        ],
    );
    let build = scratch.path().join("build.omg");
    let base = fs::read_to_string(&build).unwrap();
    for target in ["linux_x86_64", "linux_arm64", "macos_arm64"] {
        let build_source = base
            .lines()
            .filter(|line| !line.contains("Build::bind(") || line.contains(target))
            .collect::<Vec<_>>()
            .join("\n");
        fs::write(&build, build_source).unwrap();
        let output_directory = scratch.path().join(format!("out-{target}"));
        let (output, report) = observations::run(
            &scratch,
            &[
                "build",
                "--every-validator",
                "--target",
                target,
                "--build-dir",
                output_directory.to_str().unwrap(),
            ],
            &["build.omg"],
        );
        assert!(output.status.success(), "{target} build failed: {report}");
    }

    if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
        let executable = scratch.path().join("out-macos_arm64/simd_lane_add");
        let run = std::process::Command::new(&executable).output().unwrap();
        assert_eq!(
            run.status.code(),
            Some(0),
            "macos_arm64 run failed: {run:?}"
        );
        let disassembler_output = std::process::Command::new("otool")
            .args(["-tV"])
            .arg(&executable)
            .output()
            .unwrap();
        assert!(disassembler_output.status.success());
        let text = String::from_utf8_lossy(&disassembler_output.stdout);
        let mut saw_ubfx = false;
        let mut saw_umlal_loop = false;
        let mut saw_mla_loop = false;
        for (section_index, section) in text.split("\n_omega_terminal_machine_").enumerate() {
            if section.contains("ubfx\tx") && section.contains("#6, #2") {
                saw_ubfx = true;
                assert!(
                    section.contains("#8, #8"),
                    "expected second ubfx #8, #8 in cabac_ubfx:\n{section}"
                );
                if section_index > 0 {
                    assert!(
                        !section.contains("lsr\t") && !section.contains("and\t"),
                        "expected cabac_ubfx to fold shifts+masks into ubfx:\n{section}"
                    );
                }
            }
            if section_index == 0 {
                continue;
            }
            if section.contains("umull.8h") && section.contains("umlal.8h") {
                saw_umlal_loop = true;
                let multiply_accumulate_count = section.matches("umlal.8h").count();
                assert_eq!(
                    multiply_accumulate_count, 3,
                    "expected 3 umlal.8h in chroma_umlal_loop, got {multiply_accumulate_count}:\n{section}"
                );
                assert!(
                    section.contains("uqrshrn.8b"),
                    "expected uqrshrn.8b in chroma_umlal_loop:\n{section}"
                );
                assert!(
                    !section.contains("mov.16b"),
                    "expected zero mov.16b in chroma_umlal_loop:\n{section}"
                );
                assert!(
                    !section.contains("str\td8") && !section.contains("str\tq"),
                    "expected zero vector spills in chroma_umlal_loop:\n{section}"
                );
            }
            if section.contains("sqshrun.8b") && section.contains("mla.8h") {
                saw_mla_loop = true;
                let move_count = section.matches("mov.16b").count();
                assert!(
                    move_count <= 1,
                    "expected at most 1 mov.16b (top_h=bot_h loop carry) in chroma_mla_loop, got {move_count}:\n{section}"
                );
                assert!(
                    !section.contains("str\td8") && !section.contains("str\tq"),
                    "expected zero vector spills in chroma_mla_loop:\n{section}"
                );
            }
        }
        assert!(
            saw_ubfx,
            "expected cabac_ubfx with ubfx #6, #2 in macos_arm64 disassembly:\n{text}"
        );
        assert!(
            saw_umlal_loop,
            "expected chroma_umlal_loop with umull.8h + 3x umlal.8h + uqrshrn.8b in macos_arm64 disassembly:\n{text}"
        );
        assert!(
            saw_mla_loop,
            "expected chroma_mla_loop with coalesced mla.8h in macos_arm64 disassembly:\n{text}"
        );
    } else if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        let executable = scratch.path().join("out-linux_x86_64/simd_lane_add");
        let run = std::process::Command::new(&executable).output().unwrap();
        assert_eq!(
            run.status.code(),
            Some(0),
            "linux_x86_64 run failed: {run:?}"
        );
        let text = disassemble_linux_x86_64(&executable);
        assert!(
            text.contains("pmullw") && text.contains("packuswb"),
            "expected baseline SSE2 pmullw + packuswb in linux_x86_64 disassembly:\n{text}"
        );
    }
}

#[test]
fn packed_u16x8_shift_right_round_narrow_rejects_out_of_range_count() {
    for bad_count in ["0u64", "9u64"] {
        let source = format!(
            r#"
use {{hardware}}/simd/simd.omg as simd;
use {{hardware}}/simd/u16x8.omg as u16x8;

public machine main() {{
    let a: |simd|::Lanes<u16, 8> = |u16x8|::splat(100u16);
    let _bad: [u8; 8] = |u16x8|::shift_right_round_narrow_u8x8::<{bad_count}>(@a);
}}
"#
        );
        let scratch = project_source(&source);
        let (output, report) = observations::run(&scratch, &["--check"], &["build.omg"]);
        assert!(
            !output.status.success(),
            "out-of-range u16x8::shift_right_round_narrow_u8x8::<{bad_count}> must be refused:\n{report}"
        );
    }
}

#[test]
fn packed_avx2_int256_all_ops_agree_psi_native_and_cross_targets() {
    let source = r#"
use {hardware}/simd/simd.omg as simd;
use {hardware}/simd/i16x8.omg as i16x8;
use {hardware}/simd/i16x16.omg as i16x16;
use {hardware}/simd/i32x8.omg as i32x8;
use {hardware}/simd/u8x16.omg as u8x16;
use {hardware}/simd/u8x32.omg as u8x32;

public machine main() crashes? Trap terminates? {
    let a16: |simd|::Lanes<i16, 16> = |i16x16|::load(@[
        10i16, -20i16, 30000i16, -30000i16, 100i16, -100i16, 7i16, -8i16,
        1000i16, -1000i16, 32767i16, -32768i16, 42i16, -42i16, 512i16, -512i16
    ]);
    let b16: |simd|::Lanes<i16, 16> = |i16x16|::load(@[
        5i16, 4i16, 10000i16, -10000i16, 3i16, -2i16, 1i16, 2i16,
        200i16, 300i16, 1i16, -1i16, -42i16, 42i16, 10i16, -10i16
    ]);
    let add16: |simd|::Lanes<i16, 16> = |i16x16|::wrapping_add(@a16, @b16);
    let sub16: |simd|::Lanes<i16, 16> = |i16x16|::wrapping_sub(@a16, @b16);
    let mul16: |simd|::Lanes<i16, 16> = |i16x16|::wrapping_mul(@a16, @b16);
    let sra16: |simd|::Lanes<i16, 16> = |i16x16|::shift_right_arithmetic::<2u64>(@a16);

    let q15_a: |simd|::Lanes<i16, 16> = |i16x16|::load(@[
        -32768i16, 32767i16, -32768i16, 16384i16, -16384i16, 1000i16, 1i16, -1i16,
        0i16, 12345i16, -12345i16, 32767i16, -32768i16, 20000i16, -20000i16, -32768i16
    ]);
    let q15_b: |simd|::Lanes<i16, 16> = |i16x16|::load(@[
        -32768i16, 32767i16, 32767i16, 16384i16, 16384i16, 16384i16, 16384i16, 16384i16,
        32767i16, 16384i16, 16384i16, -32768i16, 0i16, 16384i16, 16384i16, -32768i16
    ]);
    let q15: |simd|::Lanes<i16, 16> = |i16x16|::mul_high_round_scale(@q15_a, @q15_b);

    let m_a: |simd|::Lanes<i16, 16> = |i16x16|::load(@[
        2i16, 3i16, -4i16, 5i16, 100i16, -200i16, 300i16, 400i16,
        -10i16, -20i16, 1000i16, 2000i16, -32768i16, 0i16, 1i16, -1i16
    ]);
    let m_b: |simd|::Lanes<i16, 16> = |i16x16|::load(@[
        10i16, 20i16, 3i16, 4i16, 5i16, 6i16, -1i16, 2i16,
        7i16, -8i16, 2i16, -1i16, -1i16, 5i16, 100i16, 50i16
    ]);
    let madd: |simd|::Lanes<i32, 8> = |i16x16|::mul_add_words_to_i32x8(@m_a, @m_b);

    let a32: |simd|::Lanes<i32, 8> = |i32x8|::load(@[
        100i32, -200i32, 50000i32, -50000i32, 1000i32, -1000i32, 32767i32, -32768i32
    ]);
    let b32: |simd|::Lanes<i32, 8> = |i32x8|::load(@[
        25i32, 50i32, -10000i32, 10000i32, 3i32, -4i32, 2i32, -2i32
    ]);
    let add32: |simd|::Lanes<i32, 8> = |i32x8|::wrapping_add(@a32, @b32);
    let sub32: |simd|::Lanes<i32, 8> = |i32x8|::wrapping_sub(@a32, @b32);
    let mul32: |simd|::Lanes<i32, 8> = |i32x8|::wrapping_mul(@a32, @b32);
    let sra32: |simd|::Lanes<i32, 8> = |i32x8|::shift_right_arithmetic::<3u64>(@a32);

    // Pack two i32x8 vectors into linear [a32[0..8], b32[0..8]] with signed saturation.
    let packed16: |simd|::Lanes<i16, 16> = |i32x8|::pack_pair_i16x16_saturating(@a32, @b32);

    // Narrow two i16x16 vectors into linear [p_lo[0..16], p_hi[0..16]] with unsigned saturation.
    let p_lo: |simd|::Lanes<i16, 16> = |i16x16|::load(@[
        -5i16, 0i16, 1i16, 255i16, 256i16, 1000i16, -1000i16, 128i16,
        10i16, 20i16, 30i16, 40i16, 50i16, 60i16, 70i16, 80i16
    ]);
    let p_hi: |simd|::Lanes<i16, 16> = |i16x16|::load(@[
        90i16, 100i16, 110i16, 120i16, 130i16, 140i16, 150i16, 160i16,
        -1i16, 300i16, 200i16, 210i16, 220i16, 230i16, 240i16, 250i16
    ]);
    let narrowed8: |simd|::Lanes<u8, 32> = |i16x16|::narrow_pair_u8x32_saturating(@p_lo, @p_hi);

    // Widen u8x16 -> i16x16 (zero-extend) and i16x8 -> i32x8 (sign-extend).
    let src_u8: |simd|::Lanes<u8, 16> = |u8x16|::load(@[
        0u8, 1u8, 127u8, 128u8, 200u8, 255u8, 10u8, 20u8,
        30u8, 40u8, 50u8, 60u8, 70u8, 80u8, 90u8, 250u8
    ]);
    let wide16: |simd|::Lanes<i16, 16> = |i16x16|::widen_u8x16(@src_u8);

    let src_i16: |simd|::Lanes<i16, 8> = |i16x8|::load(@[
        0i16, 1i16, -1i16, 32767i16, -32768i16, -1234i16, 5678i16, -42i16
    ]);
    let wide32: |simd|::Lanes<i32, 8> = |i32x8|::widen_i16x8(@src_i16);

    // u8x32 256-bit arithmetic, bitwise, min/max, and byte equality mask.
    let ua: |simd|::Lanes<u8, 32> = |u8x32|::load(@[
        10u8, 250u8, 5u8, 0xAAu8, 0x0Fu8, 40u8, 200u8, 77u8,
        1u8, 2u8, 3u8, 4u8, 5u8, 6u8, 7u8, 8u8,
        255u8, 128u8, 64u8, 32u8, 16u8, 8u8, 4u8, 2u8,
        0x55u8, 0xF0u8, 99u8, 100u8, 101u8, 102u8, 103u8, 104u8
    ]);
    let ub: |simd|::Lanes<u8, 32> = |u8x32|::load(@[
        20u8, 10u8, 10u8, 0x55u8, 0xF0u8, 200u8, 40u8, 77u8,
        1u8, 2u8, 3u8, 4u8, 5u8, 6u8, 7u8, 9u8,
        1u8, 128u8, 65u8, 32u8, 15u8, 8u8, 5u8, 2u8,
        0xAAu8, 0x0Fu8, 99u8, 101u8, 100u8, 102u8, 104u8, 104u8
    ]);
    let uadd: |simd|::Lanes<u8, 32> = |u8x32|::wrapping_add(@ua, @ub);
    let usub: |simd|::Lanes<u8, 32> = |u8x32|::wrapping_sub(@ua, @ub);
    let uxor: |simd|::Lanes<u8, 32> = |u8x32|::bit_xor(@ua, @ub);
    let uand: |simd|::Lanes<u8, 32> = |u8x32|::bit_and(@ua, @ub);
    let uor: |simd|::Lanes<u8, 32> = |u8x32|::bit_or(@ua, @ub);
    let umin: |simd|::Lanes<u8, 32> = |u8x32|::min(@ua, @ub);
    let umax: |simd|::Lanes<u8, 32> = |u8x32|::max(@ua, @ub);
    let ueq: |simd|::Lanes<u8, 32> = |u8x32|::equal_mask(@ua, @ub);

    // Per-128-bit-lane i16x16 unpacks and in-lane saturating packs.
    let ulo: |simd|::Lanes<i16, 16> = |i16x16|::unpack_low_words_in_lanes(@a16, @b16);
    let uhi: |simd|::Lanes<i16, 16> = |i16x16|::unpack_high_words_in_lanes(@a16, @b16);
    let udlo: |simd|::Lanes<i16, 16> = |i16x16|::unpack_low_dwords_in_lanes(@a16, @b16);
    let udhi: |simd|::Lanes<i16, 16> = |i16x16|::unpack_high_dwords_in_lanes(@a16, @b16);
    let udlo32: |simd|::Lanes<i32, 8> = |i32x8|::unpack_low_dwords_in_lanes(@a32, @b32);
    let udhi32: |simd|::Lanes<i32, 8> = |i32x8|::unpack_high_dwords_in_lanes(@a32, @b32);
    let uqlo: |simd|::Lanes<i16, 16> = |i16x16|::unpack_low_qwords_in_lanes(@a16, @b16);
    let uqhi: |simd|::Lanes<i16, 16> = |i16x16|::unpack_high_qwords_in_lanes(@a16, @b16);
    let pin: |simd|::Lanes<i16, 16> = |i32x8|::pack_pair_in_lanes_i16x16_saturating(@a32, @b32);
    let nin: |simd|::Lanes<u8, 32> = |i16x16|::narrow_pair_in_lanes_u8x32_saturating(@p_lo, @p_hi);

    // Shuffle-free lane assembly: duplicated row broadcasts, two-row joins,
    // in-lane zero-extending widens, and per-lane halves.
    let row_lo: [i16; 4] = [1i16, -2i16, 3i16, -4i16];
    let row_hi: [i16; 4] = [5i16, -6i16, 7i16, -32768i16];
    let bpair: |simd|::Lanes<i16, 16> = |i16x16|::broadcast_pair(@row_lo, @row_hi);
    let half_lo: [u8; 16] = [0u8, 1u8, 2u8, 3u8, 4u8, 5u8, 6u8, 7u8, 8u8, 9u8, 10u8, 11u8, 12u8, 13u8, 14u8, 15u8];
    let half_hi: [u8; 16] = [200u8, 201u8, 202u8, 203u8, 204u8, 205u8, 206u8, 207u8, 208u8, 209u8, 210u8, 211u8, 212u8, 213u8, 214u8, 255u8];
    let joined: |simd|::Lanes<u8, 32> = |u8x32|::concat_pair(@half_lo, @half_hi);
    let wlo: |simd|::Lanes<i16, 16> = |u8x32|::widen_low_in_lanes(@joined);
    let whi: |simd|::Lanes<i16, 16> = |u8x32|::widen_high_in_lanes(@joined);
    let lane_lo: |simd|::Lanes<u8, 16> = |u8x32|::low_lane(@joined);
    let lane_hi: |simd|::Lanes<u8, 16> = |u8x32|::high_lane(@joined);
    let u8_lo: |simd|::Lanes<u8, 16> = |u8x32|::low(@joined);
    let u8_hi: |simd|::Lanes<u8, 16> = |u8x32|::high(@joined);
    let i16_lo: |simd|::Lanes<i16, 8> = |i16x16|::low(@bpair);
    let i16_hi: |simd|::Lanes<i16, 8> = |i16x16|::high(@bpair);
    let i32_lo: |simd|::Lanes<i32, 4> = |i32x8|::low(@add32);
    let i32_hi: |simd|::Lanes<i32, 4> = |i32x8|::high(@add32);
    let bytes8: [u8; 8] = [0u8, 1u8, 127u8, 128u8, 200u8, 255u8, 42u8, 13u8];
    let wide32_u8: |simd|::Lanes<i32, 8> = |i32x8|::widen_u8x8(@bytes8);
    let ublo: |simd|::Lanes<u8, 32> = |u8x32|::unpack_low_bytes_in_lanes(@ua, @ub);
    let ubhi: |simd|::Lanes<u8, 32> = |u8x32|::unpack_high_bytes_in_lanes(@ua, @ub);
    let uwlo: |simd|::Lanes<u8, 32> = |u8x32|::unpack_low_words_in_lanes(@ua, @ub);
    let uwhi: |simd|::Lanes<u8, 32> = |u8x32|::unpack_high_words_in_lanes(@ua, @ub);

    let ok_16: bool8 =
        add16.values[0] == 15i16 && add16.values[2] == -25536i16
        && add16.values[10] == -32768i16 && add16.values[15] == -522i16
        && sub16.values[0] == 5i16 && sub16.values[1] == -24i16
        && sub16.values[11] == -32767i16 && sub16.values[14] == 502i16
        && mul16.values[0] == 50i16 && mul16.values[1] == -80i16
        && mul16.values[2] == -23808i16 && mul16.values[11] == -32768i16
        && mul16.values[15] == 5120i16
        && q15.values[0] == 32767i16 && q15.values[1] == 32766i16
        && q15.values[2] == -32767i16 && q15.values[3] == 8192i16
        && q15.values[4] == -8192i16 && q15.values[5] == 500i16
        && q15.values[6] == 1i16 && q15.values[7] == 0i16
        && q15.values[11] == -32767i16 && q15.values[15] == 32767i16
        && sra16.values[0] == 2i16 && sra16.values[1] == -5i16
        && sra16.values[11] == -8192i16 && sra16.values[15] == -128i16;

    let ok_madd: bool8 =
        madd.values[0] == 80i32 && madd.values[1] == 8i32
        && madd.values[2] == -700i32 && madd.values[3] == 500i32
        && madd.values[4] == 90i32 && madd.values[5] == 0i32
        && madd.values[6] == 32768i32 && madd.values[7] == 50i32;

    let ok_32: bool8 =
        add32.values[0] == 125i32 && add32.values[1] == -150i32
        && add32.values[4] == 1003i32 && add32.values[7] == -32770i32
        && sub32.values[0] == 75i32 && sub32.values[2] == 60000i32
        && mul32.values[0] == 2500i32 && mul32.values[4] == 3000i32
        && mul32.values[5] == 4000i32 && mul32.values[7] == 65536i32
        && sra32.values[0] == 12i32 && sra32.values[1] == -25i32
        && sra32.values[7] == -4096i32;

    // Verify linear lane order across both 128-bit halves of pack & narrow!
    let ok_pack: bool8 =
        packed16.values[0] == 100i16 && packed16.values[1] == -200i16
        && packed16.values[2] == 32767i16 && packed16.values[3] == -32768i16
        && packed16.values[4] == 1000i16 && packed16.values[5] == -1000i16
        && packed16.values[6] == 32767i16 && packed16.values[7] == -32768i16
        && packed16.values[8] == 25i16 && packed16.values[9] == 50i16
        && packed16.values[10] == -10000i16 && packed16.values[11] == 10000i16
        && packed16.values[12] == 3i16 && packed16.values[13] == -4i16
        && packed16.values[14] == 2i16 && packed16.values[15] == -2i16;

    let ok_narrow: bool8 =
        narrowed8.values[0] == 0u8 && narrowed8.values[3] == 255u8
        && narrowed8.values[4] == 255u8 && narrowed8.values[6] == 0u8
        && narrowed8.values[8] == 10u8 && narrowed8.values[15] == 80u8
        && narrowed8.values[16] == 90u8 && narrowed8.values[23] == 160u8
        && narrowed8.values[24] == 0u8 && narrowed8.values[25] == 255u8
        && narrowed8.values[31] == 250u8;

    let ok_widen: bool8 =
        wide16.values[0] == 0i16 && wide16.values[3] == 128i16
        && wide16.values[5] == 255i16 && wide16.values[8] == 30i16
        && wide16.values[15] == 250i16
        && wide32.values[0] == 0i32 && wide32.values[2] == -1i32
        && wide32.values[3] == 32767i32 && wide32.values[4] == -32768i32
        && wide32.values[5] == -1234i32 && wide32.values[7] == -42i32;

    let ok_u8x32: bool8 =
        uadd.values[0] == 30u8 && uadd.values[1] == 4u8 && uadd.values[16] == 0u8
        && usub.values[2] == 251u8 && usub.values[17] == 0u8
        && uxor.values[3] == 0xFFu8 && uxor.values[24] == 0xFFu8
        && uand.values[3] == 0u8 && uand.values[4] == 0u8 && uand.values[7] == 77u8
        && uor.values[4] == 0xFFu8 && uor.values[25] == 0xFFu8
        && umin.values[5] == 40u8 && umin.values[6] == 40u8 && umin.values[16] == 1u8
        && umax.values[5] == 200u8 && umax.values[6] == 200u8 && umax.values[16] == 255u8
        && ueq.values[7] == 0xFFu8 && ueq.values[15] == 0u8
        && ueq.values[17] == 0xFFu8 && ueq.values[31] == 0xFFu8;

    let ok_in_lanes: bool8 =
        ulo.values[0] == 10i16 && ulo.values[1] == 5i16
        && ulo.values[6] == -30000i16 && ulo.values[7] == -10000i16
        && ulo.values[8] == 1000i16 && ulo.values[9] == 200i16
        && ulo.values[14] == -32768i16 && ulo.values[15] == -1i16
        && uhi.values[0] == 100i16 && uhi.values[1] == 3i16
        && uhi.values[6] == -8i16 && uhi.values[7] == 2i16
        && uhi.values[8] == 42i16 && uhi.values[9] == -42i16
        && uhi.values[14] == -512i16 && uhi.values[15] == -10i16
        && pin.values[0] == 100i16 && pin.values[3] == -32768i16
        && pin.values[4] == 25i16 && pin.values[7] == 10000i16
        && pin.values[8] == 1000i16 && pin.values[11] == -32768i16
        && pin.values[12] == 3i16 && pin.values[15] == -2i16
        && udlo.values[0] == a16.values[0] && udlo.values[2] == b16.values[0]
        && udlo.values[4] == a16.values[2] && udlo.values[6] == b16.values[2]
        && udlo.values[8] == a16.values[8] && udlo.values[10] == b16.values[8]
        && udlo.values[14] == b16.values[10]
        && udhi.values[0] == a16.values[4] && udhi.values[2] == b16.values[4]
        && udhi.values[4] == a16.values[6] && udhi.values[6] == b16.values[6]
        && udhi.values[8] == a16.values[12] && udhi.values[10] == b16.values[12]
        && udhi.values[15] == b16.values[15]
        && uqlo.values[0] == a16.values[0] && uqlo.values[3] == a16.values[3]
        && uqlo.values[4] == b16.values[0] && uqlo.values[7] == b16.values[3]
        && uqlo.values[8] == a16.values[8] && uqlo.values[12] == b16.values[8]
        && uqlo.values[15] == b16.values[11]
        && uqhi.values[0] == a16.values[4] && uqhi.values[3] == a16.values[7]
        && uqhi.values[4] == b16.values[4] && uqhi.values[7] == b16.values[7]
        && uqhi.values[8] == a16.values[12] && uqhi.values[12] == b16.values[12]
        && uqhi.values[15] == b16.values[15]
        && nin.values[0] == 0u8 && nin.values[3] == 255u8
        && nin.values[8] == 90u8 && nin.values[15] == 160u8
        && nin.values[16] == 10u8 && nin.values[23] == 80u8
        && nin.values[24] == 0u8 && nin.values[25] == 255u8
        && nin.values[31] == 250u8
        && bpair.values[0] == 1i16 && bpair.values[3] == -4i16
        && bpair.values[4] == 1i16 && bpair.values[7] == -4i16
        && bpair.values[8] == 5i16 && bpair.values[11] == -32768i16
        && bpair.values[12] == 5i16 && bpair.values[15] == -32768i16
        && joined.values[0] == 0u8 && joined.values[15] == 15u8
        && joined.values[16] == 200u8 && joined.values[31] == 255u8
        && wlo.values[0] == 0i16 && wlo.values[7] == 7i16
        && wlo.values[8] == 200i16 && wlo.values[15] == 207i16
        && whi.values[0] == 8i16 && whi.values[7] == 15i16
        && whi.values[8] == 208i16 && whi.values[15] == 255i16
        && lane_lo.values[0] == 0u8 && lane_lo.values[15] == 15u8
        && lane_hi.values[0] == 200u8 && lane_hi.values[15] == 255u8
        && u8_lo.values[0] == 0u8 && u8_lo.values[15] == 15u8
        && u8_hi.values[0] == 200u8 && u8_hi.values[15] == 255u8
        && i16_lo.values[0] == 1i16 && i16_lo.values[3] == -4i16
        && i16_lo.values[7] == -4i16
        && i16_hi.values[0] == 5i16 && i16_hi.values[3] == -32768i16
        && i16_hi.values[7] == -32768i16
        && i32_lo.values[0] == 125i32 && i32_lo.values[1] == -150i32
        && i32_hi.values[0] == 1003i32 && i32_hi.values[3] == -32770i32
        && udlo32.values[0] == 100i32 && udlo32.values[1] == 25i32
        && udlo32.values[2] == -200i32 && udlo32.values[3] == 50i32
        && udlo32.values[4] == 1000i32 && udlo32.values[5] == 3i32
        && udlo32.values[6] == -1000i32 && udlo32.values[7] == -4i32
        && udhi32.values[0] == 50000i32 && udhi32.values[1] == -10000i32
        && udhi32.values[2] == -50000i32 && udhi32.values[3] == 10000i32
        && udhi32.values[4] == 32767i32 && udhi32.values[5] == 2i32
        && udhi32.values[6] == -32768i32 && udhi32.values[7] == -2i32
        && wide32_u8.values[0] == 0i32 && wide32_u8.values[1] == 1i32
        && wide32_u8.values[2] == 127i32 && wide32_u8.values[3] == 128i32
        && wide32_u8.values[4] == 200i32 && wide32_u8.values[5] == 255i32
        && wide32_u8.values[6] == 42i32 && wide32_u8.values[7] == 13i32
        && ublo.values[0] == ua.values[0] && ublo.values[1] == ub.values[0]
        && ublo.values[14] == ua.values[7] && ublo.values[15] == ub.values[7]
        && ublo.values[16] == ua.values[16] && ublo.values[17] == ub.values[16]
        && ublo.values[30] == ua.values[23] && ublo.values[31] == ub.values[23]
        && ubhi.values[0] == ua.values[8] && ubhi.values[1] == ub.values[8]
        && ubhi.values[14] == ua.values[15] && ubhi.values[15] == ub.values[15]
        && ubhi.values[16] == ua.values[24] && ubhi.values[17] == ub.values[24]
        && ubhi.values[30] == ua.values[31] && ubhi.values[31] == ub.values[31]
        && uwlo.values[0] == ua.values[0] && uwlo.values[1] == ua.values[1]
        && uwlo.values[2] == ub.values[0] && uwlo.values[3] == ub.values[1]
        && uwlo.values[12] == ua.values[6] && uwlo.values[13] == ua.values[7]
        && uwlo.values[14] == ub.values[6] && uwlo.values[15] == ub.values[7]
        && uwlo.values[16] == ua.values[16] && uwlo.values[17] == ua.values[17]
        && uwlo.values[18] == ub.values[16] && uwlo.values[19] == ub.values[17]
        && uwlo.values[28] == ua.values[22] && uwlo.values[29] == ua.values[23]
        && uwlo.values[30] == ub.values[22] && uwlo.values[31] == ub.values[23]
        && uwhi.values[0] == ua.values[8] && uwhi.values[1] == ua.values[9]
        && uwhi.values[2] == ub.values[8] && uwhi.values[3] == ub.values[9]
        && uwhi.values[12] == ua.values[14] && uwhi.values[13] == ua.values[15]
        && uwhi.values[14] == ub.values[14] && uwhi.values[15] == ub.values[15]
        && uwhi.values[16] == ua.values[24] && uwhi.values[17] == ua.values[25]
        && uwhi.values[18] == ub.values[24] && uwhi.values[19] == ub.values[25]
        && uwhi.values[28] == ua.values[30] && uwhi.values[29] == ua.values[31]
        && uwhi.values[30] == ub.values[30] && uwhi.values[31] == ub.values[31];

    transition ok_16 && ok_madd && ok_32 && ok_pack && ok_narrow && ok_widen && ok_u8x32 && ok_in_lanes {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_silent_return_under_each_selection(source);

    for selected in SELECTIONS {
        let scratch = selected_project_source(source, selected);
        let build = scratch.path().join("build.omg");
        let base = fs::read_to_string(&build).unwrap();
        for target in ["linux_x86_64", "linux_arm64", "macos_arm64"] {
            let build_source = base
                .lines()
                .filter(|line| !line.contains("Build::bind(") || line.contains(target))
                .collect::<Vec<_>>()
                .join("\n");
            fs::write(&build, build_source).unwrap();
            let (output, report) = observations::run(
                &scratch,
                &["build", "--every-validator", "--target", target],
                &["build.omg"],
            );
            assert!(
                output.status.success(),
                "{target} build ({selected:?}): {report}"
            );
        }
    }
}

#[test]
fn packed_avx2_int256_rejects_out_of_range_shift() {
    let source = r#"
use {hardware}/simd/simd.omg as simd;
use {hardware}/simd/i16x16.omg as i16x16;

public machine main() {
    let a: |simd|::Lanes<i16, 16> = |i16x16|::splat(1i16);
    let _bad: |simd|::Lanes<i16, 16> = |i16x16|::shift_right_arithmetic::<16u64>(@a);
}
"#;
    let scratch = project_source(source);
    let (output, report) = observations::run(&scratch, &["--check"], &["build.omg"]);
    assert!(
        !output.status.success(),
        "out-of-range i16x16::shift_right_arithmetic::<16> must be refused at compile time:\n{report}"
    );
}

#[test]
fn packed_udot_sdot_and_aarch64_ldpq_stpq_zero_bytes_match_psi_and_native() {
    let source = r#"
use {hardware}/simd/i32x4.omg as i32x4;
use {hardware}/simd/i8x16.omg as i8x16;
use {hardware}/simd/simd.omg as simd;
use {hardware}/simd/u32x4.omg as u32x4;
use {hardware}/simd/u8x16.omg as u8x16;

machine udot_acc_loop(
    a: @[u8], b: @[u8], off: u64, rem: u64, acc: |simd|::Lanes<u32, 4>, lim: u64
) -> |simd|::Lanes<u32, 4>
requires a.length >= 32u64 && a.length == b.length && lim == a.length - 32u64
terminates by rem {
    transition rem > 0u64 && off <= lim {
        true -> udot_acc_loop_advance(a, b, off, rem, acc, lim),
        false -> acc
    }

    machine udot_acc_loop_advance(a: @[u8], b: @[u8], off: u64, rem: u64, acc: |simd|::Lanes<u32, 4>, lim: u64) -> |simd|::Lanes<u32, 4>
requires a.length >= 32u64 && a.length == b.length && lim == a.length - 32u64
terminates by rem
        requires rem > 0u64 && off <= lim {
            let a0: @[u8; 16] = @a[off..(off + 16u64)] as @[u8; 16];
            let a1: @[u8; 16] = @a[(off + 16u64)..(off + 32u64)] as @[u8; 16];
            let b0: @[u8; 16] = @b[off..(off + 16u64)] as @[u8; 16];
            let b1: @[u8; 16] = @b[(off + 16u64)..(off + 32u64)] as @[u8; 16];
            let acc1: |simd|::Lanes<u32, 4> = |u32x4|::dot_add_u8x16(@acc, a0, b0);
            let acc2: |simd|::Lanes<u32, 4> = |u32x4|::dot_add_u8x16(@acc1, a1, b1);
            udot_acc_loop(a, b, off + 32u64, rem - 1u64, acc2, lim)
        }
}

machine sdot_acc_loop(
    a: @[[i8; 16]], b: @[[i8; 16]], idx: u64, rem: u64, acc: |simd|::Lanes<i32, 4>, lim: u64
) -> |simd|::Lanes<i32, 4>
requires a.length >= 2u64 && a.length == b.length && lim == a.length - 2u64
terminates by rem {
    transition rem > 0u64 && idx <= lim {
        true -> sdot_acc_loop_advance(a, b, idx, rem, acc, lim),
        false -> acc
    }

    machine sdot_acc_loop_advance(a: @[[i8; 16]], b: @[[i8; 16]], idx: u64, rem: u64, acc: |simd|::Lanes<i32, 4>, lim: u64) -> |simd|::Lanes<i32, 4>
requires a.length >= 2u64 && a.length == b.length && lim == a.length - 2u64
terminates by rem
        requires rem > 0u64 && idx <= lim {
            let acc1: |simd|::Lanes<i32, 4> = |i32x4|::dot_add_i8x16(@acc, @a[idx], @b[idx]);
            let acc2: |simd|::Lanes<i32, 4> = |i32x4|::dot_add_i8x16(@acc1, @a[idx + 1u64], @b[idx + 1u64]);
            sdot_acc_loop(a, b, idx + 2u64, rem - 1u64, acc2, lim)
        }
}

machine copy_add_32b(
    a: @[u8], b: @[u8], dst: @mutable [u8], off: u64, rem: u64, lim: u64
)
requires a.length >= 32u64 && a.length == b.length && a.length == dst.length && lim == a.length - 32u64
terminates by rem {
    transition rem > 0u64 && off <= lim {
        true -> copy_add_32b_advance(a, b, dst, off, rem, lim),
        false -> {}
    }

    machine copy_add_32b_advance(a: @[u8], b: @[u8], dst: @mutable [u8], off: u64, rem: u64, lim: u64)
requires a.length >= 32u64 && a.length == b.length && a.length == dst.length && lim == a.length - 32u64
terminates by rem
        requires rem > 0u64 && off <= lim {
            let ra0: @[u8; 16] = @a[off..(off + 16u64)] as @[u8; 16];
            let ra1: @[u8; 16] = @a[(off + 16u64)..(off + 32u64)] as @[u8; 16];
            let rb0: @[u8; 16] = @b[off..(off + 16u64)] as @[u8; 16];
            let rb1: @[u8; 16] = @b[(off + 16u64)..(off + 32u64)] as @[u8; 16];
            let a0: |simd|::Lanes<u8, 16> = |u8x16|::load(ra0);
            let a1: |simd|::Lanes<u8, 16> = |u8x16|::load(ra1);
            let b0: |simd|::Lanes<u8, 16> = |u8x16|::load(rb0);
            let b1: |simd|::Lanes<u8, 16> = |u8x16|::load(rb1);
            let s0: |simd|::Lanes<u8, 16> = |u8x16|::wrapping_add(@a0, @b0);
            let s1: |simd|::Lanes<u8, 16> = |u8x16|::wrapping_add(@a1, @b1);
            let d0: @mutable [u8; 16] = @mutable dst[off..(off + 16u64)] as @mutable [u8; 16];
            $d0 = s0.values;
            let d1: @mutable [u8; 16] = @mutable dst[(off + 16u64)..(off + 32u64)] as @mutable [u8; 16];
            $d1 = s1.values;
            copy_add_32b(a, b, dst, off + 32u64, rem - 1u64, lim)
        }
}

machine or_bytes(buf: @[u8], idx: u64, acc: u64) -> u64
requires idx <= buf.length
terminates by buf.length - idx {
    transition idx < buf.length {
        true -> or_bytes(buf, idx + 1u64, acc | (buf[idx] as u64)),
        false -> acc
    }
}

machine check_bulk_zero() -> bool8 {
    mutable small64: [u8; 64];
    mutable big1083: [u8; 1083];
    let z0: bool8 = or_bytes(@small64[..], 0u64, 0u64) == 0u64 && or_bytes(@big1083[..], 0u64, 0u64) == 0u64;
    small64[0] = 3u8;
    small64[63] = 5u8;
    big1083[0] = 7u8;
    big1083[1082] = 11u8;
    z0 && small64[0] == 3u8 && small64[63] == 5u8 && big1083[0] == 7u8 && big1083[1082] == 11u8
}

public machine main() crashes? Trap {
    let ua: [u8; 64] = [
        1u8, 2u8, 3u8, 4u8, 5u8, 6u8, 7u8, 8u8, 9u8, 10u8, 11u8, 12u8, 13u8, 14u8, 15u8, 16u8,
        255u8, 255u8, 255u8, 255u8, 10u8, 20u8, 30u8, 40u8, 100u8, 101u8, 102u8, 103u8, 0u8, 1u8, 2u8, 3u8,
        2u8, 3u8, 4u8, 5u8, 6u8, 7u8, 8u8, 9u8, 10u8, 11u8, 12u8, 13u8, 14u8, 15u8, 16u8, 17u8,
        50u8, 60u8, 70u8, 80u8, 1u8, 0u8, 255u8, 128u8, 12u8, 13u8, 14u8, 15u8, 9u8, 8u8, 7u8, 6u8
    ];
    let ub: [u8; 64] = [
        4u8, 3u8, 2u8, 1u8, 8u8, 7u8, 6u8, 5u8, 12u8, 11u8, 10u8, 9u8, 16u8, 15u8, 14u8, 13u8,
        255u8, 255u8, 255u8, 255u8, 4u8, 3u8, 2u8, 1u8, 1u8, 2u8, 3u8, 4u8, 200u8, 201u8, 202u8, 203u8,
        1u8, 1u8, 1u8, 1u8, 2u8, 2u8, 2u8, 2u8, 3u8, 3u8, 3u8, 3u8, 4u8, 4u8, 4u8, 4u8,
        2u8, 3u8, 4u8, 5u8, 10u8, 20u8, 2u8, 3u8, 5u8, 4u8, 3u8, 2u8, 6u8, 7u8, 8u8, 9u8
    ];
    let u_init: |simd|::Lanes<u32, 4> = |u32x4|::load(@[4294967040u32, 100u32, 200u32, 300u32]);
    let u_res: |simd|::Lanes<u32, 4> = udot_acc_loop(@ua[..], @ub[..], 0u64, 2u64, u_init, 32u64);

    // Expected udot lanes:
    // lane 0: 0xffff_ff00 + (4+6+6+4=20) + (255*255*4=260100) + (2+3+4+5=14) + (100+180+280+400=960)
    //       = 0xffff_ff00 + 261094 = 260838 (wraps mod 2^32)
    // lane 1: 100 + (40+42+42+40=164) + (40+60+60+40=200) + (12+14+16+18=60) + (10+0+510+384=904) = 1428
    // lane 2: 200 + (108+110+110+108=436) + (100+202+306+412=1020) + (30+33+36+39=138) + (60+52+42+30=184) = 1978
    // lane 3: 300 + (208+210+210+208=836) + (0+201+404+609=1214) + (56+60+64+68=248) + (54+56+56+54=220) = 2818
    let u_lanes_a: |simd|::Lanes<u8, 16> = |u8x16|::splat(255u8);
    let u_lanes_b: |simd|::Lanes<u8, 16> = |u8x16|::splat(255u8);
    let u_lanes_acc: |simd|::Lanes<u32, 4> = |u32x4|::splat(10u32);
    let u_lanes_out: |simd|::Lanes<u32, 4> = |u32x4|::dot_add_u8x16_lanes(@u_lanes_acc, @u_lanes_a, @u_lanes_b);

    let sa: [[i8; 16]; 4] = [
        [-128i8, -128i8, -128i8, -128i8, -128i8, 127i8, -1i8, 1i8, 10i8, -20i8, 30i8, -40i8, 127i8, 127i8, 127i8, 127i8],
        [1i8, -2i8, 3i8, -4i8, 5i8, -6i8, 7i8, -8i8, -128i8, -128i8, 127i8, 127i8, -1i8, -1i8, -1i8, -1i8],
        [10i8, 20i8, 30i8, 40i8, -10i8, -20i8, -30i8, -40i8, 0i8, 1i8, -1i8, 2i8, -128i8, 0i8, 127i8, 1i8],
        [2i8, -3i8, 4i8, -5i8, 6i8, -7i8, 8i8, -9i8, 10i8, 11i8, 12i8, 13i8, -10i8, 10i8, -10i8, 10i8]
    ];
    let sb: [[i8; 16]; 4] = [
        [-128i8, -128i8, -128i8, -128i8, 127i8, -128i8, 127i8, -128i8, -1i8, 2i8, -3i8, 4i8, 127i8, 127i8, 127i8, 127i8],
        [-4i8, 3i8, -2i8, 1i8, -8i8, 7i8, -6i8, 5i8, 127i8, -128i8, -128i8, 127i8, 1i8, 2i8, 3i8, 4i8],
        [1i8, 1i8, 1i8, 1i8, 2i8, 2i8, 2i8, 2i8, 5i8, 6i8, 7i8, 8i8, -1i8, 99i8, 1i8, -1i8],
        [-5i8, 4i8, -3i8, 2i8, -9i8, 8i8, -7i8, 6i8, 1i8, -1i8, 1i8, -1i8, 3i8, 3i8, -3i8, -3i8]
    ];
    let s_init: |simd|::Lanes<i32, 4> = |i32x4|::load(@[2147483640i32, 0i32, 500i32, -500i32]);
    let s_res: |simd|::Lanes<i32, 4> = sdot_acc_loop(@sa[..], @sb[..], 0u64, 2u64, s_init, 2u64);

    // Expected sdot lanes:
    // lane 0: 2147483640 + 65536 + (-4-6-6-4=-20) + (10+20+30+40=100) + (-10-12-12-10=-44)
    //       = 2147483640 + 65572 -> wraps mod 2^32 to -2147418084i32
    // lane 1: 0 + (-16256-16256-127-128=-32767) + (-40-42-42-40=-164) + (-20-40-60-80=-200) + (-54-56-56-54=-220) = -33351
    // lane 2: 500 + (-10-40-90-160=-300) + (-16256+16384-16256+16129=1) + (0+6-7+16=15) + (10-11+12-13=-2) = 214
    // lane 3: -500 + (16129*4=64516) + (-1-2-3-4=-10) + (128+0+127-1=254) + (-30+30+30-30=0) = 64260
    let s_lanes_a: |simd|::Lanes<i8, 16> = |i8x16|::splat(-128i8);
    let s_lanes_b: |simd|::Lanes<i8, 16> = |i8x16|::splat(-128i8);
    let s_lanes_acc: |simd|::Lanes<i32, 4> = |i32x4|::splat(-100i32);
    let s_lanes_out: |simd|::Lanes<i32, 4> = |i32x4|::dot_add_i8x16_lanes(@s_lanes_acc, @s_lanes_a, @s_lanes_b);

    mutable copy_dst: [u8; 64];
    copy_add_32b(@ua[..], @ub[..], @mutable copy_dst[..], 0u64, 2u64, 32u64);

    let ok: bool8 =
        u_res.values[0] == 260838u32
        && u_res.values[1] == 1428u32
        && u_res.values[2] == 1978u32
        && u_res.values[3] == 2818u32
        && u_lanes_out.values[0] == 260110u32
        && u_lanes_out.values[3] == 260110u32
        && s_res.values[0] == -2147418084i32
        && s_res.values[1] == -33351i32
        && s_res.values[2] == 214i32
        && s_res.values[3] == 64260i32
        && s_lanes_out.values[0] == 65436i32
        && s_lanes_out.values[3] == 65436i32
        && copy_dst[0] == 5u8
        && copy_dst[16] == 254u8
        && copy_dst[31] == 206u8
        && copy_dst[63] == 15u8
        && check_bulk_zero();

    transition ok {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_silent_return_under_each_selection(source);

    // Keep the inspected loop helpers as separate functions (SIMD leaves still
    // inline under `SelectedPackedVectorPromotion`) after #29116 prunes
    // unreachable inlined callees; full inlining is already checked above.
    let scratch = selected_project_source(
        source,
        &["TargetScalarCleanup", "SelectedPackedVectorPromotion"],
    );
    let build = scratch.path().join("build.omg");
    let base = fs::read_to_string(&build).unwrap().replacen(
        "    Optimizations::enable(",
        "    Optimizations::disable(@mutable builder.optimizations, Optimization::SelectedAcyclicCallInlining);\n    Optimizations::enable(",
        1,
    );
    for target in [
        "linux_x86_64",
        "linux_arm64",
        "macos_arm64",
        "macos_x86_64",
        "windows_x86_64",
        "windows_arm64",
    ] {
        let build_source = base
            .lines()
            .filter(|line| !line.contains("Build::bind(") || line.contains(target))
            .collect::<Vec<_>>()
            .join("\n");
        fs::write(&build, build_source).unwrap();
        let output_directory = scratch.path().join(format!("out-{target}"));
        let (output, report) = observations::run(
            &scratch,
            &[
                "build",
                "--every-validator",
                "--target",
                target,
                "--build-dir",
                output_directory.to_str().unwrap(),
            ],
            &["build.omg"],
        );
        assert!(output.status.success(), "{target} build failed: {report}");
    }

    if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
        let executable = scratch.path().join("out-macos_arm64/simd_lane_add");
        let run = std::process::Command::new(&executable).output().unwrap();
        assert_eq!(
            run.status.code(),
            Some(0),
            "macos_arm64 run failed: {run:?}"
        );
        let disassembler_output = std::process::Command::new("otool")
            .args(["-tV"])
            .arg(&executable)
            .output()
            .unwrap();
        assert!(disassembler_output.status.success());
        let text = String::from_utf8_lossy(&disassembler_output.stdout);
        let mut saw_udot_loop = false;
        let mut saw_sdot_loop = false;
        let mut saw_copy_add_pair = false;
        let mut saw_stp_zero_bytes = false;
        for section in text.split("\n_omega_terminal_machine_").skip(1) {
            if section.contains("udot.4s") && section.contains("ldp\tq") {
                saw_udot_loop = true;
                assert_eq!(
                    section.matches("udot.4s").count(),
                    2,
                    "expected 2 udot.4s in udot_acc_loop:\n{section}"
                );
                assert_eq!(
                    section.matches("ldp\tq").count(),
                    2,
                    "expected 2 paired ldp q in udot_acc_loop:\n{section}"
                );
                let loop_start = section.find("ldp\tq").unwrap();
                let loop_end = section[loop_start..].find("\tb\t").unwrap() + loop_start;
                assert!(
                    !section[loop_start..loop_end].contains("mov.16b"),
                    "expected zero mov.16b inside udot_acc_loop body:\n{section}"
                );
                assert!(
                    !section.contains("str\td8") && !section.contains("str\tq"),
                    "expected zero vector spills in udot_acc_loop:\n{section}"
                );
            }
            if section.contains("sdot.4s") && section.matches("sdot.4s").count() == 2 {
                saw_sdot_loop = true;
                assert!(
                    !section.contains("mov.16b"),
                    "expected zero mov.16b in sdot_acc_loop:\n{section}"
                );
                assert!(
                    !section.contains("str\td8") && !section.contains("str\tq"),
                    "expected zero vector spills in sdot_acc_loop:\n{section}"
                );
            }
            if section.contains("add.16b")
                && section.contains("ldp\tq")
                && section.contains("stp\tq")
            {
                saw_copy_add_pair = true;
                assert_eq!(
                    section.matches("ldp\tq").count(),
                    2,
                    "expected 2 paired ldp q in copy_add_32b:\n{section}"
                );
                assert_eq!(
                    section.matches("stp\tq").count(),
                    1,
                    "expected 1 paired stp q in copy_add_32b:\n{section}"
                );
            }
            if section.contains("stp\txzr, xzr")
                && section.contains("stp\tq0, q0, [sp]")
                && section.contains("stp\tq0, q0, [sp, #0x20]")
            {
                saw_stp_zero_bytes = true;
            }
        }
        if !saw_stp_zero_bytes
            && text.contains("stp\txzr, xzr")
            && text.matches("stp\tq0, q0, [sp").count() >= 2
        {
            saw_stp_zero_bytes = true;
        }
        assert!(
            saw_udot_loop,
            "expected udot_acc_loop with 2x udot.4s + 2x ldp q + 0 loop mov.16b in macos_arm64 disassembly:\n{text}"
        );
        assert!(
            saw_sdot_loop,
            "expected sdot_acc_loop with 2x sdot.4s + 0 mov.16b in macos_arm64 disassembly:\n{text}"
        );
        assert!(
            saw_copy_add_pair,
            "expected copy_add_32b with 2x ldp q + 2x add.16b + stp q in macos_arm64 disassembly:\n{text}"
        );
        assert!(
            saw_stp_zero_bytes,
            "expected check_bulk_zero with stp q0, q0, [sp], stp q0, q0, [sp, #0x20], and vector-free stp xzr, xzr in macos_arm64 disassembly:\n{text}"
        );
    }
}

#[test]
fn wave_z2_simd_seal_and_av1_u16x8_primitives_match_psi_and_native() {
    let source = r#"
use {hardware}/simd/simd.omg as simd;
use {hardware}/simd/mask.omg as mask;
use {hardware}/simd/u8x8.omg as u8x8;
use {hardware}/simd/u8x16.omg as u8x16;
use {hardware}/simd/i16x8.omg as i16x8;
use {hardware}/simd/u16x8.omg as u16x8;
use {hardware}/simd/i32x4.omg as i32x4;
use {hardware}/simd/u32x4.omg as u32x4;
use {hardware}/simd/f32x4.omg as f32x4;
use {hardware}/simd/f64x2.omg as f64x2;

// 1. u8x16::from_slice / store_slice -> ldr q / str q (zero scalar ldrb/strb)
machine copy_u8x16_xor(
    src: @[u8],
    dst: @mutable [u8],
    off: u64,
    key: @|simd|::Lanes<u8, 16>
)
requires src.length >= 32u64 && dst.length >= 32u64 && off <= 16u64 {
    let v: |simd|::Lanes<u8, 16> = |u8x16|::from_slice(src, off);
    let x: |simd|::Lanes<u8, 16> = |u8x16|::bit_xor(@v, key);
    |u8x16|::store_slice(dst, off, @x);
}

// 2. Dynamic splats: f32x4 (dup.4s), f64x2 (dup.2d), u8x8 (dup.8b) — zero STLF stack stores
machine dynamic_splat_f32_f64_u8(
    sf32: f32,
    sf64: f64,
    su8: u8,
    a32: @|simd|::Lanes<f32, 4>,
    a64: @|simd|::Lanes<f64, 2>,
    a8: @|simd|::Lanes<u8, 8>,
    out32: @mutable [f32; 4],
    out64: @mutable [f64; 2],
    out8: @mutable [u8; 8]
) {
    let vf32: |simd|::Lanes<f32, 4> = |f32x4|::splat(sf32);
    let r32: |simd|::Lanes<f32, 4> = |f32x4|::add(a32, @vf32);
    |f32x4|::store(out32, @r32);

    let vf64: |simd|::Lanes<f64, 2> = |f64x2|::splat(sf64);
    let r64: |simd|::Lanes<f64, 2> = |f64x2|::mul(a64, @vf64);
    |f64x2|::store(out64, @r64);

    let vu8: |simd|::Lanes<u8, 8> = |u8x8|::splat(su8);
    let r8: |simd|::Lanes<u8, 8> = |u8x8|::avg(a8, @vu8);
    |u8x8|::store(out8, @r8);
}

// 3. Hardware reductions + FP abs/neg + mask bsl/any/all
machine reduce_and_mask_kernel(
    b16: @|simd|::Lanes<u8, 16>,
    w16: @|simd|::Lanes<i16, 8>,
    d32: @|simd|::Lanes<i32, 4>,
    f32v: @|simd|::Lanes<f32, 4>,
    f64v: @|simd|::Lanes<f64, 2>,
    out_i16: @mutable [i16; 8],
    out_i32: @mutable [i32; 4]
) -> i64 {
    let r_u8_sum: u8 = |u8x16|::reduce_sum(b16);
    let r_u8_min: u8 = |u8x16|::reduce_min(b16);
    let r_u8_max: u8 = |u8x16|::reduce_max(b16);
    let r_i16_sum: i16 = |i16x8|::reduce_sum(w16);
    let r_i16_min: i16 = |i16x8|::reduce_min(w16);
    let r_i16_max: i16 = |i16x8|::reduce_max(w16);
    let r_i32_sum: i32 = |i32x4|::reduce_sum(d32);
    let r_i32_min: i32 = |i32x4|::reduce_min(d32);
    let r_i32_max: i32 = |i32x4|::reduce_max(d32);

    let af32: |simd|::Lanes<f32, 4> = |f32x4|::abs(f32v);
    let rf32: f32 = |f32x4|::reduce_sum(@af32) + |f32x4|::reduce_min(f32v) + |f32x4|::reduce_max(f32v);
    let af64: |simd|::Lanes<f64, 2> = |f64x2|::abs(f64v);
    let nf64: |simd|::Lanes<f64, 2> = |f64x2|::neg(@af64);
    let rf64: f64 = |f64x2|::reduce_sum(@nf64) + |f64x2|::reduce_min(f64v) + |f64x2|::reduce_max(f64v);

    let zero16: |simd|::Lanes<i16, 8> = |i16x8|::splat(0i16);
    let m16: |mask|::Mask<u16, 8> = |i16x8|::cmp_gt(w16, @zero16);
    let neg16: |simd|::Lanes<i16, 8> = |i16x8|::wrapping_neg(w16);
    let sel16: |simd|::Lanes<i16, 8> = |mask|::select_i16x8(@m16, w16, @neg16);
    |i16x8|::store(out_i16, @sel16);

    let zero32: |simd|::Lanes<i32, 4> = |i32x4|::splat(0i32);
    let m32: |mask|::Mask<u32, 4> = |i32x4|::cmp_gt(d32, @zero32);
    let neg32: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_neg(d32);
    let sel32: |simd|::Lanes<i32, 4> = |mask|::select_i32x4(@m32, d32, @neg32);
    |i32x4|::store(out_i32, @sel32);

    let any16: i64 = match |mask|::any_u16x8(@m16) { true -> 1i64, false -> 0i64 };
    let all16: i64 = match |mask|::all_u16x8(@m16) { true -> 1i64, false -> 0i64 };
    let f_ok: i64 = match rf32 == 14.0f32 && rf64 == -6.0f64 { true -> 100i64, false -> 0i64 };

    (r_u8_sum as i64) + (r_u8_min as i64) + (r_u8_max as i64)
        + (r_i16_sum as i64) + (r_i16_min as i64) + (r_i16_max as i64)
        + (r_i32_sum as i64) + (r_i32_min as i64) + (r_i32_max as i64)
        + any16 + all16 * 10i64 + f_ok
}

// 4. AV1 dav1d-style MSAC update + CDEF narrowing kernel:
//    cmhs.8h + cmhi.8h + uhsub.8h + uqsub.8h + umulh + ushl.8h + sshl.8h + sqrshrun.8b
machine av1_msac_and_cdef_kernel(
    cdf: @|simd|::Lanes<u16, 8>,
    thresh: @|simd|::Lanes<u16, 8>,
    shifts: @|simd|::Lanes<i16, 8>,
    coeff: @|simd|::Lanes<i16, 8>,
    out_u16: @mutable [u16; 8],
    out_i16: @mutable [i16; 8],
    out_u8: @mutable [u8; 8]
) -> u64 {
    let m_ge: |mask|::Mask<u16, 8> = |u16x8|::cmp_ge(cdf, thresh);
    let m_gt: |mask|::Mask<u16, 8> = |u16x8|::cmp_gt(cdf, thresh);
    let hsub: |simd|::Lanes<u16, 8> = |u16x8|::sub_halving(cdf, thresh);
    let usub: |simd|::Lanes<u16, 8> = |u16x8|::saturating_sub(cdf, thresh);
    let mulh: |simd|::Lanes<u16, 8> = |u16x8|::mul_high(cdf, thresh);
    let ushl: |simd|::Lanes<u16, 8> = |u16x8|::shift_lanes(@usub, shifts);
    let sshl: |simd|::Lanes<i16, 8> = |i16x8|::shift_lanes(coeff, shifts);
    let narrow: [u8; 8] = |i16x8|::shift_right_round_narrow_u8x8::<4u64>(@sshl);

    let blended: |simd|::Lanes<u16, 8> = |mask|::select_u16x8(@m_ge, @hsub, @mulh);
    let combined: |simd|::Lanes<u16, 8> = |u16x8|::wrapping_add(@blended, @ushl);
    |u16x8|::store(out_u16, @combined);
    |i16x8|::store(out_i16, @sshl);
    $out_u8 = narrow;
    ((|mask|::to_bitmask_u16x8(@m_ge) & 255u64) << 8u64) | (|mask|::to_bitmask_u16x8(@m_gt) & 255u64)
}

public machine main() crashes? Trap {
    // 1. u8x16 from_slice / store_slice
    let src_bytes: [u8; 32] = [
        0u8, 1u8, 2u8, 3u8, 4u8, 5u8, 6u8, 7u8,
        8u8, 9u8, 10u8, 11u8, 12u8, 13u8, 14u8, 15u8,
        16u8, 17u8, 18u8, 19u8, 20u8, 21u8, 22u8, 23u8,
        24u8, 25u8, 26u8, 27u8, 28u8, 29u8, 30u8, 31u8
    ];
    mutable dst_bytes: [u8; 32] = [
        0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8,
        0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8,
        0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8,
        0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8
    ];
    let xor_key: |simd|::Lanes<u8, 16> = |u8x16|::splat(0x5Au8);
    copy_u8x16_xor(@src_bytes[..], @mutable dst_bytes[..], 5u64, @xor_key);
    let ok_slice: bool8 =
        dst_bytes[5] == (5u8 ^ 0x5Au8)
        && dst_bytes[20] == (20u8 ^ 0x5Au8)
        && dst_bytes[4] == 0u8
        && dst_bytes[21] == 0u8;

    // 2. Dynamic splats (f32x4, f64x2, u8x8)
    let a32: |simd|::Lanes<f32, 4> = |f32x4|::load(@[1.0f32, 2.0f32, 3.0f32, 4.0f32]);
    let a64: |simd|::Lanes<f64, 2> = |f64x2|::load(@[2.5f64, -4.0f64]);
    let a8: |simd|::Lanes<u8, 8> = |u8x8|::load(@[10u8, 20u8, 30u8, 40u8, 50u8, 60u8, 70u8, 80u8]);
    mutable out32: [f32; 4] = [0.0f32, 0.0f32, 0.0f32, 0.0f32];
    mutable out64: [f64; 2] = [0.0f64, 0.0f64];
    mutable out8: [u8; 8] = [0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8];
    dynamic_splat_f32_f64_u8(
        2.5f32,
        -2.0f64,
        11u8,
        @a32,
        @a64,
        @a8,
        @mutable out32,
        @mutable out64,
        @mutable out8
    );
    let ok_splat: bool8 =
        out32[0] == 3.5f32 && out32[3] == 6.5f32
        && out64[0] == -5.0f64 && out64[1] == 8.0f64
        && out8[0] == 11u8 && out8[7] == 46u8;

    // 3. Hardware reductions + FP abs/neg + mask bsl/any/all
    let b16: |simd|::Lanes<u8, 16> = |u8x16|::load(@[
        10u8, 2u8, 30u8, 4u8, 5u8, 6u8, 7u8, 8u8,
        9u8, 1u8, 11u8, 12u8, 13u8, 14u8, 15u8, 50u8
    ]);
    // u8: sum = 197, min = 1, max = 50 -> 248
    let w16: |simd|::Lanes<i16, 8> = |i16x8|::load(@[-50i16, 10i16, -20i16, 30i16, 5i16, -5i16, 100i16, -10i16]);
    // i16: sum = 60, min = -50, max = 100 -> 110
    let d32: |simd|::Lanes<i32, 4> = |i32x4|::load(@[-1000i32, 500i32, 2000i32, -250i32]);
    // i32: sum = 1250, min = -1000, max = 2000 -> 2250
    // f32: abs([-3, 1, -4, 2]) sum = 10, min = -4, max = 2 -> rf32 = 8? Wait: 10 + (-4) + 2 = 8.0; let's use [-2, 1, -3, 6]: abs sum = 12, min = -3, max = 6 -> 15? Let's use [-2, 1, 3, 4]: abs sum = 10, min = -2, max = 4 -> 12. Let's use [-2, 2, 4, 4]: abs sum = 12, min = -2, max = 4 -> 14.0!
    let f32v: |simd|::Lanes<f32, 4> = |f32x4|::load(@[-2.0f32, 2.0f32, 4.0f32, 4.0f32]);
    // f64: [-4, 2]: abs=[4,2], neg=[-4,-2], sum=-6, min=-4, max=2 -> -6 + (-4) + 2 = -8; use [-2, 2]: neg=[-2,-2], sum=-4, min=-2, max=2 -> -4; use [-3, 3]: neg=[-3,-3], sum=-6, min=-3, max=3 -> -6.0!
    let f64v: |simd|::Lanes<f64, 2> = |f64x2|::load(@[-3.0f64, 3.0f64]);
    mutable sel_i16: [i16; 8] = [0i16, 0i16, 0i16, 0i16, 0i16, 0i16, 0i16, 0i16];
    mutable sel_i32: [i32; 4] = [0i32, 0i32, 0i32, 0i32];
    let red_total: i64 = reduce_and_mask_kernel(
        @b16,
        @w16,
        @d32,
        @f32v,
        @f64v,
        @mutable sel_i16,
        @mutable sel_i32
    );
    // expected red_total: 248 + 110 + 2250 + 1 + 0 + 100 = 2709
    let u16v: |simd|::Lanes<u16, 8> = |u16x8|::load(@[40000u16, 100u16, 65000u16, 5u16, 1000u16, 200u16, 300u16, 400u16]);
    let u32v: |simd|::Lanes<u32, 4> = |u32x4|::load(@[4000000000u32, 10u32, 3000000000u32, 500u32]);
    let ok_reduce: bool8 =
        red_total == 2709i64
        && sel_i16[0] == 50i16 && sel_i16[1] == 10i16 && sel_i16[6] == 100i16
        && sel_i32[0] == 1000i32 && sel_i32[2] == 2000i32
        && |u16x8|::reduce_min(@u16v) == 5u16
        && |u16x8|::reduce_max(@u16v) == 65000u16
        && |u16x8|::reduce_sum(@u16v) == 41469u16
        && |u32x4|::reduce_min(@u32v) == 10u32
        && |u32x4|::reduce_max(@u32v) == 4000000000u32
        && |u32x4|::reduce_sum(@u32v) == 2705033214u32;

    // 4. le_bytes round-trips (i16x8, u16x8, i32x4, u32x4, f32x4, f64x2)
    mutable buf16: [u8; 32] = [
        0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8,
        0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8,
        0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8,
        0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8
    ];
    |i16x8|::store_le_bytes(@mutable buf16[..], 4u64, @w16);
    let w16_rt: |simd|::Lanes<i16, 8> = |i16x8|::from_le_bytes(@buf16[..], 4u64);
    |u16x8|::store_le_bytes(@mutable buf16[..], 2u64, @u16v);
    let u16_rt: |simd|::Lanes<u16, 8> = |u16x8|::from_le_bytes(@buf16[..], 2u64);
    |i32x4|::store_le_bytes(@mutable buf16[..], 8u64, @d32);
    let d32_rt: |simd|::Lanes<i32, 4> = |i32x4|::from_le_bytes(@buf16[..], 8u64);
    |u32x4|::store_slice_le(@mutable buf16[..], 6u64, @u32v);
    let u32_rt: |simd|::Lanes<u32, 4> = |u32x4|::from_slice_le(@buf16[..], 6u64);
    |f32x4|::store_le_bytes(@mutable buf16[..], 4u64, @f32v);
    let f32_rt: |simd|::Lanes<f32, 4> = |f32x4|::from_le_bytes(@buf16[..], 4u64);
    |f64x2|::store_le_bytes(@mutable buf16[..], 8u64, @f64v);
    let f64_rt: |simd|::Lanes<f64, 2> = |f64x2|::from_le_bytes(@buf16[..], 8u64);
    let ok_bytes: bool8 =
        w16_rt.values[0] == -50i16 && w16_rt.values[6] == 100i16
        && u16_rt.values[0] == 40000u16 && u16_rt.values[2] == 65000u16
        && d32_rt.values[0] == -1000i32 && d32_rt.values[2] == 2000i32
        && u32_rt.values[0] == 4000000000u32 && u32_rt.values[2] == 3000000000u32
        && f32_rt.values[0] == -2.0f32 && f32_rt.values[3] == 4.0f32
        && f64_rt.values[0] == -3.0f64 && f64_rt.values[1] == 3.0f64;

    // 5. AV1 MSAC + CDEF kernel: cmhs, cmhi, uhsub, uqsub, umulh, ushl, sshl, sqrshrun
    let cdf: |simd|::Lanes<u16, 8> = |u16x8|::load(@[
        32768u16, 20000u16, 10000u16, 65535u16, 0u16, 40000u16, 100u16, 12345u16
    ]);
    let thresh: |simd|::Lanes<u16, 8> = |u16x8|::load(@[
        32768u16, 15000u16, 20000u16, 0u16, 65535u16, 50000u16, 100u16, 1000u16
    ]);
    // m_ge bits: 0(eq),1(gt),3(gt),6(eq),7(gt) = 0b1100_1011 = 203
    // m_gt bits: 1,3,7 = 0b1000_1010 = 138
    // uhsub:
    //   0: (32768-32768)>>1 = 0
    //   1: (20000-15000)>>1 = 2500
    //   2: (10000-20000)>>1 = -5000 -> u16 60536
    //   3: (65535-0)>>1 = 32767
    //   4: (0-65535)>>1 = -32768 -> u16 32768
    //   5: (40000-50000)>>1 = -5000 -> u16 60536
    //   6: (100-100)>>1 = 0
    //   7: (12345-1000)>>1 = 5672
    // uqsub: [0, 5000, 0, 65535, 0, 0, 0, 11345]
    // mulh:
    //   2: (10000*20000)>>16 = 3051
    //   4: 0
    //   5: (40000*50000)>>16 = 30517
    let shifts: |simd|::Lanes<i16, 8> = |i16x8|::load(@[0i16, -2i16, 3i16, -8i16, -16i16, 16i16, 2i16, -3i16]);
    // ushl(uqsub, shifts):
    //   0: 0
    //   1: 5000 >> 2 = 1250
    //   2: 0
    //   3: 65535 >> 8 = 255
    //   4..6: 0
    //   7: 11345 >> 3 = 1418
    // blended (m_ge ? hsub : mulh):
    //   [0, 2500, 3051, 32767, 0, 30517, 0, 5672]
    // combined (blended + ushl):
    //   [0, 3750, 3051, 33022, 0, 30517, 0, 7090]
    let coeff: |simd|::Lanes<i16, 8> = |i16x8|::load(@[
        -100i16, 4000i16, 500i16, -2048i16, -500i16, 123i16, 2000i16, 16384i16
    ]);
    // sshl(coeff, shifts):
    //   0 (0): -100
    //   1 (-2): 4000 >> 2 = 1000
    //   2 (+3): 500 << 3 = 4000
    //   3 (-8): -2048 >> 8 = -8
    //   4 (-16): -500 >> 16 = -1 (arithmetic!)
    //   5 (+16): 0
    //   6 (+2): 2000 << 2 = 8000
    //   7 (-3): 16384 >> 3 = 2048
    // sqrshrun::<4>(sshl) = clamp((x + 8) >> 4, 0, 255):
    //   0: (-100+8)>>4 = -6 -> 0
    //   1: (1000+8)>>4 = 63
    //   2: (4000+8)>>4 = 250
    //   3: (-8+8)>>4 = 0
    //   4: (-1+8)>>4 = 0
    //   5: (0+8)>>4 = 0
    //   6: (8000+8)>>4 = 500 -> 255 (saturate!)
    //   7: (2048+8)>>4 = 128
    mutable av1_u16: [u16; 8] = [0u16, 0u16, 0u16, 0u16, 0u16, 0u16, 0u16, 0u16];
    mutable av1_i16: [i16; 8] = [0i16, 0i16, 0i16, 0i16, 0i16, 0i16, 0i16, 0i16];
    mutable av1_u8: [u8; 8] = [0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8];
    let masks: u64 = av1_msac_and_cdef_kernel(
        @cdf,
        @thresh,
        @shifts,
        @coeff,
        @mutable av1_u16,
        @mutable av1_i16,
        @mutable av1_u8
    );
    let ok_av1: bool8 =
        masks == ((203u64 << 8u64) | 138u64)
        && av1_u16[0] == 0u16 && av1_u16[1] == 3750u16 && av1_u16[2] == 3051u16
        && av1_u16[3] == 33022u16 && av1_u16[4] == 0u16 && av1_u16[5] == 30517u16
        && av1_u16[6] == 0u16 && av1_u16[7] == 7090u16
        && av1_i16[0] == -100i16 && av1_i16[1] == 1000i16 && av1_i16[2] == 4000i16
        && av1_i16[3] == -8i16 && av1_i16[4] == -1i16 && av1_i16[5] == 0i16
        && av1_i16[6] == 8000i16 && av1_i16[7] == 2048i16
        && av1_u8[0] == 0u8 && av1_u8[1] == 63u8 && av1_u8[2] == 250u8 && av1_u8[3] == 0u8
        && av1_u8[4] == 0u8 && av1_u8[5] == 0u8 && av1_u8[6] == 255u8 && av1_u8[7] == 128u8;

    transition ok_slice && ok_splat && ok_reduce && ok_bytes && ok_av1 {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    // 1. Psi interpreter exit 0 on default selection.
    assert_silent_return_under_each_selection(source);

    // 2. Full 6-target native matrix build with --every-validator!
    let scratch = selected_project_source(
        source,
        &[
            "SelectedAcyclicCallInlining",
            "SelectedPackedVectorPromotion",
        ],
    );
    let build = scratch.path().join("build.omg");
    let base = fs::read_to_string(&build).unwrap();
    for target in [
        "linux_x86_64",
        "linux_arm64",
        "macos_arm64",
        "macos_x86_64",
        "windows_x86_64",
        "windows_arm64",
    ] {
        let build_source = base
            .lines()
            .filter(|line| !line.contains("Build::bind(") || line.contains(target))
            .collect::<Vec<_>>()
            .join("\n");
        fs::write(&build, build_source).unwrap();
        let output_directory = scratch.path().join(format!("out-{target}"));
        let (output, report) = observations::run(
            &scratch,
            &[
                "build",
                "--every-validator",
                "--target",
                target,
                "--build-dir",
                output_directory.to_str().unwrap(),
            ],
            &["build.omg"],
        );
        assert!(output.status.success(), "{target} build failed: {report}");
    }

    // 3. Execute macos_arm64 binary and pin exact NEON disassembly!
    if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
        let executable = scratch.path().join("out-macos_arm64/simd_lane_add");
        let run = std::process::Command::new(&executable).output().unwrap();
        assert_eq!(
            run.status.code(),
            Some(0),
            "macos_arm64 native run failed: {run:?}"
        );
        let disassembler_output = std::process::Command::new("otool")
            .args(["-tV"])
            .arg(&executable)
            .output()
            .unwrap();
        assert!(disassembler_output.status.success());
        let text = String::from_utf8_lossy(&disassembler_output.stdout);
        let mut saw_copy_xor = false;
        let mut saw_dynamic_splats = false;
        let mut saw_reduce_and_mask = false;
        let mut saw_av1_kernel = false;
        for (section_index, section) in text.split("\n_omega_terminal_machine_").enumerate() {
            if section.contains("eor.16b")
                && (section.contains("ldr\tq") || section.contains("ldur\tq"))
                && (section.contains("str\tq") || section.contains("stur\tq"))
            {
                saw_copy_xor = true;
                if section_index > 0 {
                    assert!(
                        !section.contains("ldrb\t") && !section.contains("strb\t"),
                        "u8x16::from_slice/store_slice must emit 0 ldrb/strb:\n{section}"
                    );
                }
            }
            if (section.contains("dup.4s")
                && section.contains("dup.2d")
                && section.contains("dup.8b"))
                || (section_index == 0
                    && section.contains("fadd.4s")
                    && section.contains("fmul.2d")
                    && (section.contains("urhadd.8b") || section.contains("urhadd.16b")))
            {
                saw_dynamic_splats = true;
                if section_index > 0 {
                    assert!(
                        !section.contains("strb\t") && !section.contains("sp"),
                        "dynamic f32x4/f64x2/u8x8 splats must emit 0 scalar STLF stack stores or stack frame:\n{section}"
                    );
                }
            }
            if section.contains("sminv.8h")
                && section.contains("addv.4s")
                && section.contains("fabs.4s")
            {
                saw_reduce_and_mask = true;
                assert!(
                    section.contains("bsl.16b"),
                    "mask select_i16x8/select_i32x4 must fuse to bsl.16b:\n{section}"
                );
                assert!(
                    section.contains("fabs.2d") && section.contains("fneg.2d"),
                    "expected fabs.2d and fneg.2d:\n{section}"
                );
                assert!(
                    section.contains("faddp")
                        && section.contains("fminnmv")
                        && section.contains("fmaxnmv"),
                    "expected faddp/fminnmv/fmaxnmv float reductions:\n{section}"
                );
                assert!(
                    section.contains("smaxv.8h"),
                    "expected smaxv.8h for mask::all_u16x8/reduce_max:\n{section}"
                );
            }
            if section.contains("cmhs.8h") && section.contains("uhsub.8h") {
                saw_av1_kernel = true;
                for mnemonic in [
                    "cmhi.8h",
                    "uqsub.8h",
                    "umull.4s",
                    "umull2.4s",
                    "uzp2.8h",
                    "ushl.8h",
                    "sshl.8h",
                    "sqrshrun.8b",
                    "bsl.16b",
                ] {
                    assert!(
                        section.contains(mnemonic),
                        "AV1 kernel missing expected NEON instruction `{mnemonic}`:\n{section}"
                    );
                }
            }
        }
        assert!(saw_copy_xor, "missing copy_u8x16_xor NEON section:\n{text}");
        assert!(
            saw_dynamic_splats,
            "missing dynamic_splat_f32_f64_u8 (dup.4s + dup.2d + dup.8b) NEON section:\n{text}"
        );
        assert!(
            saw_reduce_and_mask,
            "missing reduce_and_mask_kernel NEON section:\n{text}"
        );
        assert!(
            saw_av1_kernel,
            "missing av1_msac_and_cdef_kernel NEON section:\n{text}"
        );
    }
}

#[test]
fn text_simd_shuffle_and_polynomial_product_match_psi() {
    let source = include_str!("../../fixtures/simd/positive/shuffle_and_clmul/main.omg");
    assert_silent_return_under_each_selection(source);
}

#[test]
fn castagnoli_vectors_and_parallel_bit_masks_match_psi() {
    let source = include_str!("../../fixtures/simd/positive/crc32c_and_bit_masks/main.omg");
    assert_silent_return_under_each_selection(source);
}

#[test]
fn fips197_aes128_round_vectors_match_psi_and_native() {
    let source = include_str!("../../fixtures/simd/positive/aes128_round_vectors/main.omg");
    assert_silent_return_under_each_selection(source);
}

#[test]
fn nist_sha256_round_and_schedule_vectors_match_psi_and_native() {
    let source = include_str!("../../fixtures/simd/positive/sha256_round_vectors/main.omg");
    assert_silent_return_under_each_selection(source);
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn x86_crypto_deployments_select_only_the_declared_instructions() {
    let aes_instructions = ["aesenc", "aesenclast", "aesdec", "aesdeclast"];
    let sha_instructions = ["sha256rnds2", "sha256msg1", "sha256msg2"];
    for (source, deployment, unrelated_deployment, available, expected_instructions) in [
        (
            include_str!("../../fixtures/simd/positive/aes128_round_vectors/main.omg"),
            "AesNi",
            "ShaNi",
            std::is_x86_feature_detected!("aes"),
            aes_instructions.as_slice(),
        ),
        (
            include_str!("../../fixtures/simd/positive/sha256_round_vectors/main.omg"),
            "ShaNi",
            "AesNi",
            std::is_x86_feature_detected!("sha"),
            sha_instructions.as_slice(),
        ),
    ] {
        let set_deployment = |scratch: &TemporaryDirectory, deployment: &str| {
            let build_path = scratch.path().join("build.omg");
            let build = fs::read_to_string(&build_path).unwrap().replacen(
                "    Build::bind(",
                &format!(
                    "    builder.x86_deployment_features = X86DeploymentFeatures::{deployment};\n    Build::bind("
                ),
                1,
            );
            fs::write(build_path, build).unwrap();
        };
        let deployed_project = |deployment: &str| {
            let scratch = project_source(source);
            set_deployment(&scratch, deployment);
            scratch
        };

        let mut baseline_disassembly = None;
        // A package can supply the same logical filenames and declarations.
        // Even a comment changes the authenticated implementation bytes.
        let unrecognized = deployed_project(deployment);
        let hardware = support::repository_root().join("source/library/hardware");
        let local = unrecognized.path().join("hardware");
        fs::create_dir_all(local.join("simd")).unwrap();
        for relative in ["build.omg", "simd/simd.omg"] {
            fs::copy(hardware.join(relative), local.join(relative)).unwrap();
        }
        for relative in ["simd/aes.omg", "simd/sha256.omg"] {
            let original = fs::read_to_string(hardware.join(relative)).unwrap();
            fs::write(local.join(relative), format!("{original}\n// Local copy\n")).unwrap();
        }
        let path = unrecognized.path().join("build.omg");
        let build = fs::read_to_string(&path)
            .unwrap()
            .replace(&hardware.to_string_lossy().replace('\\', "/"), "hardware");
        fs::write(path, build).unwrap();
        // Hold the source path fixed for the byte comparison. Different
        // project roots can change function order and relative call offsets.
        let baseline = project_source(source);
        let accelerated = deployed_project(deployment);
        for (scratch, expected, change_deployment) in [
            (&baseline, &[][..], None),
            (&baseline, &[][..], Some(unrelated_deployment)),
            (&unrecognized, &[][..], None),
            (&accelerated, expected_instructions, None),
        ] {
            if let Some(feature) = change_deployment {
                set_deployment(scratch, feature);
            }
            let (output, report) = observations::run(
                scratch,
                &["build", "--target", "linux_x86_64"],
                &["build.omg"],
            );
            assert!(output.status.success(), "{report}");
            let disassembly = disassemble_linux_x86_64(&scratch.path().join("build/simd_lane_add"));
            if scratch.path() == baseline.path() {
                let code = disassembly
                    .split_once("Disassembly of section .data:")
                    .unwrap()
                    .1;
                if let Some(baseline) = &baseline_disassembly {
                    assert_eq!(
                        code, baseline,
                        "{deployment}: unrelated feature changed the code"
                    );
                } else {
                    baseline_disassembly = Some(code.to_owned());
                }
            }
            for instruction in aes_instructions.iter().chain(&sha_instructions) {
                let emitted = disassembly
                    .lines()
                    .filter_map(|line| line.split('\t').nth(2))
                    .filter_map(|assembly| assembly.split_whitespace().next())
                    .any(|mnemonic| mnemonic == *instruction);
                assert_eq!(
                    emitted,
                    expected.contains(instruction),
                    "{deployment}: {instruction}"
                );
            }
        }

        if available {
            let comparison = deployed_project(deployment);
            let build_path = comparison.path().join("build.omg");
            let build = fs::read_to_string(&build_path).unwrap().replacen(
                "    Build::bind(",
                "    _ = builder.tests.group::<|app|::CryptoVectors::compare>();\n    Build::bind(",
                1,
            );
            fs::write(build_path, build).unwrap();
            let (output, report) = observations::run(
                &comparison,
                &["build", "--target", "linux_x86_64", "--compare-tests"],
                &["build.omg"],
            );
            assert!(output.status.success(), "{report}");
            assert!(report.contains("native/Psi comparison agrees"), "{report}");
        }
    }
}

#[test]
fn counted_f32_keeps_separate_rounding_and_nan_order_through_cleanup() {
    let project = observations::project::stage(
        "auto-vectorize-f32",
        &[
            (
                "build.omg",
                include_str!("../../fixtures/simd/positive/auto_vectorize_f32/build.omg"),
            ),
            (
                "main.omg",
                include_str!("../../fixtures/simd/positive/auto_vectorize_f32/main.omg"),
            ),
        ],
    );
    let (output, report) = observations::run(
        &project,
        &["build", "--every-validator", "--compare-tests"],
        &["build.omg"],
    );
    assert!(output.status.success(), "{report}");
    for name in ["separate_rounding", "ordered_nan"] {
        let prefix = format!("test `{name}`");
        assert!(
            report
                .lines()
                .any(|line| line.starts_with(&prefix)
                    && line.contains("native/Psi comparison agrees")),
            "{report}"
        );
    }
    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    {
        // A scalar fallback would also pass the bit comparisons.
        let disassembly = std::process::Command::new("otool")
            .arg("-tvV")
            .arg(project.path().join("build/neon_edges"))
            .output()
            .unwrap();
        assert!(disassembly.status.success(), "{disassembly:?}");
        let assembly = String::from_utf8_lossy(&disassembly.stdout);
        // Array initialization elsewhere in the binary also emits paired stores.
        let scale_add = assembly
            .split(":\n")
            .find(|body| body.contains("fmul.4s"))
            .unwrap_or_else(|| panic!("missing packed scale-add in {assembly}"));
        for instruction in ["dup.4s", "fadd.4s", "ldp\tq", "stp\tq", "fmul\t", "fadd\t"] {
            assert!(
                scale_add.contains(instruction),
                "missing {instruction} in {scale_add}"
            );
        }
        assert!(
            !assembly.contains("fmla.4s") && !assembly.contains("fmadd\t"),
            "{assembly}"
        );
    }
}

#[test]
fn ml_tensor_dot_half_and_reductions_match_psi_and_native() {
    let source = include_str!("../../fixtures/simd/positive/ml_tensor/main.omg");
    assert_silent_return_under_each_selection(source);
    let comparison = project_source(source);
    let build = comparison.path().join("build.omg");
    let text = fs::read_to_string(&build).unwrap().replacen(
        "    Build::bind(",
        "    _ = builder.tests.group::<|app|::SimdChecks::compare>();\n    Build::bind(",
        1,
    );
    fs::write(build, text).unwrap();
    let (output, report) =
        observations::run(&comparison, &["build", "--compare-tests"], &["build.omg"]);
    assert!(output.status.success(), "{report}");
    assert!(
        report.contains("test `main`") && report.contains("passed on Psi interpreter"),
        "{report}"
    );
    if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        let scratch = project_source(source);
        let (output, report) = observations::run(
            &scratch,
            &["build", "--target", "linux_x86_64"],
            &["build.omg"],
        );
        assert!(output.status.success(), "{report}");
        let binary = scratch.path().join("build/simd_lane_add");
        let disassembly = disassemble_linux_x86_64(&binary);
        assert!(!disassembly.contains("vpdpbusd"), "{disassembly}");
        // Returning a 32-byte result in one YMM store requires an AVX-capable
        // deployment. Keep the baseline check independent of that guarantee.
        let scratch = standalone_dot_helpers(source);
        let path = scratch.path().join("build.omg");
        let build = fs::read_to_string(&path).unwrap().replacen(
            "    Build::bind(",
            "    builder.cpu_features.linux_x86_64[0] = CpuFeatureSetting::<|x86|::Feature>::Set {
        feature: |x86|::Feature::Avx2, policy: CpuFeaturePolicy::Guaranteed
    };
    Build::bind(",
            1,
        );
        fs::write(
            path,
            format!("use {{omega}}/language/core/hardware/x86_64.omg as x86;\n{build}"),
        )
        .unwrap();
        let (output, report) = observations::run(
            &scratch,
            &["build", "--target", "linux_x86_64"],
            &["build.omg"],
        );
        assert!(output.status.success(), "{report}");
        let disassembly = disassemble_linux_x86_64(&scratch.path().join("build/simd_lane_add"));
        assert!(!disassembly.contains("vpdpbusd"), "{disassembly}");
        let register_only_dots = disassembly
            .split("\tret\n")
            .filter(|body| {
                body.contains("vpmaddubsw")
                    && body.contains("ymm")
                    && !body.contains("xmm")
                    && !body.contains("rsp")
                    && !body.contains("rbp")
                    && !body.contains("\tpush")
                    && !body.contains("\tpop")
                    && !body.contains("\tcall")
            })
            .count();
        assert!(
            register_only_dots >= 2,
            "expected both dot helpers to use YMM registers without stack traffic:\n{disassembly}"
        );
        for mnemonic in ["vpmaddubsw", "vpmaddwd", "vpaddd", "vcvtph2ps", "vcvtps2ph"] {
            assert!(
                disassembly
                    .lines()
                    .any(|line| line.contains(mnemonic) && line.contains("ymm")),
                "missing YMM form of {mnemonic}:\n{disassembly}"
            );
        }
    }
    let scratch = project_source(source);
    let (output, report) = observations::run(
        &scratch,
        &["build", "--target", "linux_arm64"],
        &["build.omg"],
    );
    assert!(output.status.success(), "{report}");
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn avx_vnni_tensor_dot_matches_psi_and_emits_register_only_instructions() {
    check_vnni_tensor_dot("AvxVnni", 0xc4, std::is_x86_feature_detected!("avxvnni"));
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn avx512_vnni_tensor_dot_matches_psi_and_emits_evex_instructions() {
    check_vnni_tensor_dot(
        "Avx512Vnni",
        0x62,
        std::is_x86_feature_detected!("avx512vnni") && std::is_x86_feature_detected!("avx512vl"),
    );
}

// The register checks need separate helper bodies. Default inlining (and
// `SimdLeavesOnly` under `SelectedPackedVectorPromotion` after #29116 prunes
// unreachable callees) can inline loop-free SIMD leaves into `main`, so wrap
// each inspected operation in a 1-step tail-recursive helper for the
// disassembly sub-build while keeping `main.omg` and full-inlining comparisons
// untouched.
fn standalone_dot_helpers(source: &str) -> TemporaryDirectory {
    let wrapped = source
        .replacen(
            "|i32x8|::dot_add_i8x32(@acc, @a, @b)",
            "standalone_dot_add_i8x32(@acc, @a, @b, 1u64)",
            1,
        )
        .replacen(
            "|i32x8|::dot_add_u8_i8_x32(@acc, @u, @b)",
            "standalone_dot_add_u8_i8_x32(@acc, @u, @b, 1u64)",
            1,
        )
        .replacen(
            "|f32x8|::from_i32x8(@signed)",
            "standalone_from_i32x8(@signed, 1u64)",
            1,
        );
    assert_ne!(wrapped, source);
    let wrapped = format!(
        "{wrapped}\n\
machine standalone_dot_add_i8x32(\n\
    accumulator: @|simd|::Lanes<i32, 8>,\n\
    left: @[i8; 32],\n\
    right: @[i8; 32],\n\
    steps: u64\n\
) -> |simd|::Lanes<i32, 8>\n\
    terminates by steps\n\
{{\n\
    transition steps > 1u64 {{\n\
        true -> standalone_dot_add_i8x32(accumulator, left, right, steps - 1u64),\n\
        false -> |i32x8|::dot_add_i8x32(accumulator, left, right)\n\
    }}\n\
}}\n\
machine standalone_dot_add_u8_i8_x32(\n\
    accumulator: @|simd|::Lanes<i32, 8>,\n\
    left: @[u8; 32],\n\
    right: @[i8; 32],\n\
    steps: u64\n\
) -> |simd|::Lanes<i32, 8>\n\
    terminates by steps\n\
{{\n\
    transition steps > 1u64 {{\n\
        true -> standalone_dot_add_u8_i8_x32(accumulator, left, right, steps - 1u64),\n\
        false -> |i32x8|::dot_add_u8_i8_x32(accumulator, left, right)\n\
    }}\n\
}}\n\
machine standalone_from_i32x8(\n\
    values: @|simd|::Lanes<i32, 8>,\n\
    steps: u64\n\
) -> |simd|::Lanes<f32, 8>\n\
    terminates by steps\n\
{{\n\
    transition steps > 1u64 {{\n\
        true -> standalone_from_i32x8(values, steps - 1u64),\n\
        false -> |f32x8|::from_i32x8(values)\n\
    }}\n\
}}\n"
    );
    let scratch = project_source(&wrapped);
    let path = scratch.path().join("build.omg");
    let build = fs::read_to_string(&path).unwrap().replacen(
        "    Build::bind(",
        "    Optimizations::disable(@mutable builder.optimizations, Optimization::SelectedAcyclicCallInlining);\n    Build::bind(",
        1,
    );
    fs::write(path, build).unwrap();
    scratch
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn check_vnni_tensor_dot(deployment: &str, prefix: u8, available: bool) {
    let source = include_str!("../../fixtures/simd/positive/ml_tensor/main.omg");
    let deployed_project = |selections: &[&str], register_tests: bool| {
        let scratch = if register_tests {
            selected_project_source(source, selections)
        } else {
            standalone_dot_helpers(source)
        };
        let build_path = scratch.path().join("build.omg");
        let registration = if register_tests {
            "    _ = builder.tests.group::<|app|::SimdChecks::compare>();\n"
        } else {
            ""
        };
        let configuration = format!(
            "    builder.x86_deployment_features = X86DeploymentFeatures::{deployment};\n{registration}    Build::bind("
        );
        let build = fs::read_to_string(&build_path).unwrap().replacen(
            "    Build::bind(",
            &configuration,
            1,
        );
        fs::write(&build_path, build).unwrap();
        scratch
    };
    let scratch = deployed_project(&[], false);
    let (output, report) = observations::run(
        &scratch,
        &["build", "--target", "linux_x86_64"],
        &["build.omg"],
    );
    assert!(output.status.success(), "{report}");
    let disassembly = disassemble_linux_x86_64(&scratch.path().join("build/simd_lane_add"));
    let expected_prefix = format!("{prefix:02x} ");
    let dot_count = |body: &str| {
        body.lines()
            .filter(|line| {
                line.contains("vpdpbusd ymm")
                    && line.split_once(':').is_some_and(|(_, instruction)| {
                        instruction.trim_start().starts_with(&expected_prefix)
                    })
            })
            .count()
    };
    let register_bodies: Vec<_> = disassembly
        .split("\tret\n")
        .filter(|body| {
            !["xmm", "rsp", "rbp", "\tpush", "\tpop", "\tcall"]
                .iter()
                .any(|mnemonic| body.contains(mnemonic))
        })
        .collect();
    assert!(
        register_bodies
            .iter()
            .any(|body| dot_count(body) == 1 && !body.contains("vpmaddubsw")),
        "missing single-instruction mixed dot:\n{disassembly}"
    );
    assert!(
        register_bodies.iter().any(|body| {
            dot_count(body) == 2 && body.contains("vpsignb ymm") && !body.contains("vpmaddubsw")
        }),
        "missing exact signed dot:\n{disassembly}"
    );
    assert!(
        register_bodies
            .iter()
            .any(|body| body.matches("vcvtdq2ps ymm").count() == 1),
        "missing single-register conversion:\n{disassembly}"
    );

    if available {
        for selections in SELECTIONS {
            let comparison = deployed_project(selections, true);
            let (output, report) = observations::run(
                &comparison,
                &["build", "--target", "linux_x86_64", "--compare-tests"],
                &["build.omg"],
            );
            assert!(output.status.success(), "{selections:?}: {report}");
            assert!(report.contains("native/Psi comparison agrees"), "{report}");
        }
    }
}

#[test]
fn packed_avx2_f32x8_min_max_and_converts_agree_psi_native_and_cross_targets() {
    let source = r#"
use {omega}/language/core/float/float.omg as flt;
use {hardware}/simd/simd.omg as simd;
use {hardware}/simd/mask.omg as mask;
use {hardware}/simd/f32x8.omg as f32x8;
use {hardware}/simd/i16x8.omg as i16x8;
use {hardware}/simd/i32x8.omg as i32x8;

public machine main() crashes? Trap terminates? {
    let nan: f32 = 0.0f32 / 0.0f32;
    let pos_inf: f32 = 1.0f32 / 0.0f32;
    let neg_inf: f32 = -1.0f32 / 0.0f32;

    let fa: |simd|::Lanes<f32, 8> = |f32x8|::load(@[
        -3.5f32, 2.25f32, -0.0f32, nan, 5.0f32, pos_inf, neg_inf, 100.0f32
    ]);
    let fb: |simd|::Lanes<f32, 8> = |f32x8|::load(@[
        1.5f32, -4.25f32, 0.0f32, 7.0f32, nan, 1.0f32, -1.0f32, 100.0f32
    ]);
    let fmin: |simd|::Lanes<f32, 8> = |f32x8|::min(@fa, @fb);
    let fmax: |simd|::Lanes<f32, 8> = |f32x8|::max(@fa, @fb);

    let ok_minmax: bool8 =
        fmin.values[0] == -3.5f32
        && fmin.values[1] == -4.25f32
        && |flt|::to_bits(fmin.values[2]) == |flt|::to_bits(-0.0f32)
        && fmin.values[3] == 7.0f32
        && fmin.values[4] == 5.0f32
        && fmin.values[5] == 1.0f32
        && fmin.values[6] == neg_inf
        && fmin.values[7] == 100.0f32
        && fmax.values[0] == 1.5f32
        && fmax.values[1] == 2.25f32
        && |flt|::to_bits(fmax.values[2]) == |flt|::to_bits(0.0f32)
        && fmax.values[3] == 7.0f32
        && fmax.values[4] == 5.0f32
        && fmax.values[5] == pos_inf
        && fmax.values[6] == -1.0f32
        && fmax.values[7] == 100.0f32;

    let fconv_in: |simd|::Lanes<f32, 8> = |f32x8|::load(@[
        -3.9f32, 42.7f32, 0.0f32, nan, 3000000000.0f32, -3000000000.0f32, pos_inf, neg_inf
    ]);
    let sat_i32: |simd|::Lanes<i32, 8> = |f32x8|::to_i32x8_saturating(@fconv_in);
    let ok_to_i32: bool8 =
        sat_i32.values[0] == -3i32
        && sat_i32.values[1] == 42i32
        && sat_i32.values[2] == 0i32
        && sat_i32.values[3] == 0i32
        && sat_i32.values[4] == 2147483647i32
        && sat_i32.values[5] == -2147483648i32
        && sat_i32.values[6] == 2147483647i32
        && sat_i32.values[7] == -2147483648i32;

    let i32_in: |simd|::Lanes<i32, 8> = |i32x8|::load(@[
        0i32, 1i32, -1i32, 12345i32, -54321i32, 16777216i32, -2147483648i32, 256i32
    ]);
    let from_i32: |simd|::Lanes<f32, 8> = |f32x8|::from_i32x8(@i32_in);
    let ok_from_i32: bool8 =
        from_i32.values[0] == 0.0f32
        && from_i32.values[1] == 1.0f32
        && from_i32.values[2] == -1.0f32
        && from_i32.values[3] == 12345.0f32
        && from_i32.values[4] == -54321.0f32
        && from_i32.values[5] == 16777216.0f32
        && from_i32.values[6] == -2147483648.0f32
        && from_i32.values[7] == 256.0f32;

    let low_half: |simd|::Lanes<f32, 4> = |f32x8|::low(@fa);
    let high_half: |simd|::Lanes<f32, 4> = |f32x8|::high(@fa);
    let rebuilt: |simd|::Lanes<f32, 8> = |f32x8|::from_halves(@low_half, @high_half);
    let ok_halves: bool8 =
        low_half.values[0] == -3.5f32
        && low_half.values[1] == 2.25f32
        && |flt|::to_bits(low_half.values[2]) == |flt|::to_bits(-0.0f32)
        && high_half.values[0] == 5.0f32
        && high_half.values[1] == pos_inf
        && high_half.values[2] == neg_inf
        && high_half.values[3] == 100.0f32
        && rebuilt.values[0] == -3.5f32
        && rebuilt.values[1] == 2.25f32
        && |flt|::to_bits(rebuilt.values[2]) == |flt|::to_bits(-0.0f32)
        && rebuilt.values[4] == 5.0f32
        && rebuilt.values[5] == pos_inf
        && rebuilt.values[6] == neg_inf
        && rebuilt.values[7] == 100.0f32;

    let neg_fa: |simd|::Lanes<f32, 8> = |f32x8|::neg(@fa);
    let ok_neg: bool8 =
        neg_fa.values[0] == 3.5f32
        && neg_fa.values[1] == -2.25f32
        && |flt|::to_bits(neg_fa.values[2]) == |flt|::to_bits(0.0f32)
        && neg_fa.values[4] == -5.0f32
        && neg_fa.values[5] == neg_inf
        && neg_fa.values[6] == pos_inf
        && neg_fa.values[7] == -100.0f32;

    let ca: |simd|::Lanes<f32, 8> = |f32x8|::load(@[
        1.0f32, 2.0f32, 3.0f32, -0.0f32, nan, 5.0f32, -4.0f32, 7.0f32
    ]);
    let cb: |simd|::Lanes<f32, 8> = |f32x8|::load(@[
        1.0f32, 3.0f32, 2.0f32, 0.0f32, 5.0f32, nan, -4.0f32, 6.0f32
    ]);
    let m_eq: |mask|::Mask<u32, 8> = |f32x8|::cmp_eq(@ca, @cb);
    let m_lt: |mask|::Mask<u32, 8> = |f32x8|::cmp_lt(@ca, @cb);
    let m_le: |mask|::Mask<u32, 8> = |f32x8|::cmp_le(@ca, @cb);
    let m_gt: |mask|::Mask<u32, 8> = |f32x8|::cmp_gt(@ca, @cb);
    let m_ge: |mask|::Mask<u32, 8> = |f32x8|::cmp_ge(@ca, @cb);
    let selected: |simd|::Lanes<f32, 8> = |f32x8|::select(@m_lt, @ca, @cb);
    let ok_cmp_select: bool8 =
        m_eq.lanes[0] == 0xffff_ffffu32
        && m_eq.lanes[1] == 0u32
        && m_eq.lanes[2] == 0u32
        && m_eq.lanes[3] == 0xffff_ffffu32
        && m_eq.lanes[4] == 0u32
        && m_eq.lanes[5] == 0u32
        && m_eq.lanes[6] == 0xffff_ffffu32
        && m_eq.lanes[7] == 0u32
        && m_lt.lanes[0] == 0u32
        && m_lt.lanes[1] == 0xffff_ffffu32
        && m_lt.lanes[2] == 0u32
        && m_lt.lanes[3] == 0u32
        && m_lt.lanes[4] == 0u32
        && m_lt.lanes[5] == 0u32
        && m_lt.lanes[6] == 0u32
        && m_lt.lanes[7] == 0u32
        && m_le.lanes[0] == 0xffff_ffffu32
        && m_le.lanes[1] == 0xffff_ffffu32
        && m_le.lanes[2] == 0u32
        && m_le.lanes[3] == 0xffff_ffffu32
        && m_le.lanes[4] == 0u32
        && m_le.lanes[5] == 0u32
        && m_le.lanes[6] == 0xffff_ffffu32
        && m_le.lanes[7] == 0u32
        && m_gt.lanes[0] == 0u32
        && m_gt.lanes[1] == 0u32
        && m_gt.lanes[2] == 0xffff_ffffu32
        && m_gt.lanes[3] == 0u32
        && m_gt.lanes[4] == 0u32
        && m_gt.lanes[5] == 0u32
        && m_gt.lanes[6] == 0u32
        && m_gt.lanes[7] == 0xffff_ffffu32
        && m_ge.lanes[0] == 0xffff_ffffu32
        && m_ge.lanes[1] == 0u32
        && m_ge.lanes[2] == 0xffff_ffffu32
        && m_ge.lanes[3] == 0xffff_ffffu32
        && m_ge.lanes[4] == 0u32
        && m_ge.lanes[5] == 0u32
        && m_ge.lanes[6] == 0xffff_ffffu32
        && m_ge.lanes[7] == 0xffff_ffffu32
        && selected.values[0] == 1.0f32
        && selected.values[1] == 2.0f32
        && selected.values[2] == 2.0f32
        && selected.values[3] == 0.0f32
        && selected.values[4] == 5.0f32
        && selected.values[6] == -4.0f32
        && selected.values[7] == 6.0f32;

    let splat_i16: |simd|::Lanes<i16, 8> = |i16x8|::splat(-1234i16);
    let ok_splat_i16: bool8 =
        splat_i16.values[0] == -1234i16
        && splat_i16.values[3] == -1234i16
        && splat_i16.values[7] == -1234i16;

    transition ok_minmax && ok_to_i32 && ok_from_i32 && ok_halves && ok_neg && ok_cmp_select && ok_splat_i16 {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_silent_return_under_each_selection(source);

    for selected in SELECTIONS {
        let scratch = selected_project_source(source, selected);
        let build = scratch.path().join("build.omg");
        let base = fs::read_to_string(&build).unwrap();
        for target in ["linux_x86_64", "linux_arm64", "macos_arm64"] {
            let build_source = base
                .lines()
                .filter(|line| !line.contains("Build::bind(") || line.contains(target))
                .collect::<Vec<_>>()
                .join("\n");
            fs::write(&build, build_source).unwrap();
            let (output, report) = observations::run(
                &scratch,
                &["build", "--every-validator", "--target", target],
                &["build.omg"],
            );
            assert!(
                output.status.success(),
                "{target} build ({selected:?}): {report}"
            );
        }
    }
}

#[test]
fn columnar_lane_operations_agree_in_psi_and_native() {
    let source = include_str!("../../fixtures/simd/positive/columnar_lane_operations/main.omg");
    assert_silent_return_under_each_selection(source);

    if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        let scratch = project_source(source);
        let (output, report) = observations::run(
            &scratch,
            &["build", "--target", "linux_x86_64"],
            &["build.omg"],
        );
        assert!(output.status.success(), "{report}");
        let disassembly = disassemble_linux_x86_64(&scratch.path().join("build/simd_lane_add"));
        assert!(disassembly.contains("vpermd"), "{disassembly}");
    }

    let scratch = project_source(source);
    let build_path = scratch.path().join("build.omg");
    let build_source = fs::read_to_string(&build_path).unwrap();
    let arm_build = build_source
        .lines()
        .filter(|line| !line.contains("Build::bind(") || line.contains("linux_arm64"))
        .collect::<Vec<_>>()
        .join("\n");
    fs::write(build_path, arm_build).unwrap();
    let (output, report) = observations::run(
        &scratch,
        &["build", "--every-validator", "--target", "linux_arm64"],
        &["build.omg"],
    );
    assert!(output.status.success(), "{report}");
}

#[test]
fn portable_i16x16_mul_high_and_vpmaddubsw_match_psi_and_native() {
    let source = r#"
use {hardware}/simd/simd.omg as simd;
use {hardware}/simd/i16x8.omg as i16x8;
use {hardware}/simd/i16x16.omg as i16x16;

public machine main() crashes? Trap {
    // 1. i16x16::mul_high (vpmulhw_i16x16)
    let a16: |simd|::Lanes<i16, 16> = |i16x16|::load(@[
        32767i16, -32768i16, -32768i16, 16384i16,
        20000i16, -12345i16, 1000i16, -1i16,
        32767i16, -32768i16, 12345i16, -16384i16,
        0i16, 1i16, -1i16, 25000i16
    ]);
    let b16: |simd|::Lanes<i16, 16> = |i16x16|::load(@[
        32767i16, -32768i16, 32767i16, 16384i16,
        22970i16, 11277i16, -1000i16, 1i16,
        -32768i16, 16384i16, 12345i16, -16384i16,
        32767i16, -1i16, -1i16, 25000i16
    ]);
    let hi16: |simd|::Lanes<i16, 16> = |i16x16|::mul_high(@a16, @b16);

    let ok_hi16: bool8 =
        hi16.values[0] == 16383i16
        && hi16.values[1] == 16384i16
        && hi16.values[2] == -16384i16
        && hi16.values[3] == 4096i16
        && hi16.values[4] == 7009i16
        && hi16.values[5] == -2125i16
        && hi16.values[6] == -16i16
        && hi16.values[7] == -1i16
        && hi16.values[8] == -16384i16
        && hi16.values[9] == -8192i16
        && hi16.values[10] == 2325i16
        && hi16.values[11] == 4096i16
        && hi16.values[12] == 0i16
        && hi16.values[13] == -1i16
        && hi16.values[14] == 0i16
        && hi16.values[15] == 9536i16;

    // 2. i16x8::mul_add_u8_i8_saturating (vpmaddubsw)
    // Includes signed 16-bit saturation boundaries:
    //   255*(-128) + 255*(-128) = -65280 -> -32768
    //   255*127 + 255*127 = 64770 -> 32767
    let u16: |simd|::Lanes<u8, 16> = |simd|::Lanes { values: [
        255u8, 255u8, 255u8, 255u8,
        255u8, 255u8, 100u8, 50u8,
        0u8, 200u8, 128u8, 128u8,
        10u8, 20u8, 255u8, 1u8
    ] };
    let s16: |simd|::Lanes<i8, 16> = |simd|::Lanes { values: [
        -128i8, -128i8, 127i8, 127i8,
        -128i8, 127i8, 3i8, -4i8,
        -128i8, 10i8, -128i8, 127i8,
        5i8, 6i8, -128i8, -128i8
    ] };
    let madd8: |simd|::Lanes<i16, 8> = |i16x8|::mul_add_u8_i8_saturating(@u16, @s16);

    let ok_madd8: bool8 =
        madd8.values[0] == -32768i16
        && madd8.values[1] == 32767i16
        && madd8.values[2] == -255i16
        && madd8.values[3] == 100i16
        && madd8.values[4] == 2000i16
        && madd8.values[5] == -128i16
        && madd8.values[6] == 170i16
        && madd8.values[7] == -32768i16;

    // 3. i16x16::mul_add_u8_i8_saturating (vpmaddubsw_i16x16)
    let u32v: |simd|::Lanes<u8, 32> = |simd|::Lanes { values: [
        255u8, 255u8, 255u8, 255u8, 255u8, 255u8, 100u8, 50u8,
        0u8, 200u8, 128u8, 128u8, 10u8, 20u8, 255u8, 1u8,
        255u8, 255u8, 255u8, 255u8, 250u8, 250u8, 1u8, 2u8,
        200u8, 100u8, 255u8, 0u8, 0u8, 0u8, 127u8, 127u8
    ] };
    let s32v: |simd|::Lanes<i8, 32> = |simd|::Lanes { values: [
        -128i8, -128i8, 127i8, 127i8, -128i8, 127i8, 3i8, -4i8,
        -128i8, 10i8, -128i8, 127i8, 5i8, 6i8, -128i8, -128i8,
        127i8, 127i8, -128i8, -128i8, -100i8, -100i8, 10i8, 20i8,
        100i8, 100i8, -128i8, 127i8, 127i8, -128i8, 127i8, 127i8
    ] };
    let madd16: |simd|::Lanes<i16, 16> = |i16x16|::mul_add_u8_i8_saturating(@u32v, @s32v);

    let ok_madd16: bool8 =
        madd16.values[0] == -32768i16
        && madd16.values[1] == 32767i16
        && madd16.values[2] == -255i16
        && madd16.values[3] == 100i16
        && madd16.values[4] == 2000i16
        && madd16.values[5] == -128i16
        && madd16.values[6] == 170i16
        && madd16.values[7] == -32768i16
        && madd16.values[8] == 32767i16
        && madd16.values[9] == -32768i16
        && madd16.values[10] == -32768i16
        && madd16.values[11] == 50i16
        && madd16.values[12] == 30000i16
        && madd16.values[13] == -32640i16
        && madd16.values[14] == 0i16
        && madd16.values[15] == 32258i16;

    transition ok_hi16 && ok_madd8 && ok_madd16 {
        true -> {},
        false -> { crash Trap; }
    }
}
"#;
    assert_silent_return_under_each_selection(source);

    if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        let scratch = project_source(source);
        let (output, report) = observations::run(
            &scratch,
            &["build", "--target", "linux_x86_64"],
            &["build.omg"],
        );
        assert!(output.status.success(), "{report}");
        let disassembly = disassemble_linux_x86_64(&scratch.path().join("build/simd_lane_add"));
        assert!(disassembly.contains("vpmulhw"), "{disassembly}");
        assert!(disassembly.contains("vpmaddubsw"), "{disassembly}");
    }

    let scratch = project_source(source);
    let build_path = scratch.path().join("build.omg");
    let build_source = fs::read_to_string(&build_path).unwrap();
    let arm_build = build_source
        .lines()
        .filter(|line| !line.contains("Build::bind(") || line.contains("linux_arm64"))
        .collect::<Vec<_>>()
        .join("\n");
    fs::write(build_path, arm_build).unwrap();
    let (output, report) = observations::run(
        &scratch,
        &["build", "--every-validator", "--target", "linux_arm64"],
        &["build.omg"],
    );
    assert!(output.status.success(), "{report}");
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn tagged_atomic_u128_matches_psi_and_emits_cmpxchg16b() {
    let source = include_str!("../../fixtures/synchronization/positive/atomic_u128/main.omg");
    let scratch = project_source(source);
    let build_path = scratch.path().join("build.omg");
    let build = fs::read_to_string(&build_path).unwrap().replacen(
        "    Build::bind(",
        "    builder.x86_deployment_features = X86DeploymentFeatures::CompareExchange16Bytes;\n    _ = builder.tests.group::<|app|::WideCompareExchangeChecks::compare>();\n    Build::bind(",
        1,
    );
    fs::write(build_path, build).unwrap();
    let (emitted, report) = observations::run(
        &scratch,
        &["build", "--compare-tests", "--target", "linux_x86_64"],
        &["build.omg"],
    );
    assert!(emitted.status.success(), "{report}");
    let disassembly = disassemble_linux_x86_64(&scratch.path().join("build/simd_lane_add"));
    assert!(disassembly.contains("lock cmpxchg16b"), "{disassembly}");
}

#[test]
fn portable_u8x32_align_right_and_i16x16_permute2x128_match_psi_and_native() {
    let source = r#"
use {hardware}/simd/simd.omg as simd;
use {hardware}/simd/u8x32.omg as u8x32;
use {hardware}/simd/i16x8.omg as i16x8;
use {hardware}/simd/i16x16.omg as i16x16;
use {hardware}/simd/i32x4.omg as i32x4;
use {hardware}/simd/i32x8.omg as i32x8;

public machine main() crashes? Trap {
    // 1. u8x32::align_right_const (vpalignr_u8x32)
    let low_u8: |simd|::Lanes<u8, 32> = |u8x32|::load(@[
        0u8, 1u8, 2u8, 3u8, 4u8, 5u8, 6u8, 7u8,
        8u8, 9u8, 10u8, 11u8, 12u8, 13u8, 14u8, 15u8,
        100u8, 101u8, 102u8, 103u8, 104u8, 105u8, 106u8, 107u8,
        108u8, 109u8, 110u8, 111u8, 112u8, 113u8, 114u8, 115u8
    ]);
    let high_u8: |simd|::Lanes<u8, 32> = |u8x32|::load(@[
        20u8, 21u8, 22u8, 23u8, 24u8, 25u8, 26u8, 27u8,
        28u8, 29u8, 30u8, 31u8, 32u8, 33u8, 34u8, 35u8,
        200u8, 201u8, 202u8, 203u8, 204u8, 205u8, 206u8, 207u8,
        208u8, 209u8, 210u8, 211u8, 212u8, 213u8, 214u8, 215u8
    ]);
    let al0: |simd|::Lanes<u8, 32> = |u8x32|::align_right_const::<0u64>(@high_u8, @low_u8);
    let al5: |simd|::Lanes<u8, 32> = |u8x32|::align_right_const::<5u64>(@high_u8, @low_u8);
    let al15: |simd|::Lanes<u8, 32> = |u8x32|::align_right_const::<15u64>(@high_u8, @low_u8);

    let ok_al0: bool8 =
        al0.values[0] == 0u8 && al0.values[15] == 15u8
        && al0.values[16] == 100u8 && al0.values[31] == 115u8;
    let ok_al5: bool8 =
        al5.values[0] == 5u8 && al5.values[10] == 15u8
        && al5.values[11] == 20u8 && al5.values[15] == 24u8
        && al5.values[16] == 105u8 && al5.values[26] == 115u8
        && al5.values[27] == 200u8 && al5.values[31] == 204u8;
    let ok_al15: bool8 =
        al15.values[0] == 15u8 && al15.values[1] == 20u8 && al15.values[15] == 34u8
        && al15.values[16] == 115u8 && al15.values[17] == 200u8 && al15.values[31] == 214u8;

    // 2. i16x16::permute2x128 (vperm2i128_i16x16)
    let left_i16: |simd|::Lanes<i16, 16> = |i16x16|::load(@[
        -100i16, -101i16, -102i16, -103i16, -104i16, -105i16, -106i16, -107i16,
        1000i16, 1001i16, 1002i16, 1003i16, 1004i16, 1005i16, 1006i16, 1007i16
    ]);
    let right_i16: |simd|::Lanes<i16, 16> = |i16x16|::load(@[
        2000i16, 2001i16, 2002i16, 2003i16, 2004i16, 2005i16, 2006i16, 2007i16,
        -3000i16, -3001i16, -3002i16, -3003i16, -3004i16, -3005i16, -3006i16, -3007i16
    ]);
    let p20: |simd|::Lanes<i16, 16> = |i16x16|::permute2x128::<0x20u64>(@left_i16, @right_i16);
    let p31: |simd|::Lanes<i16, 16> = |i16x16|::permute2x128::<0x31u64>(@left_i16, @right_i16);
    let p03: |simd|::Lanes<i16, 16> = |i16x16|::permute2x128::<0x03u64>(@left_i16, @right_i16);
    let p81: |simd|::Lanes<i16, 16> = |i16x16|::permute2x128::<0x81u64>(@left_i16, @right_i16);
    let p28: |simd|::Lanes<i16, 16> = |i16x16|::permute2x128::<0x28u64>(@left_i16, @right_i16);
    let p88: |simd|::Lanes<i16, 16> = |i16x16|::permute2x128::<0x88u64>(@left_i16, @right_i16);

    let ok_perm: bool8 =
        p20.values[0] == -100i16 && p20.values[7] == -107i16
        && p20.values[8] == 2000i16 && p20.values[15] == 2007i16
        && p31.values[0] == 1000i16 && p31.values[7] == 1007i16
        && p31.values[8] == -3000i16 && p31.values[15] == -3007i16
        && p03.values[0] == -3000i16 && p03.values[7] == -3007i16
        && p03.values[8] == -100i16 && p03.values[15] == -107i16
        && p81.values[0] == 1000i16 && p81.values[7] == 1007i16
        && p81.values[8] == 0i16 && p81.values[15] == 0i16
        && p28.values[0] == 0i16 && p28.values[7] == 0i16
        && p28.values[8] == 2000i16 && p28.values[15] == 2007i16
        && p88.values[0] == 0i16 && p88.values[7] == 0i16
        && p88.values[8] == 0i16 && p88.values[15] == 0i16;

    // 3. u8x32::saturating_add (vpaddusb_u8x32), saturating_sub (vpsubusb_u8x32),
    //    and from_halves (vinserti128_u8x32 reg-to-reg).
    let sat_add: |simd|::Lanes<u8, 32> = |u8x32|::saturating_add(@low_u8, @high_u8);
    let sat_sub: |simd|::Lanes<u8, 32> = |u8x32|::saturating_sub(@low_u8, @high_u8);
    let lo_half: |simd|::Lanes<u8, 16> = |u8x32|::low(@low_u8);
    let hi_half: |simd|::Lanes<u8, 16> = |u8x32|::high(@high_u8);
    let joined: |simd|::Lanes<u8, 32> = |u8x32|::from_halves(@lo_half, @hi_half);
    let ok_u8x32_sat_and_halves: bool8 =
        sat_add.values[0] == 20u8
        && sat_add.values[15] == 50u8
        && sat_add.values[16] == 255u8
        && sat_add.values[31] == 255u8
        && sat_sub.values[0] == 0u8
        && sat_sub.values[15] == 0u8
        && sat_sub.values[16] == 0u8
        && sat_sub.values[31] == 0u8
        && |u8x32|::saturating_sub(@high_u8, @low_u8).values[0] == 20u8
        && |u8x32|::saturating_sub(@high_u8, @low_u8).values[16] == 100u8
        && joined.values[0] == 0u8
        && joined.values[15] == 15u8
        && joined.values[16] == 200u8
        && joined.values[31] == 215u8;

    // 4. i32x8::from_halves (vinserti128_i32x8 reg-to-reg) and
    //    mul_high_round_scale (both safe constant != -32768 and -32768*-32768 clamp).
    let lo_i32: |simd|::Lanes<i32, 4> = |i32x4|::load(@[10i32, -20i32, 30i32, -40i32]);
    let hi_i32: |simd|::Lanes<i32, 4> = |i32x4|::load(@[50i32, -60i32, 70i32, -80i32]);
    let joined_i32: |simd|::Lanes<i32, 8> = |i32x8|::from_halves(@lo_i32, @hi_i32);
    let q15_const8: |simd|::Lanes<i16, 8> = |i16x8|::splat(16384i16);
    let q15_in8: |simd|::Lanes<i16, 8> = |i16x8|::load(@[
        -32768i16, 1000i16, -1000i16, 32767i16, 0i16, 2i16, -2i16, 4096i16
    ]);
    let q15_safe8: |simd|::Lanes<i16, 8> = |i16x8|::mul_high_round_scale(@q15_in8, @q15_const8);
    let q15_min8: |simd|::Lanes<i16, 8> = |i16x8|::splat(-32768i16);
    let q15_ovf8: |simd|::Lanes<i16, 8> = |i16x8|::mul_high_round_scale(@q15_min8, @q15_min8);
    let q15_in16: |simd|::Lanes<i16, 16> = |i16x16|::from_halves(@q15_in8, @q15_min8);
    let q15_const16: |simd|::Lanes<i16, 16> = |i16x16|::from_halves(@q15_const8, @q15_const8);
    let q15_safe16: |simd|::Lanes<i16, 16> = |i16x16|::mul_high_round_scale(@q15_in16, @q15_const16);
    let q15_min16: |simd|::Lanes<i16, 16> = |i16x16|::from_halves(@q15_min8, @q15_min8);
    let q15_ovf16: |simd|::Lanes<i16, 16> = |i16x16|::mul_high_round_scale(@q15_min16, @q15_min16);
    let ok_i32_and_q15: bool8 =
        joined_i32.values[0] == 10i32
        && joined_i32.values[3] == -40i32
        && joined_i32.values[4] == 50i32
        && joined_i32.values[7] == -80i32
        && q15_safe8.values[0] == -16384i16
        && q15_safe8.values[1] == 500i16
        && q15_safe8.values[2] == -500i16
        && q15_ovf8.values[0] == 32767i16
        && q15_ovf8.values[7] == 32767i16
        && q15_safe16.values[0] == -16384i16
        && q15_safe16.values[1] == 500i16
        && q15_safe16.values[8] == -16384i16
        && q15_ovf16.values[0] == 32767i16
        && q15_ovf16.values[15] == 32767i16;

    transition ok_al0 && ok_al5 && ok_al15 && ok_perm && ok_u8x32_sat_and_halves && ok_i32_and_q15 {
        true -> {},
        false -> { crash Trap; }
    }
}
"#;
    assert_silent_return_under_each_selection(source);

    if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        let scratch = project_source(source);
        let (output, report) = observations::run(
            &scratch,
            &["build", "--target", "linux_x86_64"],
            &["build.omg"],
        );
        assert!(output.status.success(), "{report}");
        let disassembly = disassemble_linux_x86_64(&scratch.path().join("build/simd_lane_add"));
        assert!(disassembly.contains("vpalignr"), "{disassembly}");
        assert!(disassembly.contains("vperm2i128"), "{disassembly}");
    }

    let scratch = project_source(source);
    let build_path = scratch.path().join("build.omg");
    let build_source = fs::read_to_string(&build_path).unwrap();
    let arm_build = build_source
        .lines()
        .filter(|line| !line.contains("Build::bind(") || line.contains("linux_arm64"))
        .collect::<Vec<_>>()
        .join("\n");
    fs::write(build_path, arm_build).unwrap();
    let (output, report) = observations::run(
        &scratch,
        &["build", "--every-validator", "--target", "linux_arm64"],
        &["build.omg"],
    );
    assert!(output.status.success(), "{report}");
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn runtime_feature_listing(source: &str, selected: &[&str]) -> String {
    let scratch = selected_project_source(source, selected);
    let build_path = scratch.path().join("build.omg");
    let (output, report) = observations::run(
        &scratch,
        &["build", "--target", "linux_x86_64"],
        &["build.omg"],
    );
    assert!(output.status.success(), "{report}");
    let listing = disassemble_linux_x86_64(&scratch.path().join("build/simd_lane_add"));
    let build = fs::read_to_string(&build_path).unwrap().replacen(
        "    Build::bind(",
        "    _ = builder.tests.group::<|app|::SimdChecks::compare>();\n    Build::bind(",
        1,
    );
    fs::write(build_path, build).unwrap();
    let (output, report) = observations::run(
        &scratch,
        &["build", "--target", "linux_x86_64", "--compare-tests"],
        &["build.omg"],
    );
    assert!(
        output.status.success() && report.contains("native/Psi comparison agrees"),
        "{report}"
    );
    listing
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn runtime_feature_shift_and_byte_loops_match_psi() {
    let source = include_str!("../../fixtures/cpu_features/positive/shift_and_bytes/main.omg");
    // A second call from the false edge invalidates the callee entry proof.
    let mixed = source
        .replacen("false -> {}", "false -> shift(3u64, 5u64)", 1)
        .replacen("false -> {}", "false -> bytes()", 1);
    let unguarded = source
        .replace("    check_shift();", "    shift(3u64, 5u64);")
        .replace("    check_bytes();", "    bytes();");
    for (input, guarded) in [
        (source, true),
        (mixed.as_str(), false),
        (unguarded.as_str(), false),
    ] {
        let listing = runtime_feature_listing(input, &["SelectedPackedVectorPromotion"]);
        for (mnemonic, operand) in [
            ("shlx", ""),
            ("vmovdqu", "ymm0,YMMWORD"),
            ("vpxor", "xmm0,xmm0,xmm0"),
        ] {
            assert_eq!(
                listing
                    .lines()
                    .any(|line| line.contains(mnemonic) && line.contains(operand)),
                guarded,
                "{mnemonic}: {listing}"
            );
        }
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn runtime_feature_wide_float_and_dot_match_psi() {
    let source = include_str!("../../fixtures/simd/positive/wide_fp32_and_byte_dot/main.omg");
    // The first operations are in the probe successor itself. The accumulator
    // loops below them are separate recursive callees with guarded entries.
    let (prefix, body) = source.split_once("    let accumulator:").unwrap();
    let (operations, suffix) = body.split_once("    transition correct").unwrap();
    for (feature, wide_float, wide_dot) in [
        ("Avx2", false, false),
        ("Avx512f", true, false),
        ("Avx512bw", true, false),
        ("Avx512Vnni", true, true),
    ] {
        let guarded = format!(
            r#"use {{omega}}/language/core/hardware/x86_64.omg as x86;
{prefix}
    let passed: bool8 = match |x86|::cpu_supports(|x86|::Feature::{feature}) {{
        true -> {{
            let accumulator:{operations}
            correct
        }},
        false -> true
    }};
    transition passed{suffix}"#
        );
        let listing = runtime_feature_listing(&guarded, &[]);
        for (mnemonic, expected) in [
            ("vaddps", wide_float),
            ("vmulps", wide_float),
            ("vfmadd231ps", wide_float),
            ("vpdpbusd", wide_dot),
        ] {
            assert_eq!(
                listing
                    .lines()
                    .any(|line| line.contains(mnemonic) && line.contains("zmm")),
                expected,
                "{feature}: {mnemonic}"
            );
        }
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn wide_fp32_and_byte_dot_follow_deployment_and_match_psi() {
    let source = include_str!("../../fixtures/simd/positive/wide_fp32_and_byte_dot/main.omg");
    for (deployment, wide_float, wide_dot, available) in [
        (
            "Baseline",
            false,
            false,
            std::is_x86_feature_detected!("avx2") && std::is_x86_feature_detected!("fma"),
        ),
        (
            "Avx512F",
            true,
            false,
            std::is_x86_feature_detected!("avx512f") && std::is_x86_feature_detected!("avx2"),
        ),
        (
            "Avx512Vnni",
            true,
            true,
            std::is_x86_feature_detected!("avx512f")
                && std::is_x86_feature_detected!("avx512vnni")
                && std::is_x86_feature_detected!("avx512vl"),
        ),
    ] {
        let scratch = project_source(source);
        let build_path = scratch.path().join("build.omg");
        let build = fs::read_to_string(&build_path).unwrap().replacen(
            "    Build::bind(",
            &format!("    builder.x86_deployment_features = X86DeploymentFeatures::{deployment};\n    Build::bind("),
            1,
        );
        fs::write(&build_path, &build).unwrap();
        let (output, report) = observations::run(
            &scratch,
            &["build", "--target", "linux_x86_64"],
            &["build.omg"],
        );
        assert!(output.status.success(), "{deployment}: {report}");
        let disassembly = disassemble_linux_x86_64(&scratch.path().join("build/simd_lane_add"));
        for (mnemonic, expected) in [
            ("vmovups", wide_float),
            ("vaddps", wide_float),
            ("vmulps", wide_float),
            ("vfmadd231ps", wide_float),
            ("vpdpbusd", wide_dot),
        ] {
            let emitted = disassembly
                .lines()
                .any(|line| line.contains(mnemonic) && line.contains("zmm"));
            assert_eq!(emitted, expected, "{deployment}: {mnemonic}");
        }
        if wide_float {
            assert_resident_accumulators(&disassembly, "vfmadd231ps", 4);
        }
        if wide_dot {
            assert_resident_accumulators(&disassembly, "vpdpbusd", 2);
        }
        if available {
            let execution = std::process::Command::new(scratch.path().join("build/simd_lane_add"))
                .stdin(std::process::Stdio::null())
                .output()
                .unwrap();
            assert!(
                execution.status.success()
                    && execution.stdout.is_empty()
                    && execution.stderr.is_empty(),
                "{deployment}: {execution:?}"
            );
            let comparison_build = build.replacen(
                "    Build::bind(",
                "    _ = builder.tests.group::<|app|::SimdChecks::compare>();\n    Build::bind(",
                1,
            );
            fs::write(&build_path, comparison_build).unwrap();
            let (output, report) = observations::run(
                &scratch,
                &["build", "--target", "linux_x86_64", "--compare-tests"],
                &["build.omg"],
            );
            assert!(
                output.status.success() && report.contains("native/Psi comparison agrees"),
                "{deployment}: {report}"
            );
        }
        if wide_dot {
            fs::write(&build_path, &build).unwrap();
            let (output, report) = observations::run(
                &scratch,
                &["build", "--target", "windows_x86_64"],
                &["build.omg"],
            );
            assert!(output.status.success(), "{report}");
            let listing = std::process::Command::new("objdump")
                .args(["-d", "-M", "intel"])
                .arg(scratch.path().join("build/simd_lane_add.exe"))
                .output()
                .unwrap();
            assert!(listing.status.success(), "{listing:?}");
            let disassembly = String::from_utf8(listing.stdout).unwrap();
            assert!(disassembly.contains("pei-x86-64"), "{disassembly}");
            assert_resident_accumulators(&disassembly, "vfmadd231ps", 4);
            assert_resident_accumulators(&disassembly, "vpdpbusd", 2);
            for mnemonic in ["vmovups", "vaddps", "vmulps", "vfmadd231ps", "vpdpbusd"] {
                assert!(
                    disassembly
                        .lines()
                        .any(|line| line.contains(mnemonic) && line.contains("zmm")),
                    "Windows image missing {mnemonic}"
                );
            }
        }
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn assert_resident_accumulators(disassembly: &str, mnemonic: &str, expected: usize) {
    let instructions: Vec<_> = disassembly
        .lines()
        .filter_map(|line| {
            let (address, encoded) = line.split_once(':')?;
            let address = u64::from_str_radix(address.trim(), 16).ok()?;
            let assembly = encoded.split('\t').nth(2)?.trim();
            Some((address, assembly))
        })
        .collect();
    for (index, &(address, assembly)) in instructions.iter().enumerate() {
        let mut fields = assembly.split_whitespace();
        if !fields.next().is_some_and(|opcode| opcode.starts_with('j')) {
            continue;
        }
        let Some(target) = fields
            .next()
            .and_then(|operand| u64::from_str_radix(operand.trim_start_matches("0x"), 16).ok())
        else {
            continue;
        };
        if target >= address {
            continue;
        }
        let Ok(start) =
            instructions[..index].binary_search_by_key(&target, |&(location, _)| location)
        else {
            continue;
        };
        let body = &instructions[start..=index];
        let mut destinations = Vec::new();
        for &(_, instruction) in body {
            if let Some(operands) = instruction.strip_prefix(mnemonic)
                && operands.trim().starts_with("zmm")
            {
                let registers: Vec<_> = operands.trim().split(',').collect();
                assert_eq!(registers.len(), 3, "{instruction}");
                assert!(
                    registers.iter().all(|register| register.starts_with("zmm")),
                    "{instruction}"
                );
                destinations.push(registers[0]);
            }
        }
        if destinations.len() != expected {
            continue;
        }
        destinations.sort_unstable();
        destinations.dedup();
        assert_eq!(destinations.len(), expected, "{body:#?}");
        assert!(
            body.iter()
                .all(|&(_, instruction)| !instruction.contains("rsp")
                    && !instruction.starts_with("vmovups ZMMWORD")),
            "{body:#?}"
        );
        return;
    }
    panic!("missing loop with {expected} {mnemonic} accumulators\n{disassembly}");
}

#[test]
fn packed_avx2_narrow_pair_low_high_inlined_and_promoted() {
    let source = r#"
use {omega}/language/core/hardware/x86_64.omg as x86;
use {hardware}/simd/simd.omg;
use {hardware}/simd/i16x16.omg;
use {hardware}/simd/i32x8.omg;
use {hardware}/simd/u8x16.omg;
use {hardware}/simd/u8x32.omg;

machine round16_low(h: @|simd|::Lanes<i16, 16>) -> |simd|::Lanes<u8, 16>
    crashes? Trap !|x86|::cpu_supports(|x86|::Feature::Avx2)
{
    let pk32: |simd|::Lanes<u8, 32> = |i16x16|::narrow_pair_u8x32_saturating(h, h);
    |u8x32|::low(@pk32)
}

machine round16_high(h: @|simd|::Lanes<i16, 16>) -> |simd|::Lanes<u8, 16>
    crashes? Trap !|x86|::cpu_supports(|x86|::Feature::Avx2)
{
    let pk32: |simd|::Lanes<u8, 32> = |i16x16|::narrow_pair_u8x32_saturating(h, h);
    |u8x32|::high(@pk32)
}

machine round16_u64_sum(h: @|simd|::Lanes<i16, 16>) -> u64
    crashes? Trap !|x86|::cpu_supports(|x86|::Feature::Avx2)
{
    let pk32: |simd|::Lanes<u8, 32> = |i16x16|::narrow_pair_u8x32_saturating(h, h);
    let out16: |simd|::Lanes<u8, 16> = |u8x32|::low(@pk32);
    |u8x16|::low_u64(@out16) ^ |u8x16|::high_u64(@out16)
}

public machine main()
    crashes? Trap
{
    let v: |simd|::Lanes<i16, 16> = |i16x16|::splat(42i16);
    let lo8: |simd|::Lanes<u8, 16> = round16_low(@v);
    let hi8: |simd|::Lanes<u8, 16> = round16_high(@v);
    let sum64: u64 = round16_u64_sum(@v);
    let lo16: |simd|::Lanes<i16, 8> = |i16x16|::low(@v);
    let hi16: |simd|::Lanes<i16, 8> = |i16x16|::high(@v);
    let v32: |simd|::Lanes<i32, 8> = |i32x8|::splat(99i32);
    let lo32: |simd|::Lanes<i32, 4> = |i32x8|::low(@v32);
    let hi32: |simd|::Lanes<i32, 4> = |i32x8|::high(@v32);
    let ok: bool8 =
        lo8.values[0] == 42u8 && lo8.values[15] == 42u8
        && hi8.values[0] == 42u8 && hi8.values[15] == 42u8
        && sum64 == 0u64
        && lo16.values[0] == 42i16 && hi16.values[7] == 42i16
        && lo32.values[0] == 99i32 && hi32.values[3] == 99i32;
    transition ok {
        true -> done(),
        false -> wrong(),
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    let scratch = selected_project_source(
        source,
        &[
            "UnsignedPowerOfTwoRemainderMask",
            "SelectedAcyclicCallInlining",
            "SelectedPackedVectorPromotion",
        ],
    );
    let output_directory = scratch.path().join("out-linux_x86_64");
    let (output, report) = observations::run(
        &scratch,
        &[
            "build",
            "--every-validator",
            "--target",
            "linux_x86_64",
            "--build-dir",
            output_directory.to_str().unwrap(),
        ],
        &["build.omg"],
    );
    assert!(
        output.status.success(),
        "linux_x86_64 build failed: {report}"
    );
}

fn standard_integer_project() -> TemporaryDirectory {
    observations::project::stage(
        "standard-integer",
        &[
            (
                "build.omg",
                include_str!("../../fixtures/simd/positive/standard_integer/build.omg"),
            ),
            (
                "main.omg",
                include_str!("../../fixtures/simd/positive/standard_integer/main.omg"),
            ),
        ],
    )
}

#[test]
fn standard_integer_widths_return_silently_in_psi_and_native() {
    #[cfg(target_arch = "x86_64")]
    if !std::is_x86_feature_detected!("avx2") {
        return;
    }
    observations::assert_silent_return(standard_integer_project, &["build.omg"]);
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn standard_integer_widths_follow_the_deployment_guarantee() {
    for (profile, narrow_register, qword_register) in [
        ("", "ymm", "ymm"),
        ("foundation", "ymm", "zmm"),
        ("avx512", "zmm", "zmm"),
    ] {
        let scratch = standard_integer_project();
        let mut build = vec![
            "build",
            "--offline",
            "--every-validator",
            "--build-dir",
            "images",
        ];
        if !profile.is_empty() {
            build.extend(["--profile", profile]);
        }
        build.extend(["--target", "linux_x86_64", "--target", "linux_arm64"]);
        let (output, report) = observations::run(&scratch, &build, &["build.omg"]);
        assert!(output.status.success(), "{report}");
        let assembly =
            disassemble_linux_x86_64(&scratch.path().join("images/linux_x86_64/standard_integer"));
        for mnemonic in [
            "vpaddsb", "vpsubsb", "vpminsb", "vpmaxsb", "vpaddusw", "vpsubusw", "vpminuw",
            "vpmaxuw", "vpaddq", "vpsubq", "vpcmpeqq", "vpcmpgtq",
        ] {
            let register = match mnemonic {
                "vpaddq" | "vpsubq" => qword_register,
                "vpcmpeqq" | "vpcmpgtq" => "ymm",
                _ => narrow_register,
            };
            assert!(
                assembly
                    .lines()
                    .any(|line| line.contains(mnemonic) && line.contains(register)),
                "missing {mnemonic} {register}"
            );
        }
        if profile.is_empty() {
            assert!(!assembly.contains("zmm"));
        }
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn first_class_ssa_hot_loops_have_zero_frame_and_zero_stack_spills() {
    let source = r#"
use {omega}/language/core/hardware/x86_64.omg as x86;
use {omega}/language/core/numeric/integer.omg as integer;
use {hardware}/simd/simd.omg as simd;
use {hardware}/simd/u8x16.omg as u8x16;
use {hardware}/simd/u8x32.omg as u8x32;

public trait RatchetChecks {
    machine compare()
        crashes? Trap;
}

machine u8x32_avx2_nibble_loop(
    input: @[u8],
    pos: u64,
    limit: u64,
    mask_0f: @|simd|::Lanes<u8, 32>,
    lut_lo: @|simd|::Lanes<u8, 32>,
    lut_hi: @|simd|::Lanes<u8, 32>,
    acc: u64
) -> u64
    requires input.length >= 32u64 && limit == input.length - 32u64 && pos <= input.length
    requires |x86|::cpu_supports(|x86|::Feature::Avx2)
    terminates by input.length - pos
{
    transition pos <= limit {
        false -> (acc),
        true -> u8x32_avx2_nibble_loop_advance(input, pos, limit, mask_0f, lut_lo, lut_hi, acc)
    }

    machine u8x32_avx2_nibble_loop_advance(input: @[u8], pos: u64, limit: u64, mask_0f: @|simd|::Lanes<u8, 32>, lut_lo: @|simd|::Lanes<u8, 32>, lut_hi: @|simd|::Lanes<u8, 32>, acc: u64) -> u64
    requires input.length >= 32u64 && limit == input.length - 32u64 && pos <= input.length
    requires |x86|::cpu_supports(|x86|::Feature::Avx2)
    terminates by input.length - pos
        requires pos <= limit {
            let chunk: |simd|::Lanes<u8, 32> = |u8x32|::from_slice(input, pos);
            let lo: |simd|::Lanes<u8, 32> = |u8x32|::bit_and(@chunk, mask_0f);
            let hi_raw: |simd|::Lanes<u8, 32> = |u8x32|::shift_right_words::<4u64>(@chunk);
            let hi: |simd|::Lanes<u8, 32> = |u8x32|::bit_and(@hi_raw, mask_0f);
            let cls_lo: |simd|::Lanes<u8, 32> = |u8x32|::shuffle_bytes(lut_lo, @lo);
            let cls_hi: |simd|::Lanes<u8, 32> = |u8x32|::shuffle_bytes(lut_hi, @hi);
            let hit: |simd|::Lanes<u8, 32> = |u8x32|::bit_and(@cls_lo, @cls_hi);
            let bits: u32 = |u8x32|::to_bitmask(@hit);
            let count: u64 = |integer|::count_ones_u64(bits as u64);
            u8x32_avx2_nibble_loop(input, pos + 32u64, limit, mask_0f, lut_lo, lut_hi, acc +% count)
        }
}

machine u8x16_sse_acc_loop(
    input: @[u8],
    pos: u64,
    limit: u64,
    key: @|simd|::Lanes<u8, 16>,
    acc: |simd|::Lanes<u8, 16>
) -> u64
    requires input.length >= 16u64 && limit == input.length - 16u64 && pos <= input.length
    terminates by input.length - pos
{
    transition pos <= limit {
        false -> (|u8x16|::low_u64(@acc)),
        true -> u8x16_sse_acc_loop_advance(input, pos, limit, key, acc)
    }

    machine u8x16_sse_acc_loop_advance(input: @[u8], pos: u64, limit: u64, key: @|simd|::Lanes<u8, 16>, acc: |simd|::Lanes<u8, 16>) -> u64
    requires input.length >= 16u64 && limit == input.length - 16u64 && pos <= input.length
    terminates by input.length - pos
        requires pos <= limit {
            let chunk: |simd|::Lanes<u8, 16> = |u8x16|::from_slice(input, pos);
            let mixed: |simd|::Lanes<u8, 16> = |u8x16|::bit_xor(@chunk, key);
            let next_acc: |simd|::Lanes<u8, 16> = |u8x16|::wrapping_add(@acc, @mixed);
            u8x16_sse_acc_loop(input, pos + 16u64, limit, key, next_acc)
        }
}

machine f64_hot_loop(
    remaining: u64,
    x: f64,
    scale: f64,
    acc: f64
) -> f64
    terminates by remaining
{
    transition remaining == 0u64 {
        true -> (acc),
        false -> f64_hot_loop(remaining - 1u64, x + 0.25f64, scale, acc * scale + x)
    }
}

public machine main()
    satisfies RatchetChecks::compare
    crashes? Trap
{
    let data: [u8; 64] = [
        0x80u8, 0x01u8, 0x82u8, 0x03u8, 0x84u8, 0x05u8, 0x86u8, 0x07u8,
        0x88u8, 0x09u8, 0x8Au8, 0x0Bu8, 0x8Cu8, 0x0Du8, 0x8Eu8, 0x0Fu8,
        0x90u8, 0x11u8, 0x92u8, 0x13u8, 0x94u8, 0x15u8, 0x96u8, 0x17u8,
        0x98u8, 0x19u8, 0x9Au8, 0x1Bu8, 0x9Cu8, 0x1Du8, 0x9Eu8, 0x1Fu8,
        0xA0u8, 0x21u8, 0xA2u8, 0x23u8, 0xA4u8, 0x25u8, 0xA6u8, 0x27u8,
        0xA8u8, 0x29u8, 0xAAu8, 0x2Bu8, 0xACu8, 0x2Du8, 0xAEu8, 0x2Fu8,
        0xB0u8, 0x31u8, 0xB2u8, 0x33u8, 0xB4u8, 0x35u8, 0xB6u8, 0x37u8,
        0xB8u8, 0x39u8, 0xBAu8, 0x3Bu8, 0xBCu8, 0x3Du8, 0xBEu8, 0x3Fu8
    ];
    let mask_0f: |simd|::Lanes<u8, 32> = |u8x32|::splat(0x0Fu8);
    let lut_lo: |simd|::Lanes<u8, 32> = |u8x32|::splat(0x80u8);
    let lut_hi: |simd|::Lanes<u8, 32> = |u8x32|::splat(0xFFu8);
    let c32: u64 = match |x86|::cpu_supports(|x86|::Feature::Avx2) {
        true -> u8x32_avx2_nibble_loop(@data[0..64], 0u64, 32u64, @mask_0f, @lut_lo, @lut_hi, 0u64),
        false -> 64u64
    };
    let key16: |simd|::Lanes<u8, 16> = |u8x16|::splat(0x5Au8);
    let zero16: |simd|::Lanes<u8, 16> = |u8x16|::splat(0u8);
    let c16: u64 = u8x16_sse_acc_loop(@data[0..64], 0u64, 48u64, @key16, zero16);
    let fsum: f64 = f64_hot_loop(8u64, 1.0f64, 1.5f64, 0.0f64);
    let ok: bool8 = c32 == 64u64 && c16 != 0u64 && fsum > 0.0f64;
    transition ok {
        true -> done(),
        false -> wrong()
    }
    machine done() {
    }
    machine wrong()
        crashes Trap
    {
        crash Trap;
    }
}
"#;
    let scratch = project_source(source);
    let build_path = scratch.path().join("build.omg");
    let build = fs::read_to_string(&build_path).unwrap().replacen(
        "    Build::bind(",
        "    builder.x86_deployment_features = X86DeploymentFeatures::Baseline;\n    Build::bind(",
        1,
    );
    // Inspect each loop as its own function. The caller also initializes the
    // input array on the stack. Keep the original policy for the comparison.
    let standalone_loop_build = build.replacen(
        "    Build::bind(",
        "    Optimizations::disable(@mutable builder.optimizations, Optimization::SelectedAcyclicCallInlining);\n    Build::bind(",
        1,
    );
    fs::write(&build_path, standalone_loop_build).unwrap();
    let (output, report) = observations::run(
        &scratch,
        &["build", "--every-validator", "--target", "linux_x86_64"],
        &["build.omg"],
    );
    assert!(output.status.success(), "build failed: {report}");

    let binary = scratch.path().join("build/simd_lane_add");
    let disassembly = disassemble_linux_x86_64(&binary);

    // Split disassembly into individual function bodies using `call <addr>` targets
    // (every standalone loop machine is reached by a direct `call` from `main`).
    let instructions: Vec<(u64, &str, &str)> = disassembly
        .lines()
        .filter_map(|line| {
            let trimmed = line.trim();
            let (hexadecimal_address, rest) = trimmed.split_once(":\t")?;
            let address = u64::from_str_radix(hexadecimal_address.trim(), 16).ok()?;
            let mnemonic = rest.rsplit('\t').next().unwrap_or("").trim();
            Some((address, line, mnemonic))
        })
        .collect();
    let mut function_starts: Vec<u64> = vec![0x1000];
    for &(_, _, mnemonic) in &instructions {
        if let Some(target_hex) = mnemonic
            .strip_prefix("call")
            .map(str::trim)
            .and_then(|call_operand| call_operand.strip_prefix("0x"))
            && let Ok(target) = u64::from_str_radix(target_hex, 16)
        {
            function_starts.push(target);
        }
    }
    function_starts.sort_unstable();
    function_starts.dedup();
    let mut blocks: Vec<Vec<&str>> = Vec::new();
    for (function_index, &start) in function_starts.iter().enumerate() {
        let next_start = function_starts
            .get(function_index + 1)
            .copied()
            .unwrap_or(u64::MAX);
        let mut body: Vec<&str> = Vec::new();
        for &(address, line, mnemonic) in &instructions {
            if address < start {
                continue;
            }
            if address >= next_start {
                break;
            }
            body.push(line);
            if mnemonic == "ret" {
                break;
            }
        }
        if !body.is_empty() {
            blocks.push(body);
        }
    }

    let check_zero_frame_and_spills = |label: &str, predicate: fn(&[&str]) -> bool| {
        let matching: Vec<&Vec<&str>> = blocks
            .iter()
            .filter(|block| predicate(block.as_slice()))
            .collect();
        assert!(
            !matching.is_empty(),
            "expected hot loop function for {label} in disassembly:\n{disassembly}"
        );
        for block in matching {
            let body = block.join("\n");
            let frame_allocation_count = block
                .iter()
                .filter(|line| line.contains("sub") && line.contains("rsp"))
                .count();
            let stack_reference_count = block
                .iter()
                .filter(|line| line.contains("[rsp") || line.contains("[rbp"))
                .count();
            assert_eq!(
                frame_allocation_count, 0,
                "{label}: expected frame_size == 0 (zero `sub rsp`), got:\n{body}"
            );
            assert_eq!(
                stack_reference_count, 0,
                "{label}: expected stack_spills == 0 & vec_stack_ops == 0 (zero `[rsp`/`[rbp`), got:\n{body}"
            );
        }
    };

    // 1. u8x32 AVX2 hot loop (vpmovmskb + ymm + vpshufb)
    check_zero_frame_and_spills("u8x32 AVX2 hot loop", |block| {
        block
            .iter()
            .any(|line| line.contains("vpmovmskb") && line.contains("ymm"))
            && block.iter().any(|line| line.contains("vpshufb"))
    });
    // 2. u8x16 SSE/AVX hot loop (pxor + paddb + xmm)
    check_zero_frame_and_spills("u8x16 hot loop", |block| {
        block
            .iter()
            .any(|line| line.contains("pxor") && line.contains("xmm"))
            && block.iter().any(|line| line.contains("paddb"))
    });
    // 3. f64 hot loop (mulsd + addsd)
    check_zero_frame_and_spills("f64 hot loop", |block| {
        block.iter().any(|line| line.contains("mulsd"))
            && block.iter().any(|line| line.contains("addsd"))
    });

    if std::is_x86_feature_detected!("avx2") && std::is_x86_feature_detected!("popcnt") {
        let execution = std::process::Command::new(&binary)
            .stdin(std::process::Stdio::null())
            .output()
            .unwrap();
        assert!(
            execution.status.success()
                && execution.stdout.is_empty()
                && execution.stderr.is_empty(),
            "native run failed: {execution:?}"
        );
        let comparison_build = build.replacen(
            "    Build::bind(",
            "    _ = builder.tests.group::<|app|::RatchetChecks::compare>();\n    Build::bind(",
            1,
        );
        fs::write(&build_path, comparison_build).unwrap();
        let (output, report) = observations::run(
            &scratch,
            &["build", "--target", "linux_x86_64", "--compare-tests"],
            &["build.omg"],
        );
        assert!(
            output.status.success() && report.contains("native/Psi comparison agrees"),
            "compare-tests failed: {report}"
        );
    }
}
