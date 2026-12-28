//! 9-target cross-compilation emission & byte-exact reproducibility torture suite.
//!
//! Compiles 16 diverse Omega programs (nested records, tagged sums, floats, slices,
//! fixed/packed bitfield layouts, nested loops, 3-way mutual recursion, high integer &
//! float register pressure, 14-argument ABI stress, indirect dispatch & existentials,
//! linear/affine ownership & disjoint borrows, checked/trapping arithmetic, dense match
//! diamond CFGs, rodata hashing, and a combined mini bytecode VM) to all 9 hosted & Wasm
//! targets:
//!   `linux_x86_64`, `linux_arm64`, `macos_x86_64`, `macos_arm64`,
//!   `windows_x86_64`, `windows_arm64`, `wasm32_wasi`, `wasm32_wasi_p2`, `wasm64_wasi`
//!
//! For every (program x target) cell, verifies:
//!   1. Clean compilation under `--every-validator` with zero ICEs and zero validator failures.
//!   2. Valid non-empty ELF / Mach-O / PE32+ / WebAssembly binary with exact target headers.
//!   3. Byte-identical SHA-256 executables across two independent `omega build` processes.

use platform_custody::temporary_directory::TemporaryDirectory;
use std::path::Path;
use std::process::{Command, Stdio};

const ALL_TARGETS: [&str; 9] = [
    "linux_x86_64",
    "linux_arm64",
    "macos_x86_64",
    "macos_arm64",
    "windows_x86_64",
    "windows_arm64",
    "wasm32_wasi",
    "wasm32_wasi_p2",
    "wasm64_wasi",
];

const NATIVE_TARGETS: [&str; 6] = [
    "linux_x86_64",
    "linux_arm64",
    "macos_x86_64",
    "macos_arm64",
    "windows_x86_64",
    "windows_arm64",
];

const WASM_TARGETS: [&str; 3] = ["wasm32_wasi", "wasm32_wasi_p2", "wasm64_wasi"];

const STAGE_VALIDATORS: [(&str, &str); 3] = [
    ("TargetOperationCorrespondence", "target operations"),
    ("FixedFrameCorrespondence", "fixed-frame machine code"),
    ("FactTransportAccounting", "semantic fact transport"),
];

struct TortureProgram {
    name: &'static str,
    enable_inlining: bool,
    source: &'static str,
}

fn build_plan_for(name: &str, enable_inlining: bool) -> String {
    let optimization_line = if enable_inlining {
        "    Optimizations::enable(@mutable builder.optimizations, Optimization::SelectedAcyclicCallInlining);\n"
    } else {
        ""
    };
    format!(
        r#"use main.omg as app;

machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "{name}" }};
{optimization_line}    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::entry);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::entry);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::entry);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::entry);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::entry);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::entry);
    Build::bind(builder, wasm32_wasi::ProgramEntry, |app|::entry);
    Build::bind(builder, wasm32_wasi_p2::ProgramEntry, |app|::entry);
    Build::bind(builder, wasm64_wasi::ProgramEntry, |app|::entry);
}}
"#
    )
}

fn artifact_filename(target: &str, product_name: &str) -> String {
    match target {
        "windows_x86_64" | "windows_arm64" => format!("{product_name}.exe"),
        "wasm32_wasi" | "wasm32_wasi_p2" | "wasm64_wasi" => format!("{product_name}.wasm"),
        _ => product_name.to_owned(),
    }
}

/// Pure FIPS 180-4 SHA-256 digest used for cross-process determinism assertions.
fn sha256_digest(input: &[u8]) -> [u8; 32] {
    const ROUND_CONSTANTS: [u32; 64] = [
        0x428a_2f98,
        0x7137_4491,
        0xb5c0_fbcf,
        0xe9b5_dba5,
        0x3956_c25b,
        0x59f1_11f1,
        0x923f_82a4,
        0xab1c_5ed5,
        0xd807_aa98,
        0x1283_5b01,
        0x2431_85be,
        0x550c_7dc3,
        0x72be_5d74,
        0x80de_b1fe,
        0x9bdc_06a7,
        0xc19b_f174,
        0xe49b_69c1,
        0xefbe_4786,
        0x0fc1_9dc6,
        0x240c_a1cc,
        0x2de9_2c6f,
        0x4a74_84aa,
        0x5cb0_a9dc,
        0x76f9_88da,
        0x983e_5152,
        0xa831_c66d,
        0xb003_27c8,
        0xbf59_7fc7,
        0xc6e0_0bf3,
        0xd5a7_9147,
        0x06ca_6351,
        0x1429_2967,
        0x27b7_0a85,
        0x2e1b_2138,
        0x4d2c_6dfc,
        0x5338_0d13,
        0x650a_7354,
        0x766a_0abb,
        0x81c2_c92e,
        0x9272_2c85,
        0xa2bf_e8a1,
        0xa81a_664b,
        0xc24b_8b70,
        0xc76c_51a3,
        0xd192_e819,
        0xd699_0624,
        0xf40e_3585,
        0x106a_a070,
        0x19a4_c116,
        0x1e37_6c08,
        0x2748_774c,
        0x34b0_bcb5,
        0x391c_0cb3,
        0x4ed8_aa4a,
        0x5b9c_ca4f,
        0x682e_6ff3,
        0x748f_82ee,
        0x78a5_636f,
        0x84c8_7814,
        0x8cc7_0208,
        0x90be_fffa,
        0xa450_6ceb,
        0xbef9_a3f7,
        0xc671_78f2,
    ];

    let mut state: [u32; 8] = [
        0x6a09_e667,
        0xbb67_ae85,
        0x3c6e_f372,
        0xa54f_f53a,
        0x510e_527f,
        0x9b05_688c,
        0x1f83_d9ab,
        0x5be0_cd19,
    ];

    let bit_length = (input.len() as u64).wrapping_mul(8);
    let mut padded = Vec::with_capacity(input.len() + 72);
    padded.extend_from_slice(input);
    padded.push(0x80);
    while (padded.len() % 64) != 56 {
        padded.push(0);
    }
    padded.extend_from_slice(&bit_length.to_be_bytes());

    let (blocks, remainder) = padded.as_chunks::<64>();
    debug_assert!(remainder.is_empty());
    for chunk in blocks {
        let mut schedule = [0u32; 64];
        for (word_index, slot) in schedule.iter_mut().enumerate().take(16) {
            let offset = word_index * 4;
            *slot = u32::from_be_bytes([
                chunk[offset],
                chunk[offset + 1],
                chunk[offset + 2],
                chunk[offset + 3],
            ]);
        }
        for word_index in 16..64 {
            let previous_15 = schedule[word_index - 15];
            let sigma0 =
                previous_15.rotate_right(7) ^ previous_15.rotate_right(18) ^ (previous_15 >> 3);
            let previous_2 = schedule[word_index - 2];
            let sigma1 =
                previous_2.rotate_right(17) ^ previous_2.rotate_right(19) ^ (previous_2 >> 10);
            schedule[word_index] = schedule[word_index - 16]
                .wrapping_add(sigma0)
                .wrapping_add(schedule[word_index - 7])
                .wrapping_add(sigma1);
        }

        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = state;
        for round in 0..64 {
            let big_sigma1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let choice = (e & f) ^ ((!e) & g);
            let temp1 = h
                .wrapping_add(big_sigma1)
                .wrapping_add(choice)
                .wrapping_add(ROUND_CONSTANTS[round])
                .wrapping_add(schedule[round]);
            let big_sigma0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let majority = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = big_sigma0.wrapping_add(majority);

            h = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }

        state[0] = state[0].wrapping_add(a);
        state[1] = state[1].wrapping_add(b);
        state[2] = state[2].wrapping_add(c);
        state[3] = state[3].wrapping_add(d);
        state[4] = state[4].wrapping_add(e);
        state[5] = state[5].wrapping_add(f);
        state[6] = state[6].wrapping_add(g);
        state[7] = state[7].wrapping_add(h);
    }

    let mut digest = [0u8; 32];
    for (index, word) in state.iter().enumerate() {
        digest[index * 4..index * 4 + 4].copy_from_slice(&word.to_be_bytes());
    }
    digest
}

fn format_hex(bytes: &[u8]) -> String {
    let mut text = String::with_capacity(bytes.len() * 2);
    for byte in bytes {
        use std::fmt::Write;
        let _ = write!(&mut text, "{byte:02x}");
    }
    text
}

fn read_uleb128_u32(bytes: &[u8], cursor: &mut usize) -> Result<u32, String> {
    let mut result: u32 = 0;
    let mut shift: u32 = 0;
    loop {
        if *cursor >= bytes.len() {
            return Err("unexpected EOF while decoding LEB128".to_owned());
        }
        let byte = bytes[*cursor];
        *cursor += 1;
        if shift >= 32 {
            return Err("LEB128 integer overflow".to_owned());
        }
        result |= ((byte & 0x7f) as u32) << shift;
        if (byte & 0x80) == 0 {
            return Ok(result);
        }
        shift += 7;
    }
}

fn validate_target_binary_header(program_name: &str, target: &str, bytes: &[u8]) {
    assert!(
        !bytes.is_empty(),
        "{program_name} ({target}): emitted binary is empty"
    );
    match target {
        "linux_x86_64" | "linux_arm64" => {
            assert!(
                bytes.len() >= 64,
                "{program_name} ({target}): ELF binary too short ({} bytes)",
                bytes.len()
            );
            assert_eq!(
                &bytes[0..4],
                b"\x7fELF",
                "{program_name} ({target}): invalid ELF magic"
            );
            assert_eq!(
                bytes[4], 2,
                "{program_name} ({target}): expected ELFCLASS64"
            );
            assert_eq!(
                bytes[5], 1,
                "{program_name} ({target}): expected ELFDATA2LSB"
            );
            assert_eq!(
                bytes[6], 1,
                "{program_name} ({target}): expected EV_CURRENT"
            );
            let machine = u16::from_le_bytes([bytes[18], bytes[19]]);
            let expected_machine = if target == "linux_x86_64" {
                0x003E
            } else {
                0x00B7
            };
            assert_eq!(
                machine, expected_machine,
                "{program_name} ({target}): unexpected ELF e_machine {machine:#06x}"
            );
        }
        "macos_x86_64" | "macos_arm64" => {
            assert!(
                bytes.len() >= 32,
                "{program_name} ({target}): Mach-O binary too short ({} bytes)",
                bytes.len()
            );
            let magic = u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]);
            assert_eq!(
                magic, 0xFEED_FACF,
                "{program_name} ({target}): invalid Mach-O 64-bit magic {magic:#010x}"
            );
            let cputype = u32::from_le_bytes([bytes[4], bytes[5], bytes[6], bytes[7]]);
            let expected_cputype = if target == "macos_x86_64" {
                0x0100_0007
            } else {
                0x0100_000C
            };
            assert_eq!(
                cputype, expected_cputype,
                "{program_name} ({target}): unexpected Mach-O cputype {cputype:#010x}"
            );
        }
        "windows_x86_64" | "windows_arm64" => {
            assert!(
                bytes.len() >= 0x40,
                "{program_name} ({target}): PE binary too short ({} bytes)",
                bytes.len()
            );
            assert_eq!(
                &bytes[0..2],
                b"MZ",
                "{program_name} ({target}): invalid DOS MZ magic"
            );
            let pe_offset =
                u32::from_le_bytes([bytes[0x3C], bytes[0x3D], bytes[0x3E], bytes[0x3F]]) as usize;
            assert!(
                pe_offset + 26 <= bytes.len(),
                "{program_name} ({target}): PE header offset {pe_offset:#x} out of bounds ({} bytes)",
                bytes.len()
            );
            assert_eq!(
                &bytes[pe_offset..pe_offset + 4],
                b"PE\0\0",
                "{program_name} ({target}): invalid PE signature"
            );
            let machine = u16::from_le_bytes([bytes[pe_offset + 4], bytes[pe_offset + 5]]);
            let expected_machine = if target == "windows_x86_64" {
                0x8664
            } else {
                0xAA64
            };
            assert_eq!(
                machine, expected_machine,
                "{program_name} ({target}): unexpected PE machine {machine:#06x}"
            );
            let optional_magic = u16::from_le_bytes([bytes[pe_offset + 24], bytes[pe_offset + 25]]);
            assert_eq!(
                optional_magic, 0x020B,
                "{program_name} ({target}): expected PE32+ optional magic 0x020B, got {optional_magic:#06x}"
            );
        }
        "wasm32_wasi" | "wasm32_wasi_p2" | "wasm64_wasi" => {
            assert!(
                bytes.len() >= 8,
                "{program_name} ({target}): Wasm binary too short ({} bytes)",
                bytes.len()
            );
            assert_eq!(
                &bytes[0..8],
                if target == "wasm32_wasi_p2" {
                    b"\0asm\x0d\x00\x01\x00"
                } else {
                    b"\0asm\x01\x00\x00\x00"
                },
                "{program_name} ({target}): invalid Wasm magic/version"
            );
            let mut cursor = 8usize;
            let mut section_count = 0usize;
            let mut has_core_module = false;
            let mut has_component_export = false;
            while cursor < bytes.len() {
                let section_id = bytes[cursor];
                cursor += 1;
                assert!(
                    section_id <= if target == "wasm32_wasi_p2" { 11 } else { 12 },
                    "{program_name} ({target}): invalid Wasm section id {section_id}"
                );
                let section_size = read_uleb128_u32(bytes, &mut cursor).unwrap_or_else(|error| {
                    panic!("{program_name} ({target}): malformed Wasm section length: {error}")
                }) as usize;
                assert!(
                    cursor + section_size <= bytes.len(),
                    "{program_name} ({target}): truncated Wasm section {section_id} (need {}, have {})",
                    cursor + section_size,
                    bytes.len()
                );
                if target == "wasm32_wasi_p2" {
                    if section_id == 1 {
                        validate_target_binary_header(
                            program_name,
                            "wasm32_wasi",
                            &bytes[cursor..cursor + section_size],
                        );
                        has_core_module = true;
                    }
                    has_component_export |= section_id == 11 && section_size > 0;
                }
                cursor += section_size;
                section_count += 1;
            }
            if target == "wasm32_wasi_p2" {
                assert!(
                    has_core_module && has_component_export,
                    "{program_name}: missing core module or component export"
                );
            }
            assert!(
                section_count >= 2,
                "{program_name} ({target}): expected valid Wasm sections, found {section_count}"
            );
        }
        other => panic!("unexpected target {other}"),
    }
}

fn compile_all_targets_once(
    project_directory: &Path,
    output_directory: &Path,
    report_path: &Path,
    program_name: &str,
) {
    let mut command = Command::new(env!("CARGO_BIN_EXE_omega"));
    command.args(["build", "--every-validator"]);
    for target in ALL_TARGETS {
        command.args(["--target", target]);
    }
    command
        .arg("--build-dir")
        .arg(output_directory)
        .arg("--report-file")
        .arg(report_path)
        .arg("build.omg")
        .current_dir(project_directory)
        .stdin(Stdio::null());

    let output = command.output().expect("omega build executes");
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    let report = std::fs::read_to_string(report_path).unwrap_or_default();

    assert!(
        output.status.success(),
        "{program_name}: 9-target build failed (status {:?})\nstdout:\n{stdout}\nstderr:\n{stderr}\nreport:\n{report}",
        output.status.code()
    );
    assert!(
        !stderr.contains("panicked at") && !stdout.contains("panicked at"),
        "{program_name}: compiler panicked:\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(
        !report.contains("\nfailed:"),
        "{program_name}: report contains failed target:\n{report}"
    );

    for target in NATIVE_TARGETS {
        for (validator, stage_label) in STAGE_VALIDATORS {
            let expected_line = format!(
                "stage validator {validator} (target {target}, stage {stage_label}): passed"
            );
            assert!(
                report.lines().any(|line| line == expected_line),
                "{program_name} ({target}): missing `{expected_line}` in report:\n{report}"
            );
        }
    }
    for target in WASM_TARGETS {
        for (validator, stage_label) in STAGE_VALIDATORS {
            let prefix =
                format!("stage validator {validator} (target {target}, stage {stage_label}): ");
            let matching_line = report
                .lines()
                .find(|line| line.starts_with(&prefix))
                .unwrap_or_else(|| {
                    panic!(
                        "{program_name} ({target}): missing validator row `{prefix}...` in report:\n{report}"
                    )
                });
            assert!(
                matching_line.ends_with("passed") || matching_line.contains("inapplicable:"),
                "{program_name} ({target}): validator failed: {matching_line}"
            );
        }
    }
}

fn verify_program_across_all_nine_targets(program: &TortureProgram) -> Result<(), String> {
    let scratch = TemporaryDirectory::create(&format!("cross-emit-{}", program.name), false)
        .map_err(|error| format!("{}: failed to create temp dir: {error}", program.name))?;
    let project_directory = scratch.path().join("project");
    let output_first = scratch.path().join("out_first");
    let output_second = scratch.path().join("out_second");
    let report_first = scratch.path().join("report_first.txt");
    let report_second = scratch.path().join("report_second.txt");

    std::fs::create_dir_all(&project_directory).unwrap();
    std::fs::write(
        project_directory.join("build.omg"),
        build_plan_for(program.name, program.enable_inlining),
    )
    .unwrap();
    std::fs::write(project_directory.join("main.omg"), program.source).unwrap();

    let result = std::panic::catch_unwind(|| {
        compile_all_targets_once(
            &project_directory,
            &output_first,
            &report_first,
            program.name,
        );
        compile_all_targets_once(
            &project_directory,
            &output_second,
            &report_second,
            program.name,
        );

        for target in ALL_TARGETS {
            let filename = artifact_filename(target, program.name);
            let first_path = output_first.join(target).join(&filename);
            let second_path = output_second.join(target).join(&filename);

            let first_bytes = std::fs::read(&first_path).unwrap_or_else(|error| {
                panic!(
                    "{} ({target}): failed to read {}: {error}",
                    program.name,
                    first_path.display()
                )
            });
            let second_bytes = std::fs::read(&second_path).unwrap_or_else(|error| {
                panic!(
                    "{} ({target}): failed to read {}: {error}",
                    program.name,
                    second_path.display()
                )
            });

            validate_target_binary_header(program.name, target, &first_bytes);
            validate_target_binary_header(program.name, target, &second_bytes);
            if target == "wasm32_wasi_p2" {
                let first_wit = std::fs::read_to_string(first_path.with_extension("wit")).unwrap();
                let second_wit =
                    std::fs::read_to_string(second_path.with_extension("wit")).unwrap();
                assert_eq!(
                    first_wit, second_wit,
                    "{}: WIT changed between builds",
                    program.name
                );
                assert!(first_wit.contains("export wasi:cli/run@0.2.0;"));
                assert!(
                    first_bytes
                        .windows(first_wit.len())
                        .any(|window| window == first_wit.as_bytes()),
                    "{}: embedded WIT differs from companion",
                    program.name
                );
            }

            let first_hash = sha256_digest(&first_bytes);
            let second_hash = sha256_digest(&second_bytes);
            if first_hash != second_hash || first_bytes != second_bytes {
                let first_diff = first_bytes
                    .iter()
                    .zip(second_bytes.iter())
                    .position(|(left, right)| left != right);
                panic!(
                    "{} ({target}): non-deterministic cross-compilation!\n  run1 len={} sha256={}\n  run2 len={} sha256={}\n  first_diff_offset={first_diff:?}",
                    program.name,
                    first_bytes.len(),
                    format_hex(&first_hash),
                    second_bytes.len(),
                    format_hex(&second_hash),
                );
            }
        }
    });
    match result {
        Ok(()) => Ok(()),
        Err(payload) => {
            let message = if let Some(text) = payload.downcast_ref::<String>() {
                text.clone()
            } else if let Some(text) = payload.downcast_ref::<&str>() {
                (*text).to_owned()
            } else {
                format!("{}: unknown panic payload", program.name)
            };
            Err(message)
        }
    }
}

const TORTURE_PROGRAMS: &[TortureProgram] = &[
    // 1. Deeply nested records with mixed-width fields and small/large by-value ABI returns
    TortureProgram {
        name: "nested_records_abi",
        enable_inlining: true,
        source: r#"data TinyPair {
    tag: u8;
    flag: bool8;
    count: u16;
    delta: i32;
}

data MidBlock {
    pair: TinyPair;
    wide: u64;
    signed_wide: i64;
    minor: i8;
}

data LargePacket {
    first: MidBlock;
    second: MidBlock;
    checksum: u64;
    seq: u32;
}

machine make_tiny(seed: u32) -> TinyPair {
    TinyPair {
        tag: (seed & 0xffu32) as u8,
        flag: (seed & 1u32) == 1u32,
        count: ((seed >> 4u32) & 0xffffu32) as u16,
        delta: ((seed & 0x7fffu32) as i32) -% 17i32
    }
}

machine combine_packet(a: MidBlock, b: MidBlock) -> LargePacket {
    let mix: u64 = (a.wide ^ b.wide) +% ((a.pair.count as u64) *% 31u64) +% (b.pair.tag as u64);
    let seq: u32 = (((a.pair.delta +% b.pair.delta) & 0x7fff_ffffi32) as u32);
    LargePacket {
        first: a,
        second: b,
        checksum: mix,
        seq: seq
    }
}

public machine entry() crashes? Trap {
    let t1: TinyPair = make_tiny(0x12345u32);
    let t2: TinyPair = make_tiny(0x98764u32);
    mutable m1: MidBlock = MidBlock { pair: t1, wide: 0x1122_3344_5566_7788u64, signed_wide: -99i64, minor: -5i8 };
    let m2: MidBlock = MidBlock { pair: t2, wide: 0x8877_6655_4433_2211u64, signed_wide: 42i64, minor: 12i8 };
    m1.wide = m1.wide +% 1u64;
    let pkt: LargePacket = combine_packet(m1, m2);
    transition pkt.checksum != 0u64 && pkt.first.pair.flag && !pkt.second.pair.flag {
        true -> ok(),
        false -> fail()
    }
    machine ok() {}
    machine fail() crashes Trap { crash Trap; }
}
"#,
    },
    // 2. Multi-variant tagged sums, nested sums, and exhaustive match
    TortureProgram {
        name: "tagged_sums_match",
        enable_inlining: false,
        source: r#"data Leaf {
    case Empty;
    case Single(v: i64);
    case Pair(lo: i32, hi: i32);
    case Triple(a: u16, b: u16, c: i64);
}

data Envelope {
    kind: u8;
    payload: Leaf;
}

machine eval_leaf(item: Leaf) -> i64 {
    transition item {
        Leaf::Empty -> 1i64,
        Leaf::Single { v } -> v *% 3i64,
        Leaf::Pair { lo, hi } -> (lo as i64) +% ((hi as i64) *% 7i64),
        Leaf::Triple { a, b, c } -> ((a as i64) +% (b as i64)) ^ c
    }
}

machine transform(env: Envelope) -> Leaf {
    transition env.payload {
        Leaf::Empty -> Leaf::Single { v: env.kind as i64 },
        Leaf::Single { v } -> Leaf::Pair { lo: (v & 0x7fffi64) as i32, hi: ((v +% 5i64) & 0x7fffi64) as i32 },
        Leaf::Pair { lo, hi } -> Leaf::Triple { a: (lo & 0x7fffi32) as u16, b: (hi & 0x7fffi32) as u16, c: (lo +% hi) as i64 },
        Leaf::Triple { a, b, c } -> Leaf::Single { v: c +% (a as i64) -% (b as i64) }
    }
}

public machine entry() crashes? Trap {
    let e0: Envelope = Envelope { kind: 7u8, payload: Leaf::Empty };
    let e1: Envelope = Envelope { kind: 2u8, payload: Leaf::Single { v: 11i64 } };
    let e2: Envelope = Envelope { kind: 3u8, payload: Leaf::Pair { lo: 4i32, hi: 9i32 } };
    let e3: Envelope = Envelope { kind: 4u8, payload: Leaf::Triple { a: 10u16, b: 20u16, c: 300i64 } };
    let total: i64 = eval_leaf(transform(e0))
        +% eval_leaf(transform(e1))
        +% eval_leaf(transform(e2))
        +% eval_leaf(transform(e3));
    transition total != 0i64 { true -> ok(), false -> fail() }
    machine ok() {}
    machine fail() crashes Trap { crash Trap; }
}
"#,
    },
    // 3. f32 & f64 arithmetic, sqrt, min/max, negate, casts, and bit-level -0.0 checks
    TortureProgram {
        name: "float_f32_f64_ops",
        enable_inlining: false,
        source: r#"use {omega}/language/core/float/float_operations.omg;
use {omega}/language/core/numeric/numeric_policy.omg;

data FloatBundle {
    a: f32;
    b: f64;
}

machine fail() crashes Trap { crash Trap; }
machine expect(cond: bool8) crashes? Trap {
    transition cond { true -> ok(), false -> fail() }
    machine ok() {}
}

public machine entry() crashes? Trap {
    let bundle: FloatBundle = FloatBundle { a: 1.5f32, b: -0.0 };
    let a_val: f32 = bundle.a;
    let b_val: f64 = bundle.b;
    let a_bits: @u32 = @a_val as @u32;
    let b_bits: @u64 = @b_val as @u64;
    expect($a_bits == 0x3fc0_0000u32);
    expect($b_bits == 0x8000_0000_0000_0000u64);

    let f32_add: f32 = 1.5f32 + 2.25f32;
    let f32_sub: f32 = 10.0f32 - 3.5f32;
    let f32_mul: f32 = 2.5f32 * 4.0f32;
    let f32_div: f32 = 9.0f32 / 2.0f32;
    let f32_sq: f32 = |float_operations|::F32::square_root(9.0f32);
    let f32_neg: f32 = |float_operations|::F32::negate(f32_sq);
    let f32_from_i: f32 = |float_operations|::F32::from_i32(7i32);
    let f32_demoted: f32 = |float_operations|::F32::from_f64(2.5);
    let i32_sat: i32 in |numeric_policy|::Saturating = |float_operations|::I32::from_f32(7.75f32);
    expect(f32_add == 3.75f32 && f32_sub == 6.5f32 && f32_mul == 10.0f32 && f32_div == 4.5f32);
    expect(f32_sq == 3.0f32 && f32_neg == -3.0f32 && f32_neg < f32_sq);
    expect(f32_from_i == 7.0f32 && f32_demoted == 2.5f32 && (i32_sat as - |numeric_policy|::Saturating) == 7i32);
    expect(|float_operations|::F32::is_finite(a_val) && !|float_operations|::F32::is_nan(a_val));

    let f64_add: f64 = 1.25 + 2.75;
    let f64_sub: f64 = 9.5 - 3.25;
    let f64_mul: f64 = 2.5 * 6.0;
    let f64_div: f64 = 15.0 / 4.0;
    let f64_sq: f64 = |float_operations|::F64::square_root(16.0);
    let f64_promoted: f64 = |float_operations|::F64::from_f32(a_val);
    let f64_min: f64 = |float_operations|::F64::minimum(3.5, -2.0);
    let f64_max: f64 = |float_operations|::F64::maximum(3.5, -2.0);
    let f64_neg: f64 = |float_operations|::F64::negate(f64_sq);
    let f64_from_i: f64 = |float_operations|::F64::from_i32(-5i32);
    let i32_exact: i32 = |float_operations|::I32::from_f64(7.75);
    expect(f64_add == 4.0 && f64_sub == 6.25 && f64_mul == 15.0 && f64_div == 3.75);
    expect(f64_sq == 4.0 && f64_neg == -4.0 && f64_from_i == -5.0 && i32_exact == 7i32);
    expect(f64_promoted == 1.5 && f64_min == -2.0 && f64_max == 3.5 && f64_min < f64_max);
    expect(|float_operations|::F64::is_normal(f64_neg) && !|float_operations|::F64::is_infinite(f64_neg));
}
"#,
    },
    // 4. Slices, mutable subslice mutation, and runtime-indexed traversal
    TortureProgram {
        name: "slices_and_subslice_mutation",
        enable_inlining: false,
        source: r#"machine fill_window(window: @mutable [i64], base: i64) terminates? {
    walk(window, 0u64, base)
    machine walk(window: @mutable [i64], index: u64, base: i64) requires index <= window.length terminates? {
        transition index < window.length {
            true -> step(window, index, base),
            false -> {}
        }
    }
    machine step(window: @mutable [i64], index: u64, base: i64) requires index < window.length terminates? {
        let offset: i64 = ((index & 0x7fffu64) as i64) *% 3i64;
        window[index] = base +% offset;
        transition { _ -> walk(window, index + 1u64, base) }
    }
}

machine sum_slice(values: @[i64]) -> i64 terminates? {
    walk(values, 0u64, 0i64)
    machine walk(values: @[i64], index: u64, acc: i64) -> i64 requires index <= values.length terminates? {
        transition index < values.length {
            true -> step(values, index, acc),
            false -> acc
        }
    }
    machine step(values: @[i64], index: u64, acc: i64) -> i64 requires index < values.length terminates? {
        let next_acc: i64 = acc +% values[index];
        transition { _ -> walk(values, index + 1u64, next_acc) }
    }
}

public machine entry() crashes? Trap terminates? {
    mutable buffer: [i64; 16] = [
        1i64, 2i64, 3i64, 4i64, 5i64, 6i64, 7i64, 8i64,
        9i64, 10i64, 11i64, 12i64, 13i64, 14i64, 15i64, 16i64
    ];
    let outer: @mutable [i64] = @mutable buffer[2..14];
    fill_window(outer, 100i64);
    let inner: @mutable [i64] = @mutable buffer[5..10];
    fill_window(inner, 200i64);
    let total: i64 = sum_slice(@buffer[..]);
    transition total > 1000i64 { true -> ok(), false -> fail() }
    machine ok() {}
    machine fail() crashes Trap { crash Trap; }
}
"#,
    },
    // 5. Layout with fragmented bitfields and byte-view reinterpretation
    TortureProgram {
        name: "packed_bitfield_layout",
        enable_inlining: false,
        source: r#"use {omega}/language/core/memory/layout.omg;

public data FrameHeader [copy] {
    #1 mode: u3;
    #2 channel: u5;
    #3 marker: u8;
}

WireFrameHeader satisfies |layout|::Layout<FrameHeader> {
    machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan reaches none {
        mutable entries: [|layout|::FieldEntry; 64];
        entries[0] = |layout|::FieldEntry { key: schema.fields[2].key, representation: |layout|::FieldPlan::At { offset: 1 } };
        entries[1] = |layout|::FieldEntry { key: schema.fields[0].key, representation: |layout|::FieldPlan::Bits { container: 0, container_width: 8, destination_lsb: 5, source_lsb: 1, width: 2 } };
        entries[2] = |layout|::FieldEntry { key: schema.fields[1].key, representation: |layout|::FieldPlan::Bits { container: 0, container_width: 8, destination_lsb: 0, source_lsb: 0, width: 5 } };
        entries[3] = |layout|::FieldEntry { key: schema.fields[0].key, representation: |layout|::FieldPlan::Bits { container: 0, container_width: 8, destination_lsb: 7, source_lsb: 0, width: 1 } };
        |layout|::LayoutPlan { entries: entries, entry_count: 4, size_fixed: 2, size_is_dynamic: false, align: 1 }
    }
}

public machine entry() crashes? Trap {
    mutable header: |layout|::LayoutStorage<FrameHeader, WireFrameHeader>;
    header.marker = 166u8;
    header.mode = 5u3;
    header.channel = 27u5;
    let first_ok: bool8 = header.mode == 5u3 && header.channel == 27u5;
    header.mode = 2u3;
    let raw_bytes: @[u8; 2] = @header as @[u8; 2];
    transition first_ok && header.mode == 2u3 && header.channel == 27u5
            && header.marker == 166u8 && raw_bytes[0] == 59u8 && raw_bytes[1] == 166u8 {
        true -> ok(),
        false -> fail()
    }
    machine ok() {}
    machine fail() crashes Trap { crash Trap; }
}
"#,
    },
    // 6. Nested state-machine loops with bitwise mixing and early exit
    TortureProgram {
        name: "nested_loops_bit_mixing",
        enable_inlining: false,
        source: r#"machine outer_loop(limit: u64) -> u64 terminates? {
    run_outer(0u64, limit, 0x9e37_79b9_7f4a_7c15u64)
    machine run_outer(outer_idx: u64, limit: u64, state: u64) -> u64 terminates? {
        transition outer_idx < limit {
            true -> run_inner(outer_idx, 0u64, limit, state),
            false -> state
        }
    }
    machine run_inner(outer_idx: u64, inner_idx: u64, limit: u64, state: u64) -> u64 terminates? {
        transition inner_idx < 8u64 {
            true -> mix_step(outer_idx, inner_idx, limit, state),
            false -> run_outer(outer_idx +% 1u64, limit, state ^ outer_idx)
        }
    }
    machine mix_step(outer_idx: u64, inner_idx: u64, limit: u64, state: u64) -> u64 terminates? {
        let shifted: u64 = ((state & 0x00ff_ffff_ffff_ffffu64) << 7u64) | (state >> 57u64);
        let next_state: u64 = (shifted ^ (outer_idx *% 131u64 +% inner_idx)) *% 0xbf58_476d_1ce4_e5b9u64;
        transition { _ -> run_inner(outer_idx, inner_idx +% 1u64, limit, next_state) }
    }
}

public machine entry() crashes? Trap terminates? {
    let result: u64 = outer_loop(12u64);
    transition result != 0u64 { true -> ok(), false -> fail() }
    machine ok() {}
    machine fail() crashes Trap { crash Trap; }
}
"#,
    },
    // 7. Three-way mutual recursion with record state and termination ranking
    TortureProgram {
        name: "mutual_recursion_three_way",
        enable_inlining: false,
        source: r#"data Tally {
    alpha_hits: u64;
    beta_hits: u64;
    gamma_hits: u64;
    acc: i64;
}

machine alpha(steps: u64, tally: Tally) -> Tally requires steps <= 1000u64 terminates by steps {
    transition steps == 0u64 {
        true -> tally,
        false -> beta(steps - 1u64, Tally {
            alpha_hits: tally.alpha_hits +% 1u64,
            beta_hits: tally.beta_hits,
            gamma_hits: tally.gamma_hits,
            acc: tally.acc +% (steps as i64)
        })
    }
}

machine beta(steps: u64, tally: Tally) -> Tally requires steps <= 1000u64 terminates by steps {
    transition steps == 0u64 {
        true -> tally,
        false -> gamma(steps - 1u64, Tally {
            alpha_hits: tally.alpha_hits,
            beta_hits: tally.beta_hits +% 1u64,
            gamma_hits: tally.gamma_hits,
            acc: tally.acc *% 3i64 -% 1i64
        })
    }
}

machine gamma(steps: u64, tally: Tally) -> Tally requires steps <= 1000u64 terminates by steps {
    transition steps == 0u64 {
        true -> tally,
        false -> alpha(steps - 1u64, Tally {
            alpha_hits: tally.alpha_hits,
            beta_hits: tally.beta_hits,
            gamma_hits: tally.gamma_hits +% 1u64,
            acc: tally.acc ^ (steps as i64)
        })
    }
}

public machine entry() crashes? Trap {
    let initial: Tally = Tally { alpha_hits: 0u64, beta_hits: 0u64, gamma_hits: 0u64, acc: 5i64 };
    let final_tally: Tally = alpha(18u64, initial);
    transition final_tally.alpha_hits == 6u64 && final_tally.beta_hits == 6u64 && final_tally.gamma_hits == 6u64 {
        true -> ok(),
        false -> fail()
    }
    machine ok() {}
    machine fail() crashes Trap { crash Trap; }
}
"#,
    },
    // 8. High integer register pressure (32 simultaneously live u64 values across loop & call)
    TortureProgram {
        name: "high_int_register_pressure",
        enable_inlining: false,
        source: r#"machine scramble(x: u64, y: u64) -> u64 {
    ((x ^ y) *% 0x9e37_79b9_7f4a_7c15u64) +% (x >> 3u64)
}

machine pressure_int(seed: u64, rounds: u64) -> u64 terminates? {
    loop_step(0u64, rounds, seed)
    machine loop_step(iter: u64, rounds: u64, acc: u64) -> u64 terminates? {
        transition iter < rounds {
            true -> body(iter, rounds, acc),
            false -> acc
        }
    }
    machine body(iter: u64, rounds: u64, acc: u64) -> u64 terminates? {
        let v00: u64 = acc +% 1u64;
        let v01: u64 = acc *% 3u64 +% 2u64;
        let v02: u64 = acc ^ 0x1020u64;
        let v03: u64 = acc +% 0x3333u64;
        let v04: u64 = acc *% 5u64;
        let v05: u64 = acc ^ 0x5555u64;
        let v06: u64 = acc +% 0x6666u64;
        let v07: u64 = acc *% 7u64;
        let v08: u64 = acc ^ 0x8888u64;
        let v09: u64 = acc +% 0x9999u64;
        let v10: u64 = acc *% 11u64;
        let v11: u64 = acc ^ 0xbbbbu64;
        let v12: u64 = acc +% 0xccccu64;
        let v13: u64 = acc *% 13u64;
        let v14: u64 = acc ^ 0xeeeeu64;
        let v15: u64 = acc +% 0x1111u64;
        let v16: u64 = acc *% 17u64;
        let v17: u64 = acc ^ 0x2222u64;
        let v18: u64 = acc +% 0x4444u64;
        let v19: u64 = acc *% 19u64;
        let v20: u64 = acc ^ 0x7777u64;
        let v21: u64 = acc +% 0xaaaau64;
        let v22: u64 = acc *% 23u64;
        let v23: u64 = acc ^ 0xddddu64;
        let v24: u64 = acc +% 0x1234u64;
        let v25: u64 = acc *% 29u64;
        let v26: u64 = acc ^ 0x5678u64;
        let v27: u64 = acc +% 0x9abcu64;
        let v28: u64 = acc *% 31u64;
        let v29: u64 = acc ^ 0xdef0u64;
        let v30: u64 = acc +% 0x4321u64;
        let v31: u64 = scramble(v30, iter);

        let sum_a: u64 = (v00 +% v31) ^ (v01 +% v30) ^ (v02 +% v29) ^ (v03 +% v28);
        let sum_b: u64 = (v04 +% v27) ^ (v05 +% v26) ^ (v06 +% v25) ^ (v07 +% v24);
        let sum_c: u64 = (v08 +% v23) ^ (v09 +% v22) ^ (v10 +% v21) ^ (v11 +% v20);
        let sum_d: u64 = (v12 +% v19) ^ (v13 +% v18) ^ (v14 +% v17) ^ (v15 +% v16);
        let next_acc: u64 = sum_a +% sum_b +% sum_c +% sum_d;
        transition { _ -> loop_step(iter +% 1u64, rounds, next_acc) }
    }
}

public machine entry() crashes? Trap terminates? {
    let out: u64 = pressure_int(42u64, 6u64);
    transition out != 0u64 { true -> ok(), false -> fail() }
    machine ok() {}
    machine fail() crashes Trap { crash Trap; }
}
"#,
    },
    // 9. High floating-point register pressure (28 simultaneously live f64 values)
    TortureProgram {
        name: "high_fp_register_pressure",
        enable_inlining: false,
        source: r#"machine pressure_f64(base: f64, rounds: u64) -> f64 terminates? {
    loop_step(0u64, rounds, base)
    machine loop_step(iter: u64, rounds: u64, acc: f64) -> f64 terminates? {
        transition iter < rounds {
            true -> body(iter, rounds, acc),
            false -> acc
        }
    }
    machine body(iter: u64, rounds: u64, acc: f64) -> f64 terminates? {
        let f00: f64 = acc + 1.0;
        let f01: f64 = f00 * 1.05 + 0.1;
        let f02: f64 = f01 * 0.95 + 0.2;
        let f03: f64 = f02 * 1.04 + 0.3;
        let f04: f64 = f03 * 0.96 + 0.4;
        let f05: f64 = f04 * 1.03 + 0.5;
        let f06: f64 = f05 * 0.97 + 0.6;
        let f07: f64 = f06 * 1.02 + 0.7;
        let f08: f64 = f07 * 0.98 + 0.8;
        let f09: f64 = f08 * 1.01 + 0.9;
        let f10: f64 = f09 * 0.99 + 1.0;
        let f11: f64 = f10 * 1.05 - 0.1;
        let f12: f64 = f11 * 0.95 - 0.2;
        let f13: f64 = f12 * 1.04 - 0.3;
        let f14: f64 = f13 * 0.96 - 0.4;
        let f15: f64 = f14 * 1.03 - 0.5;
        let f16: f64 = f15 * 0.97 - 0.6;
        let f17: f64 = f16 * 1.02 - 0.7;
        let f18: f64 = f17 * 0.98 - 0.8;
        let f19: f64 = f18 * 1.01 - 0.9;
        let f20: f64 = f19 * 0.99 + f00 * 0.1;
        let f21: f64 = f20 * 1.01 + f01 * 0.1;
        let f22: f64 = f21 * 0.99 + f02 * 0.1;
        let f23: f64 = f22 * 1.01 + f03 * 0.1;
        let f24: f64 = f23 * 0.99 + f04 * 0.1;
        let f25: f64 = f24 * 1.01 + f05 * 0.1;
        let f26: f64 = f25 * 0.99 + f06 * 0.1;
        let f27: f64 = f26 * 1.01 + f07 * 0.1;

        let s0: f64 = (f00 + f27) + (f01 + f26) + (f02 + f25) + (f03 + f24);
        let s1: f64 = (f04 + f23) + (f05 + f22) + (f06 + f21) + (f07 + f20);
        let s2: f64 = (f08 + f19) + (f09 + f18) + (f10 + f17) + (f11 + f16);
        let s3: f64 = (f12 + f15) + (f13 + f14);
        let next_acc: f64 = (s0 + s1 + s2 + s3) * 0.02;
        transition { _ -> loop_step(iter +% 1u64, rounds, next_acc) }
    }
}

public machine entry() crashes? Trap terminates? {
    let value: f64 = pressure_f64(1.25, 5u64);
    transition value > 0.0 { true -> ok(), false -> fail() }
    machine ok() {}
    machine fail() crashes Trap { crash Trap; }
}
"#,
    },
    // 10. 14-parameter mixed-type ABI stress (stack args on Win64, SysV, AAPCS64, and Wasm)
    TortureProgram {
        name: "many_args_abi_stress",
        enable_inlining: true,
        source: r#"use {omega}/language/core/float/float_operations.omg;

data AbiSummary {
    int_sum: i64;
    unsigned_mix: u64;
    fp_sum: f64;
    byte_count: u64;
}

data Counter {
    hits: u64;
}

machine fourteen_args(
    a0: u64,
    a1: i32,
    a2: u8,
    a3: f64,
    a4: f32,
    a5: i64,
    a6: u16,
    a7: u64,
    a8: i32,
    a9: f64,
    a10: u64,
    a11: i64,
    bytes: @[u8],
    counter: @mutable Counter
) -> AbiSummary {
    counter.hits = counter.hits +% 1u64;
    let int_sum: i64 = (a1 as i64) +% a5 +% (a8 as i64) +% a11;
    let unsigned_mix: u64 = a0 ^ (a2 as u64) ^ (a6 as u64) ^ a7 ^ a10;
    let fp_sum: f64 = a3 + a9 + |float_operations|::F64::from_f32(a4);
    AbiSummary {
        int_sum: int_sum,
        unsigned_mix: unsigned_mix,
        fp_sum: fp_sum,
        byte_count: bytes.length
    }
}

public machine entry() crashes? Trap {
    mutable counter: Counter = Counter { hits: 0u64 };
    let payload: [u8; 6] = [10u8, 20u8, 30u8, 40u8, 50u8, 60u8];
    let summary: AbiSummary = fourteen_args(
        100u64, -5i32, 7u8, 1.5, 2.5f32, 300i64, 9u16,
        400u64, 11i32, 3.5, 500u64, -20i64, @payload[..], @mutable counter
    );
    transition counter.hits == 1u64 && summary.byte_count == 6u64 && summary.int_sum == 286i64 {
        true -> ok(),
        false -> fail()
    }
    machine ok() {}
    machine fail() crashes Trap { crash Trap; }
}
"#,
    },
    // 11. Indirect machine dispatch, function pointers, and existential handler records
    TortureProgram {
        name: "indirect_dispatch_existentials",
        enable_inlining: false,
        source: r#"data BinOp = machine(left: i64, right: i64) -> i64 reaches none;
data StateOp<S> = machine(state: @S, input: i64) -> i64 reaches none;

data MulState { factor: i64; }

machine mul_apply(state: @MulState, input: i64) -> i64 { input *% state.factor }

data Handler<'a, some S> {
    state: @'a S;
    call: StateOp<S>;
}

machine invoke_handler(handler: @Handler, input: i64) -> i64 {
    invoke handler.call(handler.state, input)
}

machine op_add(a: i64, b: i64) -> i64 { a +% b }
machine op_xor(a: i64, b: i64) -> i64 { a ^ b }

machine apply_pair(first: BinOp, second: BinOp, x: i64, y: i64) -> i64 {
    invoke second(invoke first(x, y), y)
}

public machine entry() crashes? Trap {
    let m_state: MulState = MulState { factor: 4i64 };
    let h1: Handler = Handler { state: @m_state, call: mul_apply };
    let combined: i64 = invoke_handler(@h1, 6i64);
    let indirect: i64 = apply_pair(op_add, op_xor, combined, 7i64);
    transition combined == 24i64 && indirect == (31i64 ^ 7i64) {
        true -> ok(),
        false -> fail()
    }
    machine ok() {}
    machine fail() crashes Trap { crash Trap; }
}
"#,
    },
    // 12. Linear/affine ownership transfers and simultaneous disjoint field borrows
    TortureProgram {
        name: "linear_affine_disjoint_borrows",
        enable_inlining: false,
        source: r#"data Ticket [linear] {
    id: u64;
    weight: i64;
}

data DualCell {
    left: i64;
    right: i64;
}

machine swap_and_bump(left: @mutable i64, right: @mutable i64) {
    let old_left: i64 = $left;
    $left = $right +% 1i64;
    $right = old_left +% 2i64;
}

machine redeem(ticket: Ticket, bonus: i64) -> i64 {
    let { id, weight } = move ticket;
    ((id & 0x7fff_ffffu64) as i64) +% weight +% bonus
}

machine route_ticket(ticket: Ticket, flag: bool8) -> i64 {
    transition flag {
        true -> redeem(move ticket, 10i64),
        false -> redeem(move ticket, 20i64)
    }
}

public machine entry() crashes? Trap {
    mutable cell: DualCell = DualCell { left: 10i64, right: 30i64 };
    swap_and_bump(@mutable cell.left, @mutable cell.right);
    let t1: Ticket = Ticket { id: 5u64, weight: cell.left };
    let t2: Ticket = Ticket { id: 7u64, weight: cell.right };
    let score: i64 = route_ticket(move t1, true) +% route_ticket(move t2, false);
    transition cell.left == 31i64 && cell.right == 12i64 && score == 85i64 {
        true -> ok(),
        false -> fail()
    }
    machine ok() {}
    machine fail() crashes Trap { crash Trap; }
}
"#,
    },
    // 13. Checked trapping arithmetic, wrapping arithmetic, and narrow integer conversions
    TortureProgram {
        name: "checked_trapping_narrow_ints",
        enable_inlining: false,
        source: r#"machine compute_checked(a: i32, b: i32) -> i32 crashes? Trap {
    let sum: i32 = a +! b;
    let diff: i32 = sum -! 3i32;
    let prod: i32 = diff *! 2i32;
    let quot: i32 = prod /! 5i32;
    let rem: i32 = prod %! 5i32;
    quot +! rem
}

public machine entry() crashes? Trap {
    let res: i32 = compute_checked(20i32, 8i32);
    let small_signed: i8 = -12i8;
    let small_unsigned: u8 = 240u8;
    let mid_signed: i16 = (small_signed as i16) *% 10i16;
    let mid_unsigned: u16 = (small_unsigned as u16) +% 16u16;
    let wide_signed: i64 = (mid_signed as i64) +% (res as i64);
    let wide_unsigned: u64 = (mid_unsigned as u64) +% 1000u64;
    transition res == 10i32 && wide_signed == -110i64 && wide_unsigned == 1256u64 {
        true -> ok(),
        false -> fail()
    }
    machine ok() {}
    machine fail() crashes Trap { crash Trap; }
}
"#,
    },
    // 14. Dense 12-case switch dispatch with diamond control-flow joins
    TortureProgram {
        name: "dense_match_diamond_cfg",
        enable_inlining: false,
        source: r#"machine dispatch(code: u64, x: i64) -> i64 {
    let adjusted: i64 = match code {
        0u64 -> x +% 1i64,
        1u64 -> x *% 2i64,
        2u64 -> x -% 3i64,
        3u64 -> x ^ 0x55i64,
        4u64 -> (x +% 7i64) *% 3i64,
        5u64 -> x +% 11i64,
        6u64 -> x -% 13i64,
        7u64 -> x ^ 0xAAi64,
        8u64 -> x *% 5i64,
        9u64 -> x +% 19i64,
        10u64 -> x -% 23i64,
        11u64 -> (x ^ 0x33i64) +% 29i64,
        _ -> x
    };
    let merged: i64 = match (adjusted & 1i64) == 0i64 {
        true -> adjusted +% 4i64,
        false -> adjusted -% 4i64
    };
    merged ^ ((code & 0x7fffu64) as i64)
}

machine run_all(index: u64, acc: i64) -> i64 terminates? {
    transition index < 12u64 {
        true -> run_all_advance(index, acc),
        false -> acc
    }

    machine run_all_advance(index: u64, acc: i64) -> i64 terminates?
        requires index < 12u64 { run_all(index +% 1u64, acc +% dispatch(index, acc +% 10i64)) }
}

public machine entry() crashes? Trap terminates? {
    let total: i64 = run_all(0u64, 1i64);
    transition total != 0i64 { true -> ok(), false -> fail() }
    machine ok() {}
    machine fail() crashes Trap { crash Trap; }
}
"#,
    },
    // 15. Rodata string/byte constants and FNV-1a-style byte hashing
    TortureProgram {
        name: "rodata_constants_byte_hash",
        enable_inlining: false,
        source: r#"machine fnv_mix(bytes: @[u8], seed: u64) -> u64 terminates? {
    walk(bytes, 0u64, seed)
    machine walk(bytes: @[u8], index: u64, hash: u64) -> u64 requires index <= bytes.length terminates? {
        transition index < bytes.length {
            true -> step(bytes, index, hash),
            false -> hash
        }
    }
    machine step(bytes: @[u8], index: u64, hash: u64) -> u64 requires index < bytes.length terminates? {
        let next_hash: u64 = (hash ^ (bytes[index] as u64)) *% 0x0000_0100_0000_01b3u64;
        transition { _ -> walk(bytes, index + 1u64, next_hash) }
    }
}

public machine entry() crashes? Trap terminates? {
    let h1: u64 = fnv_mix("omega-cross-target-rodata-alpha", 0xcbf2_9ce4_8422_2325u64);
    let h2: u64 = fnv_mix("omega-cross-target-rodata-beta-0123456789", h1);
    let table: [u8; 8] = [0xdeu8, 0xadu8, 0xbeu8, 0xefu8, 0xcau8, 0xfeu8, 0xbau8, 0xbeu8];
    let h3: u64 = fnv_mix(@table[..], h2);
    transition h3 != 0u64 && h1 != h2 && h2 != h3 {
        true -> ok(),
        false -> fail()
    }
    machine ok() {}
    machine fail() crashes Trap { crash Trap; }
}
"#,
    },
    // 16. Combined mini bytecode VM (records + tagged ops + slice + registers + float + indirect ALU)
    TortureProgram {
        name: "combined_mini_vm",
        enable_inlining: false,
        source: r#"use {omega}/language/core/float/float_operations.omg;
use {omega}/language/core/numeric/numeric_policy.omg;

data AluFn = machine(a: i64, b: i64) -> i64 reaches none;

data Instruction {
    case LoadImm(reg: u64, value: i64);
    case AddReg(dst: u64, src: u64);
    case XorReg(dst: u64, src: u64);
    case ScaleFloat(dst: u64, factor: f64);
    case Halt;
}

data VmState {
    regs: [i64; 4];
    halted: bool8;
    steps: u64;
}

machine alu_add(a: i64, b: i64) -> i64 { a +% b }
machine alu_xor(a: i64, b: i64) -> i64 { a ^ b }

machine apply_alu(op: AluFn, regs: @mutable [i64; 4], dst: u64, src: u64) requires dst < 4u64 && src < 4u64 {
    regs[dst] = invoke op(regs[dst], regs[src]);
}

machine step_vm(vm: @mutable VmState, inst: Instruction) {
    vm.steps = vm.steps +% 1u64;
    transition inst {
        Instruction::LoadImm { reg, value } -> load_imm(vm, reg, value),
        Instruction::AddReg { dst, src } -> add_reg(vm, dst, src),
        Instruction::XorReg { dst, src } -> xor_reg(vm, dst, src),
        Instruction::ScaleFloat { dst, factor } -> scale_fp(vm, dst, factor),
        Instruction::Halt -> halt_vm(vm)
    }
    machine load_imm(vm: @mutable VmState, reg: u64, value: i64) {
        transition reg < 4u64 {
            true -> set_val(vm, reg, value),
            false -> {}
        }
        machine set_val(vm: @mutable VmState, reg: u64, value: i64) requires reg < 4u64 {
            vm.regs[reg] = value;
        }
    }
    machine add_reg(vm: @mutable VmState, dst: u64, src: u64) {
        transition dst < 4u64 && src < 4u64 {
            true -> do_add(vm, dst, src),
            false -> {}
        }
        machine do_add(vm: @mutable VmState, dst: u64, src: u64) requires dst < 4u64 && src < 4u64 {
            apply_alu(alu_add, @mutable vm.regs, dst, src);
        }
    }
    machine xor_reg(vm: @mutable VmState, dst: u64, src: u64) {
        transition dst < 4u64 && src < 4u64 {
            true -> do_xor(vm, dst, src),
            false -> {}
        }
        machine do_xor(vm: @mutable VmState, dst: u64, src: u64) requires dst < 4u64 && src < 4u64 {
            apply_alu(alu_xor, @mutable vm.regs, dst, src);
        }
    }
    machine scale_fp(vm: @mutable VmState, dst: u64, factor: f64) {
        transition dst < 4u64 {
            true -> do_scale(vm, dst, factor),
            false -> {}
        }
        machine do_scale(vm: @mutable VmState, dst: u64, factor: f64) requires dst < 4u64 {
            let as_fp: f64 = |float_operations|::F64::from_i64(vm.regs[dst]);
            let scaled: f64 = as_fp * factor;
            let sat: i64 in |numeric_policy|::Saturating = |float_operations|::I64::from_f64(scaled);
            vm.regs[dst] = sat as - |numeric_policy|::Saturating;
        }
    }
    machine halt_vm(vm: @mutable VmState) {
        vm.halted = true;
    }
}

public machine entry() crashes? Trap {
    mutable vm: VmState = VmState {
        regs: [0i64, 0i64, 0i64, 0i64],
        halted: false,
        steps: 0u64
    };
    step_vm(@mutable vm, Instruction::LoadImm { reg: 0u64, value: 12i64 });
    step_vm(@mutable vm, Instruction::LoadImm { reg: 1u64, value: 30i64 });
    step_vm(@mutable vm, Instruction::AddReg { dst: 0u64, src: 1u64 });
    step_vm(@mutable vm, Instruction::ScaleFloat { dst: 0u64, factor: 2.0 });
    step_vm(@mutable vm, Instruction::XorReg { dst: 0u64, src: 1u64 });
    step_vm(@mutable vm, Instruction::Halt);
    transition vm.halted && vm.steps == 6u64 && vm.regs[0] == (84i64 ^ 30i64) {
        true -> ok(),
        false -> fail()
    }
    machine ok() {}
    machine fail() crashes Trap { crash Trap; }
}
"#,
    },
];

#[test]
fn sha256_matches_fips_known_vectors() {
    assert_eq!(
        format_hex(&sha256_digest(b"")),
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    );
    assert_eq!(
        format_hex(&sha256_digest(b"abc")),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
}

#[test]
fn all_sixteen_programs_emit_valid_deterministic_binaries_across_all_nine_targets() {
    assert!(
        TORTURE_PROGRAMS.len() >= 15,
        "expected at least 15 torture programs"
    );
    let mut failures = Vec::new();
    for program in TORTURE_PROGRAMS {
        match verify_program_across_all_nine_targets(program) {
            Ok(()) => eprintln!("[PASS] {} (9/9 targets, byte-identical)", program.name),
            Err(error) => {
                eprintln!(
                    "[FAIL] {}: {}",
                    program.name,
                    error.lines().next().unwrap_or("")
                );
                failures.push(error);
            }
        }
    }
    assert!(
        failures.is_empty(),
        "{} of {} torture programs failed:\n\n{}",
        failures.len(),
        TORTURE_PROGRAMS.len(),
        failures.join("\n\n====================\n\n")
    );
}
