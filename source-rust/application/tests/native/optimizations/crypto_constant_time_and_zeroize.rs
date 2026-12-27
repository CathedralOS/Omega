// Cryptographic Constant-Time Branchlessness, Secret Zeroization Non-DSE, and
// Bit-Exact Crypto Round-Trip Suite.
//
// Red-teams the `psi-to-code` optimization pipeline (`if-convert`, DSE,
// `aegraph`, `literal-fold`, `cfg_cleanup`, `post_alloc_scheduler`, and
// `SelectedAcyclicCallInlining`) across BOTH `linux_x86_64` and `linux_arm64`:
//
// 1. Branchless constant-time preservation:
//    - Straight-line bitwise constant-time select `(mask & x) | (~mask & y)`,
//      branchless equality/zero mask derivation, and `if_convert`-lowered
//      `match diff == 0u8 { true -> 0xffu8, false -> 0x00u8 }` emit ZERO
//      conditional branches in the compiled user code segment on both
//      `linux_x86_64` and `linux_arm64` under full optimizations.
//    - Bounded-loop constant-time byte compare (`acc |= a[index] ^ b[index]`)
//      and constant-time buffer select emit ZERO secret-dependent conditional
//      branches (`je`/`jne`/`jz`/`jnz`/`cbz`/`cbnz`/`tbz`/`tbnz`/`b.eq`/`b.ne`)
//      under full optimizations on both targets.
//
// 2. Secret zeroization non-DSE contract:
//    - Local `[AtomicU64; 8]` (64-byte) secret key buffers cleared before
//      function exit via `.store(0u64, Publish)` or `.store(0u64, NoOrdering)`
//      (even through an inlined helper with `SelectedAcyclicCallInlining`)
//      preserve ALL 8 clearing stores (`mov + mfence` on x86-64; `stlr` on
//      ARM64) under full optimizations and `--every-validator`.
//    - Local `[u8; 64]` secret key buffers cleared via
//      `|cache_memory|::store_stream_u8x16` preserve the non-temporal clearing
//      stores (`movntdq + sfence` on x86-64; `stnp` on ARM64).
//
// 3. Bit-exact crypto round-trip:
//    - RFC 8439 ChaCha20 block + stream encrypt/decrypt round-trip + bundled
//      `core::cryptography::blake3` digest + constant-time tag comparison +
//      constant-time conditional buffer select + atomic key zeroization produce
//      bit-exact `Psi == Native(disable_all) == Native(full-opt)` with
//      `--every-validator` across all three composable optimization profiles.

use compiler::stage_validators::StageValidatorRequest;
use omega::build::{ProjectBuildRequest, build_project};
use optimization_selections::{Optimization, OptimizationExecutionPhase};
use platform_custody::temporary_directory::TemporaryDirectory;
use std::fmt::Write as _;
use std::path::Path;
use std::process::{Command, Stdio};
use target::TargetProfile;

#[derive(Clone, Copy)]
enum OptimizationProfile {
    FullPipeline,
    SelectedIncomingSlice,
    PreAllocationSlice,
}

fn is_structural_selected_lowering(optimization: Optimization) -> bool {
    matches!(
        optimization,
        Optimization::SelectedAcyclicCallInlining
            | Optimization::SelectedPackedVectorPromotion
            | Optimization::SelectedReductionReassociation
            | Optimization::SelectedLoopOptimization
            | Optimization::SelectedPressureAwareScheduling
            | Optimization::SelectedBoundedExactExtraction
            | Optimization::SelectedPlacementRevisiting
            | Optimization::SelectedExtendedSearchBudget
            | Optimization::SelectedRegionLookback
            | Optimization::SelectedScalarCleanup
    )
}

fn composable_full_opt_rules(
    target_profile: TargetProfile,
    profile: OptimizationProfile,
) -> Vec<Optimization> {
    let is_x86_64 = matches!(
        target_profile,
        TargetProfile::LinuxX64 | TargetProfile::MacosX64 | TargetProfile::WindowsX64
    );
    Optimization::ALL
        .into_iter()
        .filter(|optimization| {
            let phase = optimization.execution_phase();
            let phase_allowed = match profile {
                OptimizationProfile::FullPipeline => match phase {
                    OptimizationExecutionPhase::SelectedLowering => {
                        is_structural_selected_lowering(*optimization)
                    }
                    OptimizationExecutionPhase::PreAllocation => false,
                    _ => true,
                },
                OptimizationProfile::SelectedIncomingSlice => matches!(
                    phase,
                    OptimizationExecutionPhase::Psi
                        | OptimizationExecutionPhase::TargetOperations
                        | OptimizationExecutionPhase::SelectedLowering
                ),
                OptimizationProfile::PreAllocationSlice => matches!(
                    phase,
                    OptimizationExecutionPhase::Psi
                        | OptimizationExecutionPhase::TargetOperations
                        | OptimizationExecutionPhase::PreAllocation
                ),
            };
            if !phase_allowed {
                return false;
            }
            match optimization {
                Optimization::SharedEntryFixedViewCopyAfterCompareBeforeBranch
                | Optimization::ActiveResidentImmediateU64MultiUseRematerialization
                | Optimization::WasmPostLoweringOptimizations => false,
                Optimization::X86RelaxConditionalBranchesToRel8
                | Optimization::X86SelectXorZeroI64Materialization
                | Optimization::X86ScaledIndexedLoad
                | Optimization::X86ThreadDirectBranches
                | Optimization::X86ElideFallthroughJumps => is_x86_64,
                _ => true,
            }
        })
        .collect()
}

fn render_unit_build_file(
    product_name: &str,
    target_profile: TargetProfile,
    optimizations: &[Optimization],
) -> String {
    let target_name = target_profile.target_name();
    let mut text = format!(
        "use main.omg as app;\n\n\
         machine build(builder: @mutable BuildPlan) {{\n\
             builder.product = BuildProduct::Application {{ name: \"{product_name}\" }};\n\
             Build::bind(builder, {target_name}::ProgramEntry, |app|::main);\n"
    );
    for optimization in optimizations {
        let _ = writeln!(
            text,
            "    Optimizations::enable(@mutable builder.optimizations, Optimization::{});",
            optimization.build_case_name()
        );
    }
    text.push_str("}\n");
    text
}

fn host_out_stream_parts(
    host: TargetProfile,
) -> (
    &'static str,
    &'static str,
    &'static str,
    &'static str,
    &'static str,
) {
    match host {
        TargetProfile::WindowsX64 | TargetProfile::WindowsArm64 => (
            "",
            "",
            "machine write(fd: i32, byte: @u8, count: u32) -> i32 reaches |process_authority|::StandardOutput;",
            "let written: i32 = OutStream::write(1i32, @ascii, 1u32);",
            r#"|native|::ForeignBinding::DllImport { import: |native|::DllImport::PeByName { library: "msvcrt.dll", export: "_write" } }"#,
        ),
        TargetProfile::LinuxX64 => (
            "",
            "",
            "machine write(fd: i32, byte: @u8, count: u64) -> i64 reaches |process_authority|::StandardOutput;",
            "let written: i64 = OutStream::write(1i32, @ascii, 1u64);",
            r#"|native|::ForeignBinding::DllImport { import: |native|::DllImport::ElfVersioned { object: "libc.so.6", symbol: "write", version: "GLIBC_2.2.5" } }"#,
        ),
        TargetProfile::LinuxArm64 => (
            "",
            "",
            "machine write(fd: i32, byte: @u8, count: u64) -> i64 reaches |process_authority|::StandardOutput;",
            "let written: i64 = OutStream::write(1i32, @ascii, 1u64);",
            r#"|native|::ForeignBinding::DllImport { import: |native|::DllImport::ElfVersioned { object: "libc.so.6", symbol: "write", version: "GLIBC_2.17" } }"#,
        ),
        TargetProfile::MacosX64 | TargetProfile::MacosArm64 => (
            "",
            "",
            "machine write(fd: i32, byte: @u8, count: u64) -> i64 reaches |process_authority|::StandardOutput;",
            "let written: i64 = OutStream::write(1i32, @ascii, 1u64);",
            r#"|native|::ForeignBinding::DllImport { import: |native|::DllImport::MachODylibSymbol { install_name: "/usr/lib/libSystem.B.dylib", symbol: "_write" } }"#,
        ),
        other => panic!("unsupported host target for crypto suite: {other:?}"),
    }
}

fn render_stdout_build_file(
    product_name: &str,
    host: TargetProfile,
    optimizations: &[Optimization],
) -> String {
    let target_name = host.target_name();
    let (_, _, _, _, binding) = host_out_stream_parts(host);
    let mut text = format!(
        "use {{omega}}/language/core/process/external_binding.omg as native;\n\
         use main.omg as app;\n\n\
         machine build(builder: @mutable BuildPlan) {{\n\
             builder.product = BuildProduct::Application {{ name: \"{product_name}\" }};\n\
             Build::bind(builder, {target_name}::ProgramEntry, |app|::main);\n\
             Build::bind_native::<|app|::OutStream::write>(builder, {target_name}, {binding});\n"
    );
    for optimization in optimizations {
        let _ = writeln!(
            text,
            "    Optimizations::enable(@mutable builder.optimizations, Optimization::{});",
            optimization.build_case_name()
        );
    }
    text.push_str("}\n");
    text
}

fn build_with_every_validator(
    build_file: &Path,
    target_profile: TargetProfile,
    output_dir: &Path,
) -> std::path::PathBuf {
    let mut request = ProjectBuildRequest::new(build_file.to_path_buf())
        .staged_build(true)
        .target(target_profile)
        .build_dir(output_dir);
    request.stage_validators =
        StageValidatorRequest::from_exact_names(std::iter::empty(), true).expect("every validator");
    let built = build_project(&request).unwrap_or_else(|failure| {
        panic!(
            "build failed for {} ({}):\n{failure}",
            build_file.display(),
            target_profile.target_name()
        )
    });
    built
        .single_target()
        .and_then(|target_result| target_result.executable_path.as_deref())
        .expect("published native executable")
        .to_path_buf()
}

/// Extracts the user-code byte range `[0x1000 .. (e_entry - 0x400000)]` from a
/// published Omega Linux ELF64 executable (excluding the runtime `_start` stub).
fn extract_elf_user_code_bytes(executable_path: &Path) -> (usize, usize, Vec<u8>) {
    let image = std::fs::read(executable_path).expect("read published ELF executable");
    assert!(
        image.len() > 0x1000 && &image[0..4] == b"\x7fELF",
        "expected ELF64 image at {}",
        executable_path.display()
    );
    let entry_vaddr = u64::from_le_bytes(image[24..32].try_into().expect("ELF64 e_entry"));
    let base_vaddr = 0x0040_0000u64;
    assert!(
        entry_vaddr > base_vaddr + 0x1000,
        "unexpected ELF entry address 0x{entry_vaddr:x}"
    );
    let start_offset = 0x1000usize;
    let stop_offset = (entry_vaddr - base_vaddr) as usize;
    assert!(
        stop_offset <= image.len(),
        "entry offset 0x{stop_offset:x} exceeds image length 0x{:x}",
        image.len()
    );
    let user_bytes = image[start_offset..stop_offset].to_vec();
    (start_offset, stop_offset, user_bytes)
}

fn disassemble_x86_64_user_code(
    executable_path: &Path,
    start_offset: usize,
    stop_offset: usize,
) -> Option<String> {
    let output = Command::new("objdump")
        .args([
            "-D",
            "-b",
            "binary",
            "-m",
            "i386:x86-64",
            "-M",
            "intel",
            &format!("--start-address=0x{start_offset:x}"),
            &format!("--stop-address=0x{stop_offset:x}"),
        ])
        .arg(executable_path)
        .stdin(Stdio::null())
        .output()
        .ok()?;
    if !output.status.success() {
        return None;
    }
    Some(String::from_utf8_lossy(&output.stdout).into_owned())
}

fn disassemble_arm64_user_code(
    executable_path: &Path,
    start_offset: usize,
    stop_offset: usize,
) -> Option<String> {
    let output = Command::new("aarch64-linux-gnu-objdump")
        .args([
            "-D",
            "-b",
            "binary",
            "-m",
            "aarch64",
            &format!("--start-address=0x{start_offset:x}"),
            &format!("--stop-address=0x{stop_offset:x}"),
        ])
        .arg(executable_path)
        .stdin(Stdio::null())
        .output()
        .ok()?;
    if !output.status.success() {
        return None;
    }
    Some(String::from_utf8_lossy(&output.stdout).into_owned())
}

#[derive(Default, Debug)]
struct Arm64InstructionSummary {
    b_cond_eq_ne: usize,
    b_cond_other: usize,
    cbz_cbnz: usize,
    tbz_tbnz: usize,
    csel_count: usize,
    stlr_count: usize,
    stnp_count: usize,
}

fn inspect_arm64_instruction_words(user_bytes: &[u8]) -> Arm64InstructionSummary {
    assert_eq!(
        user_bytes.len() % 4,
        0,
        "AArch64 code size must be 4-byte aligned"
    );
    let mut summary = Arm64InstructionSummary::default();
    for &chunk in user_bytes.as_chunks::<4>().0 {
        let word = u32::from_le_bytes(chunk);
        // B.cond: 0101 0100 imm19 0 cond
        if (word & 0xFF00_0010) == 0x5400_0000 {
            let condition = word & 0xF;
            if condition == 0x0 || condition == 0x1 {
                summary.b_cond_eq_ne += 1;
            } else {
                summary.b_cond_other += 1;
            }
        }
        // CBZ / CBNZ: sf 011 010 op imm19 Rt
        if (word & 0x7E00_0000) == 0x3400_0000 {
            summary.cbz_cbnz += 1;
        }
        // TBZ / TBNZ: b5 011 011 op b40 imm14 Rt
        if (word & 0x7E00_0000) == 0x3600_0000 {
            summary.tbz_tbnz += 1;
        }
        // CSEL: sf 0 0 11010100 Rm cond 0 0 Rn Rd
        if (word & 0x7FE0_0C00) == 0x1A80_0000 {
            summary.csel_count += 1;
        }
        // STLR (64-bit / 32-bit / 8-bit): size 00 1000 100 11111 111111 Rn Rt
        if (word & 0x3FFF_FC00) == 0x089F_FC00 {
            summary.stlr_count += 1;
        }
        // STNP (64-bit GPR: 0xA800_0000, 64-bit SIMD D: 0x6C00_0000, 128-bit SIMD Q: 0xAC00_0000)
        // A paired 128-bit Q `stnp` clears 32 bytes (two 16-byte chunks).
        if (word & 0xFFC0_0000) == 0xA800_0000 || (word & 0xFFC0_0000) == 0x6C00_0000 {
            summary.stnp_count += 1;
        } else if (word & 0xFFC0_0000) == 0xAC00_0000 {
            summary.stnp_count += 2;
        }
    }
    summary
}

fn collect_x86_64_mnemonics(disassembly: &str) -> Vec<String> {
    let mut mnemonics = Vec::new();
    for line in disassembly.lines() {
        let mut parts = line.split('\t');
        let _address = parts.next();
        let _hex = parts.next();
        let Some(instruction_text) = parts.next() else {
            continue;
        };
        let Some(mnemonic) = instruction_text.split_whitespace().next() else {
            continue;
        };
        mnemonics.push(mnemonic.to_owned());
    }
    mnemonics
}

fn is_x86_64_conditional_branch(mnemonic: &str) -> bool {
    matches!(
        mnemonic,
        "je" | "jne"
            | "jz"
            | "jnz"
            | "ja"
            | "jae"
            | "jb"
            | "jbe"
            | "jg"
            | "jge"
            | "jl"
            | "jle"
            | "js"
            | "jns"
            | "jo"
            | "jno"
            | "jp"
            | "jnp"
            | "jcxz"
            | "jecxz"
            | "jrcxz"
    )
}

fn is_x86_64_equality_branch(mnemonic: &str) -> bool {
    matches!(mnemonic, "je" | "jne" | "jz" | "jnz")
}

#[test]
fn crypto_ct_branchless_preservation_x86_64_and_arm64() {
    let scratch = TemporaryDirectory::create("gg-crypto-ct-branchless", false)
        .expect("create scratch directory");
    let root = scratch.path();

    // Part A: Pure straight-line constant-time primitives (ZERO loops, ZERO
    // conditional branches allowed anywhere in the user code segment).
    let straight_line_source = r#"use {omega}/language/core/numeric/numeric_policy.omg;

machine wrap_sub_u64(left: u64, right: u64) -> u64 {
    let wrapped_left: u64 in |numeric_policy|::Wrapping = left as + |numeric_policy|::Wrapping;
    let wrapped_right: u64 in |numeric_policy|::Wrapping = right as + |numeric_policy|::Wrapping;
    (wrapped_left - wrapped_right) as - |numeric_policy|::Wrapping
}

machine ct_select_u64(mask: u64, left: u64, right: u64) -> u64 {
    (mask & left) | (~mask & right)
}

machine ct_select_u8(mask: u8, left: u8, right: u8) -> u8 {
    (mask & left) | (~mask & right)
}

machine ct_eq_mask_u64(left: u64, right: u64) -> u64 {
    let diff: u64 = left ^ right;
    let neg_diff: u64 = wrap_sub_u64(0u64, diff);
    let nonzero_bit: u64 = (diff | neg_diff) >> 63u64;
    wrap_sub_u64(nonzero_bit, 1u64)
}

machine ct_is_zero_u8_mask(value: u8) -> u8 {
    let widened: u64 = value as u64;
    let neg_val: u64 = wrap_sub_u64(0u64, widened);
    let nonzero_bit: u64 = (widened | neg_val) >> 63u64;
    (wrap_sub_u64(nonzero_bit, 1u64) & 255u64) as u8
}

machine ct_match_if_converted_mask(ct_diff: u8) -> u8 {
    transition ct_diff == 0u8 {
        true -> 255u8,
        false -> 0u8,
    }
}

public machine main() {
    let mask_a: u64 = ct_eq_mask_u64(0x1122334455667788u64, 0x1122334455667788u64);
    let mask_b: u64 = ct_eq_mask_u64(0x1122334455667788u64, 0x1122334455667789u64);
    let chosen_a: u64 = ct_select_u64(mask_a, 0xAAAAAAAAAAAAAAAAu64, 0x5555555555555555u64);
    let chosen_b: u64 = ct_select_u64(mask_b, 0xAAAAAAAAAAAAAAAAu64, 0x5555555555555555u64);
    let zero_mask: u8 = ct_is_zero_u8_mask(((chosen_a ^ chosen_b) & 255u64) as u8);
    // Keep the comparison observable even when earlier passes fold the literal masks.
    mutable sink: [AtomicU64; 1];
    sink[0].store(zero_mask as u64, Publish);
    let observed: u8 = (sink[0].load(Receive) & 255u64) as u8;
    let if_conv_mask: u8 = ct_match_if_converted_mask(observed);
    let final_byte: u8 = ct_select_u8(if_conv_mask, 0x33u8, 0xCCu8);
    sink[0].store((final_byte as u64) ^ chosen_a ^ chosen_b, NoOrdering);
}
"#;

    let straight_dir = root.join("straight_line");
    std::fs::create_dir_all(&straight_dir).unwrap();
    std::fs::write(straight_dir.join("main.omg"), straight_line_source).unwrap();

    for target_profile in [TargetProfile::LinuxX64, TargetProfile::LinuxArm64] {
        // Test WITHOUT inlining so every individual CT helper is emitted as its
        // own function AND WITH full pipeline (including inlining).
        for keep_separate_functions in [true, false] {
            let mut optimizations =
                composable_full_opt_rules(target_profile, OptimizationProfile::FullPipeline);
            if keep_separate_functions {
                optimizations.retain(|opt| *opt != Optimization::SelectedAcyclicCallInlining);
            }
            let suffix = if keep_separate_functions {
                "separate"
            } else {
                "inlined"
            };
            let build_file = straight_dir.join(format!(
                "build_{}_{suffix}.omg",
                target_profile.target_name()
            ));
            std::fs::write(
                &build_file,
                render_unit_build_file("ct_straight_line", target_profile, &optimizations),
            )
            .unwrap();
            let out_dir =
                straight_dir.join(format!("out_{}_{suffix}", target_profile.target_name()));
            let exe_path = build_with_every_validator(&build_file, target_profile, &out_dir);
            let (start_offset, stop_offset, user_bytes) = extract_elf_user_code_bytes(&exe_path);

            match target_profile {
                TargetProfile::LinuxArm64 => {
                    let summary = inspect_arm64_instruction_words(&user_bytes);
                    assert_eq!(
                        summary.b_cond_eq_ne
                            + summary.b_cond_other
                            + summary.cbz_cbnz
                            + summary.tbz_tbnz,
                        0,
                        "ARM64 straight-line CT code ({suffix}) introduced conditional branch(es): {summary:?}"
                    );
                    if keep_separate_functions {
                        assert!(
                            summary.csel_count >= 1,
                            "expected `if_convert` to emit `csel` for ct_match_if_converted_mask on ARM64: {summary:?}"
                        );
                    }
                    if let Some(disasm) =
                        disassemble_arm64_user_code(&exe_path, start_offset, stop_offset)
                    {
                        assert!(
                            !disasm.contains("\tcbz\t")
                                && !disasm.contains("\tcbnz\t")
                                && !disasm.contains("\tb.eq\t")
                                && !disasm.contains("\tb.ne\t"),
                            "ARM64 objdump showed secret-dependent branch ({suffix}):\n{disasm}"
                        );
                    }
                }
                TargetProfile::LinuxX64 => {
                    if let Some(disasm) =
                        disassemble_x86_64_user_code(&exe_path, start_offset, stop_offset)
                    {
                        let mnemonics = collect_x86_64_mnemonics(&disasm);
                        let branches: Vec<&str> = mnemonics
                            .iter()
                            .map(String::as_str)
                            .filter(|mnemonic| is_x86_64_conditional_branch(mnemonic))
                            .collect();
                        assert!(
                            branches.is_empty(),
                            "x86-64 straight-line CT code ({suffix}) introduced conditional branch(es) {branches:?}:\n{disasm}"
                        );
                        if keep_separate_functions {
                            assert!(
                                mnemonics
                                    .iter()
                                    .any(|mnemonic| mnemonic.starts_with("cmov")),
                                "expected `if_convert` to emit `cmov*` for ct_match_if_converted_mask on x86-64:\n{disasm}"
                            );
                        }
                    }
                }
                _ => unreachable!(),
            }
        }
    }

    // Part B: Bounded-loop constant-time compare (`acc |= a[i] ^ b[i]`) and
    // constant-time buffer select (`(mask & a[i]) | (~mask & b[i])`).
    let loop_source = r#"machine ct_compare_32(left: @[u8; 32], right: @[u8; 32]) -> u8 {
    ct_compare_32_loop(left, right, 0u64, 0u8)
}

machine ct_compare_32_loop(left: @[u8; 32], right: @[u8; 32], byte_index: u64, acc: u8) -> u8
    requires byte_index <= 32u64
    terminates by 32u64 - byte_index
{
    transition byte_index < 32u64 {
        true -> ct_compare_32_loop_advance(left, right, byte_index, acc),
        false -> acc
    }

    machine ct_compare_32_loop_advance(left: @[u8; 32], right: @[u8; 32], byte_index: u64, acc: u8) -> u8
    requires byte_index <= 32u64
    terminates by 32u64 - byte_index
        requires byte_index < 32u64 {
            let next_acc: u8 = acc | (left[byte_index] ^ right[byte_index]);
            ct_compare_32_loop(left, right, byte_index + 1u64, next_acc)
        }
}

machine ct_select_buf32(mask: u8, left: @[u8; 32], right: @[u8; 32], output: @mutable [u8; 32]) {
    ct_select_buf32_loop(mask, left, right, output, 0u64);
}

machine ct_select_buf32_loop(
    mask: u8,
    left: @[u8; 32],
    right: @[u8; 32],
    output: @mutable [u8; 32],
    byte_index: u64
)
    requires byte_index <= 32u64
    terminates by 32u64 - byte_index
{
    transition byte_index < 32u64 {
        true -> ct_select_buf32_loop_advance(mask, left, right, output, byte_index),
        false -> {}
    }

    machine ct_select_buf32_loop_advance(mask: u8, left: @[u8; 32], right: @[u8; 32], output: @mutable [u8; 32], byte_index: u64)
    requires byte_index <= 32u64
    terminates by 32u64 - byte_index
        requires byte_index < 32u64 {
            output[byte_index] = (mask & left[byte_index]) | (~mask & right[byte_index]);
            ct_select_buf32_loop(mask, left, right, output, byte_index + 1u64)
        }
}

public machine main() {
    mutable left_buf: [u8; 32];
    mutable right_buf: [u8; 32];
    mutable selected_buf: [u8; 32];
    left_buf[7] = 0x42u8;
    right_buf[7] = 0x43u8;
    let diff_acc: u8 = ct_compare_32(@left_buf, @right_buf);
    ct_select_buf32(0xFFu8, @left_buf, @right_buf, @mutable selected_buf);
    mutable sink: [AtomicU64; 1];
    sink[0].store((diff_acc as u64) ^ (selected_buf[7] as u64), NoOrdering);
}
"#;

    let loop_dir = root.join("ct_loops");
    std::fs::create_dir_all(&loop_dir).unwrap();
    std::fs::write(loop_dir.join("main.omg"), loop_source).unwrap();

    for target_profile in [TargetProfile::LinuxX64, TargetProfile::LinuxArm64] {
        let optimizations =
            composable_full_opt_rules(target_profile, OptimizationProfile::FullPipeline);
        let build_file = loop_dir.join(format!("build_{}.omg", target_profile.target_name()));
        std::fs::write(
            &build_file,
            render_unit_build_file("ct_loops", target_profile, &optimizations),
        )
        .unwrap();
        let out_dir = loop_dir.join(format!("out_{}", target_profile.target_name()));
        let exe_path = build_with_every_validator(&build_file, target_profile, &out_dir);
        let (start_offset, stop_offset, user_bytes) = extract_elf_user_code_bytes(&exe_path);

        match target_profile {
            TargetProfile::LinuxArm64 => {
                let summary = inspect_arm64_instruction_words(&user_bytes);
                assert_eq!(
                    summary.b_cond_eq_ne + summary.cbz_cbnz + summary.tbz_tbnz,
                    0,
                    "ARM64 CT loop code introduced secret-dependent equality/zero branch: {summary:?}"
                );
            }
            TargetProfile::LinuxX64 => {
                if let Some(disasm) =
                    disassemble_x86_64_user_code(&exe_path, start_offset, stop_offset)
                {
                    let mnemonics = collect_x86_64_mnemonics(&disasm);
                    let eq_branches: Vec<&str> = mnemonics
                        .iter()
                        .map(String::as_str)
                        .filter(|mnemonic| is_x86_64_equality_branch(mnemonic))
                        .collect();
                    assert!(
                        eq_branches.is_empty(),
                        "x86-64 CT loop code introduced secret-dependent equality branch(es) {eq_branches:?}:\n{disasm}"
                    );
                }
            }
            _ => unreachable!(),
        }
    }
}

#[test]
fn crypto_secret_zeroization_non_dse_x86_64_and_arm64() {
    let scratch = TemporaryDirectory::create("gg-crypto-zeroize-non-dse", false)
        .expect("create scratch directory");
    let root = scratch.path();

    // Case 1: 64-byte secret key stored in `[AtomicU64; 8]`, cleared before
    // function exit via an inlined helper using `AtomicU64::store(0u64, Publish)`.
    // Full optimizations (including `SelectedAcyclicCallInlining` and
    // `SelectedScalarCleanup` / `eliminate_dead_local_stores_cfg`) MUST preserve
    // all 8 clearing stores.
    let atomic_zeroize_source = r#"machine zeroize_atomic_key64(key: @mutable [AtomicU64; 8]) {
    key[0].store(0u64, Publish);
    key[1].store(0u64, Publish);
    key[2].store(0u64, Publish);
    key[3].store(0u64, Publish);
    key[4].store(0u64, Publish);
    key[5].store(0u64, Publish);
    key[6].store(0u64, Publish);
    key[7].store(0u64, Publish);
}

machine use_secret_atomic_key64(seed: u64) -> u64 {
    mutable secret_key: [AtomicU64; 8];
    secret_key[0].store(seed ^ 0x1111111111111111u64, Publish);
    secret_key[1].store(seed ^ 0x2222222222222222u64, Publish);
    secret_key[2].store(seed ^ 0x3333333333333333u64, Publish);
    secret_key[3].store(seed ^ 0x4444444444444444u64, Publish);
    let digest: u64 = secret_key[0].load(Receive)
        ^ secret_key[1].load(Receive)
        ^ secret_key[2].load(Receive)
        ^ secret_key[3].load(Receive);
    zeroize_atomic_key64(@mutable secret_key);
    digest
}

public machine main() {
    let result: u64 = use_secret_atomic_key64(0xCAFEBABE12345678u64);
    mutable sink: [AtomicU64; 1];
    sink[0].store(result, NoOrdering);
}
"#;

    let atomic_dir = root.join("atomic_zeroize");
    std::fs::create_dir_all(&atomic_dir).unwrap();
    std::fs::write(atomic_dir.join("main.omg"), atomic_zeroize_source).unwrap();

    for target_profile in [TargetProfile::LinuxX64, TargetProfile::LinuxArm64] {
        let optimizations =
            composable_full_opt_rules(target_profile, OptimizationProfile::FullPipeline);
        let build_file = atomic_dir.join(format!("build_{}.omg", target_profile.target_name()));
        std::fs::write(
            &build_file,
            render_unit_build_file("zeroize_atomic", target_profile, &optimizations),
        )
        .unwrap();
        let out_dir = atomic_dir.join(format!("out_{}", target_profile.target_name()));
        let exe_path = build_with_every_validator(&build_file, target_profile, &out_dir);
        let (start_offset, stop_offset, user_bytes) = extract_elf_user_code_bytes(&exe_path);

        // 4 initial secret stores + 8 zeroize stores + 1 sink store = 13 atomic stores.
        match target_profile {
            TargetProfile::LinuxArm64 => {
                let summary = inspect_arm64_instruction_words(&user_bytes);
                assert!(
                    summary.stlr_count >= 13,
                    "expected >= 13 `stlr` instructions (4 secret + 8 zeroize + 1 sink) preserved on ARM64, found {}: {summary:?}",
                    summary.stlr_count
                );
            }
            TargetProfile::LinuxX64 => {
                if let Some(disasm) =
                    disassemble_x86_64_user_code(&exe_path, start_offset, stop_offset)
                {
                    let mnemonics = collect_x86_64_mnemonics(&disasm);
                    let mfence_count = mnemonics
                        .iter()
                        .filter(|mnemonic| *mnemonic == "mfence")
                        .count();
                    assert!(
                        mfence_count >= 13,
                        "expected >= 13 atomic store `mfence` barriers (4 secret + 8 zeroize + 1 sink) preserved on x86-64, found {mfence_count}:\n{disasm}"
                    );
                }
            }
            _ => unreachable!(),
        }
    }

    // Case 2: 64-byte local `[u8; 64]` secret buffer cleared via streaming
    // non-temporal stores (`|cache_memory|::store_stream_u8x16`).
    let stream_zeroize_source = r#"use {omega}/language/core/hardware/cache_memory.omg;

public machine main() {
    mutable secret_chunk0: [u8; 16];
    mutable secret_chunk1: [u8; 16];
    mutable secret_chunk2: [u8; 16];
    mutable secret_chunk3: [u8; 16];
    secret_chunk0[0] = 0xAAu8;
    secret_chunk1[0] = 0xBBu8;
    secret_chunk2[0] = 0xCCu8;
    secret_chunk3[0] = 0xDDu8;
    let digest: u8 = secret_chunk0[0] ^ secret_chunk1[0] ^ secret_chunk2[0] ^ secret_chunk3[0];
    let zeros: [u8; 16];
    |cache_memory|::store_stream_u8x16(@mutable secret_chunk0, @zeros);
    |cache_memory|::store_stream_u8x16(@mutable secret_chunk1, @zeros);
    |cache_memory|::store_stream_u8x16(@mutable secret_chunk2, @zeros);
    |cache_memory|::store_stream_u8x16(@mutable secret_chunk3, @zeros);
    mutable sink: [AtomicU64; 1];
    sink[0].store(digest as u64, NoOrdering);
}
"#;

    let stream_dir = root.join("stream_zeroize");
    std::fs::create_dir_all(&stream_dir).unwrap();
    std::fs::write(stream_dir.join("main.omg"), stream_zeroize_source).unwrap();

    for target_profile in [TargetProfile::LinuxX64, TargetProfile::LinuxArm64] {
        let optimizations =
            composable_full_opt_rules(target_profile, OptimizationProfile::FullPipeline);
        let build_file = stream_dir.join(format!("build_{}.omg", target_profile.target_name()));
        std::fs::write(
            &build_file,
            render_unit_build_file("zeroize_stream", target_profile, &optimizations),
        )
        .unwrap();
        let out_dir = stream_dir.join(format!("out_{}", target_profile.target_name()));
        let exe_path = build_with_every_validator(&build_file, target_profile, &out_dir);
        let (start_offset, stop_offset, user_bytes) = extract_elf_user_code_bytes(&exe_path);

        match target_profile {
            TargetProfile::LinuxArm64 => {
                let summary = inspect_arm64_instruction_words(&user_bytes);
                assert!(
                    summary.stnp_count >= 4,
                    "expected >= 4 `stnp` non-temporal clearing stores preserved on ARM64, found {}: {summary:?}",
                    summary.stnp_count
                );
            }
            TargetProfile::LinuxX64 => {
                if let Some(disasm) =
                    disassemble_x86_64_user_code(&exe_path, start_offset, stop_offset)
                {
                    let mnemonics = collect_x86_64_mnemonics(&disasm);
                    let movntdq_count = mnemonics
                        .iter()
                        .filter(|mnemonic| *mnemonic == "movntdq")
                        .count();
                    assert!(
                        movntdq_count >= 4,
                        "expected >= 4 `movntdq` non-temporal clearing stores preserved on x86-64, found {movntdq_count}:\n{disasm}"
                    );
                }
            }
            _ => unreachable!(),
        }
    }
}

#[test]
fn crypto_bit_exact_chacha20_blake3_ct_roundtrip() {
    let host = TargetProfile::host();
    let scratch = TemporaryDirectory::create("gg-crypto-chacha20-blake3-rt", false)
        .expect("create scratch directory");
    let root = scratch.path();

    // RFC 8439 Section 2.3.2 ChaCha20 block + stream encrypt/decrypt round-trip
    // + bundled BLAKE3 digest + constant-time tag verify + constant-time buffer
    // select + atomic 64-byte key zeroization.
    let (abi_imports, trait_super, write_sig, write_call, _) = host_out_stream_parts(host);
    let main_source = format!(
        r#"{abi_imports}use {{omega}}/language/core/authority/process_authority.omg;
use {{omega}}/language/core/cryptography/blake3.omg as blake3;
use {{omega}}/language/core/numeric/numeric_policy.omg;

boundary trait OutStream {trait_super} {{
    {write_sig}
}}
"#
    ) + r#"

machine wrap_add_u32(left: u32, right: u32) -> u32 {
    let wl: u32 in |numeric_policy|::Wrapping = left as + |numeric_policy|::Wrapping;
    let wr: u32 in |numeric_policy|::Wrapping = right as + |numeric_policy|::Wrapping;
    (wl + wr) as - |numeric_policy|::Wrapping
}

machine rotl32(value: u32, shift: u32) -> u32
    requires shift > 0u32 && shift < 32u32
{
    let wrapped_value: u32 in |numeric_policy|::Wrapping = value as + |numeric_policy|::Wrapping;
    let left_part: u32 = (wrapped_value << shift) as - |numeric_policy|::Wrapping;
    left_part | (value >> (32u32 - shift))
}

machine load_u32_le(bytes: @[u8], offset: u64) -> u32
    requires bytes.length >= 4u64 && offset <= bytes.length - 4u64
{
    (bytes[offset] as u32)
        | ((bytes[offset + 1u64] as u32) << 8u32)
        | ((bytes[offset + 2u64] as u32) << 16u32)
        | ((bytes[offset + 3u64] as u32) << 24u32)
}

machine store_u32_le(output: @mutable [u8; 64], offset: u64, word: u32)
    requires offset <= 60u64
{
    output[offset] = (word & 255u32) as u8;
    output[offset + 1u64] = ((word >> 8u32) & 255u32) as u8;
    output[offset + 2u64] = ((word >> 16u32) & 255u32) as u8;
    output[offset + 3u64] = ((word >> 24u32) & 255u32) as u8;
}

machine chacha_quarter_round(
    state: @mutable [u32; 16],
    index_a: u64,
    index_b: u64,
    index_c: u64,
    index_d: u64
)
    requires index_a < 16u64 && index_b < 16u64 && index_c < 16u64 && index_d < 16u64
{
    mutable word_a: u32 = state[index_a];
    mutable word_b: u32 = state[index_b];
    mutable word_c: u32 = state[index_c];
    mutable word_d: u32 = state[index_d];

    word_a = wrap_add_u32(word_a, word_b);
    word_d = rotl32(word_d ^ word_a, 16u32);
    word_c = wrap_add_u32(word_c, word_d);
    word_b = rotl32(word_b ^ word_c, 12u32);
    word_a = wrap_add_u32(word_a, word_b);
    word_d = rotl32(word_d ^ word_a, 8u32);
    word_c = wrap_add_u32(word_c, word_d);
    word_b = rotl32(word_b ^ word_c, 7u32);

    state[index_a] = word_a;
    state[index_b] = word_b;
    state[index_c] = word_c;
    state[index_d] = word_d;
}

machine chacha20_double_rounds(state: @mutable [u32; 16], round_index: u64)
    requires round_index <= 10u64
    terminates by 10u64 - round_index
{
    transition round_index < 10u64 {
        true -> chacha20_double_rounds_advance(state, round_index),
        false -> {}
    }

    machine chacha20_double_rounds_advance(state: @mutable [u32; 16], round_index: u64)
    requires round_index <= 10u64
    terminates by 10u64 - round_index
        requires round_index < 10u64 {
            chacha_quarter_round(state, 0u64, 4u64, 8u64, 12u64);
            chacha_quarter_round(state, 1u64, 5u64, 9u64, 13u64);
            chacha_quarter_round(state, 2u64, 6u64, 10u64, 14u64);
            chacha_quarter_round(state, 3u64, 7u64, 11u64, 15u64);
            chacha_quarter_round(state, 0u64, 5u64, 10u64, 15u64);
            chacha_quarter_round(state, 1u64, 6u64, 11u64, 12u64);
            chacha_quarter_round(state, 2u64, 7u64, 8u64, 13u64);
            chacha_quarter_round(state, 3u64, 4u64, 9u64, 14u64);
            chacha20_double_rounds(state, round_index + 1u64)
        }
}

machine copy_u32_16(source: @[u32; 16], destination: @mutable [u32; 16], word_index: u64)
    requires word_index <= 16u64
    terminates by 16u64 - word_index
{
    transition word_index < 16u64 {
        true -> copy_u32_16_advance(source, destination, word_index),
        false -> {}
    }

    machine copy_u32_16_advance(source: @[u32; 16], destination: @mutable [u32; 16], word_index: u64)
    requires word_index <= 16u64
    terminates by 16u64 - word_index
        requires word_index < 16u64 {
            destination[word_index] = source[word_index];
            copy_u32_16(source, destination, word_index + 1u64)
        }
}

machine finalize_chacha_block(
    initial_state: @[u32; 16],
    working_state: @[u32; 16],
    output: @mutable [u8; 64],
    word_index: u64
)
    requires word_index <= 16u64
    terminates by 16u64 - word_index
{
    transition word_index < 16u64 {
        true -> finalize_chacha_block_advance(initial_state, working_state, output, word_index),
        false -> {}
    }

    machine finalize_chacha_block_advance(initial_state: @[u32; 16], working_state: @[u32; 16], output: @mutable [u8; 64], word_index: u64)
    requires word_index <= 16u64
    terminates by 16u64 - word_index
        requires word_index < 16u64 {
            let sum_word: u32 = wrap_add_u32(working_state[word_index], initial_state[word_index]);
            store_u32_le(output, word_index * 4u64, sum_word);
            finalize_chacha_block(initial_state, working_state, output, word_index + 1u64)
        }
}

machine chacha20_block(
    key: @[u8; 32],
    counter: u32,
    nonce: @[u8; 12],
    output: @mutable [u8; 64]
) {
    mutable initial_state: [u32; 16];
    initial_state[0] = 0x61707865u32;
    initial_state[1] = 0x3320646eu32;
    initial_state[2] = 0x79622d32u32;
    initial_state[3] = 0x6b206574u32;
    initial_state[4] = load_u32_le(@key[..], 0u64);
    initial_state[5] = load_u32_le(@key[..], 4u64);
    initial_state[6] = load_u32_le(@key[..], 8u64);
    initial_state[7] = load_u32_le(@key[..], 12u64);
    initial_state[8] = load_u32_le(@key[..], 16u64);
    initial_state[9] = load_u32_le(@key[..], 20u64);
    initial_state[10] = load_u32_le(@key[..], 24u64);
    initial_state[11] = load_u32_le(@key[..], 28u64);
    initial_state[12] = counter;
    initial_state[13] = load_u32_le(@nonce[..], 0u64);
    initial_state[14] = load_u32_le(@nonce[..], 4u64);
    initial_state[15] = load_u32_le(@nonce[..], 8u64);

    mutable working_state: [u32; 16];
    copy_u32_16(@initial_state, @mutable working_state, 0u64);
    chacha20_double_rounds(@mutable working_state, 0u64);
    finalize_chacha_block(@initial_state, @working_state, output, 0u64);
}

machine ct_compare_32(left: @[u8; 32], right: @[u8; 32], byte_index: u64, acc: u8) -> u8
    requires byte_index <= 32u64
    terminates by 32u64 - byte_index
{
    transition byte_index < 32u64 {
        true -> ct_compare_32(left, right, byte_index + 1u64, acc | (left[byte_index] ^ right[byte_index])),
        false -> acc
    }
}

machine ct_select_32(
    mask: u8,
    left: @[u8; 32],
    right: @[u8; 32],
    output: @mutable [u8; 32],
    byte_index: u64
)
    requires byte_index <= 32u64
    terminates by 32u64 - byte_index
{
    transition byte_index < 32u64 {
        true -> ct_select_32_advance(mask, left, right, output, byte_index),
        false -> {}
    }

    machine ct_select_32_advance(mask: u8, left: @[u8; 32], right: @[u8; 32], output: @mutable [u8; 32], byte_index: u64)
    requires byte_index <= 32u64
    terminates by 32u64 - byte_index
        requires byte_index < 32u64 {
            output[byte_index] = (mask & left[byte_index]) | (~mask & right[byte_index]);
            ct_select_32(mask, left, right, output, byte_index + 1u64)
        }
}

machine xor_bytes_64(
    left: @[u8; 64],
    right: @[u8; 64],
    output: @mutable [u8; 64],
    byte_index: u64
)
    requires byte_index <= 64u64
    terminates by 64u64 - byte_index
{
    transition byte_index < 64u64 {
        true -> xor_bytes_64_advance(left, right, output, byte_index),
        false -> {}
    }

    machine xor_bytes_64_advance(left: @[u8; 64], right: @[u8; 64], output: @mutable [u8; 64], byte_index: u64)
    requires byte_index <= 64u64
    terminates by 64u64 - byte_index
        requires byte_index < 64u64 {
            output[byte_index] = left[byte_index] ^ right[byte_index];
            xor_bytes_64(left, right, output, byte_index + 1u64)
        }
}

machine fill_sequential_32(buffer: @mutable [u8; 32], byte_index: u64)
    requires byte_index <= 32u64
    terminates by 32u64 - byte_index
{
    transition byte_index < 32u64 {
        true -> fill_sequential_32_advance(buffer, byte_index),
        false -> {}
    }

    machine fill_sequential_32_advance(buffer: @mutable [u8; 32], byte_index: u64)
    requires byte_index <= 32u64
    terminates by 32u64 - byte_index
        requires byte_index < 32u64 {
            buffer[byte_index] = byte_index as u8;
            fill_sequential_32(buffer, byte_index + 1u64)
        }
}

machine fill_plaintext_64(buffer: @mutable [u8; 64], byte_index: u64)
    requires byte_index <= 64u64
    terminates by 64u64 - byte_index
{
    transition byte_index < 64u64 {
        true -> fill_plaintext_64_advance(buffer, byte_index),
        false -> {}
    }

    machine fill_plaintext_64_advance(buffer: @mutable [u8; 64], byte_index: u64)
    requires byte_index <= 64u64
    terminates by 64u64 - byte_index
        requires byte_index < 64u64 {
            buffer[byte_index] = ((byte_index * 3u64 + 7u64) & 255u64) as u8;
            fill_plaintext_64(buffer, byte_index + 1u64)
        }
}

machine zeroize_atomic_secret(secret_words: @mutable [AtomicU64; 8]) {
    secret_words[0].store(0u64, Publish);
    secret_words[1].store(0u64, Publish);
    secret_words[2].store(0u64, Publish);
    secret_words[3].store(0u64, Publish);
    secret_words[4].store(0u64, Publish);
    secret_words[5].store(0u64, Publish);
    secret_words[6].store(0u64, Publish);
    secret_words[7].store(0u64, Publish);
}

machine emit_hex_nibble(nibble: u8)
    requires nibble < 16u8
    reaches |process_authority|::StandardOutput
{
    let ascii: u8 = match nibble < 10u8 {
        true -> 48u8 + nibble,
        false -> 87u8 + nibble,
    };
    __WRITE_CALL__
}

machine emit_hex_byte(byte: u8) reaches |process_authority|::StandardOutput {
    emit_hex_nibble((byte >> 4u8) & 15u8);
    emit_hex_nibble(byte & 15u8);
}

machine emit_hex_slice(bytes: @[u8], byte_index: u64)
    requires byte_index <= bytes.length
    reaches |process_authority|::StandardOutput
    terminates by bytes.length - byte_index
{
    transition byte_index < bytes.length {
        true -> emit_hex_slice_advance(bytes, byte_index),
        false -> {}
    }

    machine emit_hex_slice_advance(bytes: @[u8], byte_index: u64)
    requires byte_index <= bytes.length
    reaches |process_authority|::StandardOutput
    terminates by bytes.length - byte_index
        requires byte_index < bytes.length {
            emit_hex_byte(bytes[byte_index]);
            emit_hex_slice(bytes, byte_index + 1u64)
        }
}

public machine main() reaches |process_authority|::StandardOutput {
    // RFC 8439 Section 2.3.2 test vector key = 00:01:...:1f, counter = 1,
    // nonce = 00:00:00:09:00:00:00:4a:00:00:00:00.
    mutable key: [u8; 32];
    fill_sequential_32(@mutable key, 0u64);
    mutable nonce: [u8; 12];
    nonce[3] = 0x09u8;
    nonce[7] = 0x4au8;

    mutable keystream: [u8; 64];
    chacha20_block(@key, 1u32, @nonce, @mutable keystream);

    // Encrypt and decrypt round-trip.
    mutable plaintext: [u8; 64];
    fill_plaintext_64(@mutable plaintext, 0u64);
    mutable ciphertext: [u8; 64];
    mutable recovered: [u8; 64];
    xor_bytes_64(@plaintext, @keystream, @mutable ciphertext, 0u64);
    xor_bytes_64(@ciphertext, @keystream, @mutable recovered, 0u64);

    // BLAKE3 digest of ciphertext and recovered plaintext.
    let ct_digest: [u8; 32] = |blake3|::hash_slice(@ciphertext[..]);
    let pt_digest: [u8; 32] = |blake3|::hash_slice(@plaintext[..]);
    let rec_digest: [u8; 32] = |blake3|::hash_slice(@recovered[..]);

    // Constant-time compare: equal digests -> 0, flipped bit -> nonzero.
    let eq_diff: u8 = ct_compare_32(@pt_digest, @rec_digest, 0u64, 0u8);
    mutable tampered_digest: [u8; 32];
    ct_select_32(0xFFu8, @rec_digest, @ct_digest, @mutable tampered_digest, 0u64);
    tampered_digest[31] = tampered_digest[31] ^ 0x01u8;
    let neq_diff: u8 = ct_compare_32(@pt_digest, @tampered_digest, 0u64, 0u8);

    // Atomic secret key zeroization check.
    mutable secret_words: [AtomicU64; 8];
    secret_words[0].store(0x0123456789ABCDEFu64, Publish);
    let _loaded: u64 = secret_words[0].load(Receive);
    zeroize_atomic_secret(@mutable secret_words);
    let after_zeroize: u64 = secret_words[0].load(Receive);

    // Emit RFC 8439 keystream[0..16] + BLAKE3(ciphertext) + CT diff + zeroize byte.
    emit_hex_slice(@keystream[0..16], 0u64);
    emit_hex_slice(@ct_digest[..], 0u64);
    emit_hex_byte(eq_diff);
    emit_hex_byte(neq_diff);
    emit_hex_byte((after_zeroize & 255u64) as u8);
}
"#;

    let written_stmt = write_call;
    let main_source = main_source.replace("__WRITE_CALL__", written_stmt);
    std::fs::write(root.join("main.omg"), &main_source).unwrap();
    let build_noopt = render_stdout_build_file("crypto_rt_noopt", host, &[]);
    std::fs::write(root.join("build_noopt.omg"), &build_noopt).unwrap();

    let library_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../source/library");

    // Leg 1: Unoptimized Psi execution via `omega run`.
    let psi_output = Command::new(env!("CARGO_BIN_EXE_omega"))
        .args(["run", "build_noopt.omg"])
        .current_dir(root)
        .env("OMEGA_LIBRARY_ROOT", &library_root)
        .stdin(Stdio::null())
        .output()
        .expect("run omega Psi");
    assert!(
        psi_output.status.success(),
        "Psi execution failed: stderr={}",
        String::from_utf8_lossy(&psi_output.stderr)
    );
    let psi_stdout = String::from_utf8(psi_output.stdout).expect("Psi stdout utf8");

    // Verify RFC 8439 Section 2.3.2 first 16 keystream bytes:
    // 10 f1 e7 e4 d1 3b 59 15 50 0f dd 1f a3 20 71 c4
    assert!(
        psi_stdout.starts_with("10f1e7e4d13b5915500fdd1fa32071c4"),
        "ChaCha20 RFC 8439 Section 2.3.2 keystream mismatch: got `{psi_stdout}`"
    );
    // Trailing 3 bytes: eq_diff == 00, neq_diff == 01, after_zeroize == 00.
    assert!(
        psi_stdout.ends_with("000100"),
        "expected trailing ct_compare(eq=00, neq=01) + zeroize(00), got `{psi_stdout}`"
    );

    // Leg 2: Native(disable_all) + --every-validator.
    let noopt_exe =
        build_with_every_validator(&root.join("build_noopt.omg"), host, &root.join("out_noopt"));
    let noopt_run = Command::new(&noopt_exe)
        .current_dir(root)
        .stdin(Stdio::null())
        .output()
        .expect("run no-opt native binary");
    assert!(noopt_run.status.success(), "no-opt native binary failed");
    let noopt_stdout = String::from_utf8(noopt_run.stdout).expect("no-opt stdout utf8");
    assert_eq!(
        psi_stdout, noopt_stdout,
        "Psi != Native(disable_all) on ChaCha20+BLAKE3+CT round-trip"
    );

    // Leg 3: Native(full-opt) + --every-validator across all 3 composable profiles.
    for (profile_name, profile) in [
        ("full_pipeline", OptimizationProfile::FullPipeline),
        (
            "selected_incoming",
            OptimizationProfile::SelectedIncomingSlice,
        ),
        ("pre_allocation", OptimizationProfile::PreAllocationSlice),
    ] {
        let full_opts = composable_full_opt_rules(host, profile);
        let build_file = root.join(format!("build_{profile_name}.omg"));
        std::fs::write(
            &build_file,
            render_stdout_build_file(&format!("crypto_rt_{profile_name}"), host, &full_opts),
        )
        .unwrap();
        let fullopt_exe = build_with_every_validator(
            &build_file,
            host,
            &root.join(format!("out_{profile_name}")),
        );
        let fullopt_run = Command::new(&fullopt_exe)
            .current_dir(root)
            .stdin(Stdio::null())
            .output()
            .expect("run full-opt native binary");
        assert!(
            fullopt_run.status.success(),
            "full-opt ({profile_name}) native binary failed"
        );
        let fullopt_stdout = String::from_utf8(fullopt_run.stdout).expect("full-opt stdout utf8");
        assert_eq!(
            psi_stdout, fullopt_stdout,
            "Psi != Native({profile_name}) on ChaCha20+BLAKE3+CT round-trip"
        );
    }
}
