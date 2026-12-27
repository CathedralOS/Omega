// We verify stack-slot coloring across AArch64 and host x86-64 builds, checking
// that disjoint 4 KiB+ aggregates reuse frame space while live borrows stay separate.
#![cfg(any(
    all(target_os = "linux", target_arch = "x86_64"),
    all(target_os = "macos", target_arch = "x86_64")
))]

struct ScratchDir(PathBuf);

impl ScratchDir {
    fn create(prefix: &str) -> Self {
        let path = std::env::temp_dir().join(format!(
            "omega-{prefix}-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        std::fs::create_dir_all(&path).unwrap();
        Self(path)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for ScratchDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

fn checked(command: &mut Command) -> Output {
    let result = command.stdin(Stdio::null()).output().unwrap();
    assert!(result.status.success(), "{command:?}: {result:?}");
    result
}

fn resolve_omega_binary(workspace_root: &Path) -> PathBuf {
    if let Some(configured) = std::env::var_os("OMEGA_BIN")
        && !configured.is_empty()
    {
        return PathBuf::from(configured);
    }
    if let Ok(current_exe) = std::env::current_exe()
        && let Some(profile_dir) = current_exe.parent().and_then(Path::parent)
    {
        let sibling = profile_dir.join("omega");
        if sibling.is_file() {
            return sibling;
        }
    }
    for profile in ["release", "debug"] {
        let candidate = workspace_root.join("target").join(profile).join("omega");
        if candidate.is_file() {
            return candidate;
        }
    }
    PathBuf::from("omega")
}

/// Decode the largest immediate `sub sp, sp, #imm` stack reservation across all
/// executable `PT_LOAD` segments of an AArch64 ELF64 image.
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn max_aarch64_stack_reservation(image_bytes: &[u8]) -> Option<u32> {
    if image_bytes.len() < 64
        || &image_bytes[0..4] != b"\x7fELF"
        || image_bytes[4] != 2
        || image_bytes[5] != 1
    {
        return None;
    }
    let phoff = usize::try_from(u64::from_le_bytes(image_bytes[32..40].try_into().ok()?)).ok()?;
    let phentsize = usize::from(u16::from_le_bytes(image_bytes[54..56].try_into().ok()?));
    let phnum = usize::from(u16::from_le_bytes(image_bytes[56..58].try_into().ok()?));
    if phentsize < 56 {
        return None;
    }
    let mut max_frame: Option<u32> = None;
    for header_index in 0..phnum {
        let header_offset = phoff.checked_add(header_index.checked_mul(phentsize)?)?;
        let header = image_bytes.get(header_offset..header_offset.checked_add(56)?)?;
        let p_type = u32::from_le_bytes(header[0..4].try_into().ok()?);
        let p_flags = u32::from_le_bytes(header[4..8].try_into().ok()?);
        const PT_LOAD: u32 = 1;
        const PF_X: u32 = 1;
        if p_type != PT_LOAD || (p_flags & PF_X) == 0 {
            continue;
        }
        let segment_offset =
            usize::try_from(u64::from_le_bytes(header[8..16].try_into().ok()?)).ok()?;
        let segment_size =
            usize::try_from(u64::from_le_bytes(header[32..40].try_into().ok()?)).ok()?;
        let segment = image_bytes.get(segment_offset..segment_offset.checked_add(segment_size)?)?;
        for chunk in segment.as_chunks::<4>().0 {
            let instruction = u32::from_le_bytes(*chunk);
            // AArch64 64-bit `SUB (immediate)` with `Rd = SP (31)` and `Rn = SP (31)`.
            if (instruction & 0xFF80_03FF) == 0xD100_03FF {
                let immediate = (instruction >> 10) & 0xFFF;
                let reservation = if ((instruction >> 22) & 1) != 0 {
                    immediate << 12
                } else {
                    immediate
                };
                max_frame = Some(max_frame.map_or(reservation, |current| current.max(reservation)));
            }
        }
    }
    max_frame
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn arm64_colors_disjoint_arrays_and_preserves_simultaneous_borrows() {
    let scratch = ScratchDir::create("stack-slot-coloring");
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let workspace_root = manifest_dir
        .join("../../../../")
        .canonicalize()
        .expect("workspace root");
    let omega_binary = resolve_omega_binary(&workspace_root);
    let library_root = workspace_root.join("source/library");
    let fixtures = manifest_dir.join("tests/fixtures/stack_slot_coloring/run");
    for case in ["branch_arrays", "simultaneous_borrows"] {
        let directory = scratch.path().join(case);
        checked(
            Command::new(&omega_binary)
                .env("OMEGA_LIBRARY_ROOT", &library_root)
                .args([
                    "build",
                    "--target",
                    "linux_arm64",
                    "--validator",
                    "FixedFrameCorrespondence",
                    "--build-dir",
                ])
                .arg(&directory)
                .arg(fixtures.join(case).join("build.omg")),
        );
        let image = directory.join("omega-program");
        let run = checked(
            Command::new("timeout")
                .args(["10s", "qemu-aarch64"])
                .arg(&image),
        );
        assert!(run.stdout.is_empty() && run.stderr.is_empty(), "{run:?}");
        if case == "branch_arrays" {
            let image_bytes = std::fs::read(&image).unwrap();
            let max_frame =
                max_aarch64_stack_reservation(&image_bytes).expect("an AArch64 stack frame");
            assert!(
                max_frame <= 384,
                "disjoint 384-byte arrays reserved {max_frame} bytes"
            );
        }
    }
}

/// Sum immediate `sub $imm, %rsp` stack reservations per function from host
/// x86-64 disassembly (`otool -tV` on macOS, `objdump -D` on Linux).
fn x86_64_function_stack_reservations(image_path: &Path) -> Vec<(String, u64)> {
    let output = if cfg!(target_os = "macos") {
        checked(Command::new("otool").arg("-tV").arg(image_path))
    } else {
        checked(
            Command::new("objdump")
                .args([
                    "-D",
                    "-b",
                    "binary",
                    "-m",
                    "i386:x86-64",
                    "--no-show-raw-insn",
                ])
                .arg(image_path),
        )
    };
    let text = String::from_utf8(output.stdout).expect("utf-8 disassembly");
    // Linux images can omit the section and symbol tables. This fixture uses
    // direct calls, whose relative destinations remain valid as file offsets.
    let mut entries = Vec::new();
    if cfg!(target_os = "linux") {
        for line in text.lines() {
            if let Some((_, instruction)) = line.split_once(':')
                && let Some(target) = instruction.trim().strip_prefix("call ")
                && let Some(offset) = target.trim().strip_prefix("0x")
            {
                entries.push(u64::from_str_radix(offset, 16).expect("direct call target"));
            }
        }
        entries.sort_unstable();
        entries.dedup();
        assert!(!entries.is_empty(), "missing direct call destinations");
    }
    let mut frames: Vec<(String, u64)> = Vec::new();
    for line in text.lines() {
        let trimmed = line.trim();
        if cfg!(target_os = "linux")
            && let Some((offset, _)) = trimmed.split_once(':')
            && let Ok(address) = u64::from_str_radix(offset, 16)
            && entries.binary_search(&address).is_ok()
        {
            frames.push((format!("0x{address:x}"), 0));
        }
        if cfg!(target_os = "macos")
            && trimmed.ends_with(':')
            && !trimmed.starts_with('/')
            && !trimmed.starts_with('(')
            && !trimmed.contains("file format")
            && !trimmed.starts_with("Disassembly")
        {
            let symbol = trimmed
                .trim_end_matches(':')
                .split_whitespace()
                .last()
                .unwrap_or(trimmed)
                .trim_matches(|character| character == '<' || character == '>')
                .to_string();
            frames.push((symbol, 0));
            continue;
        }
        if let Some((_, total_bytes)) = frames.last_mut()
            && (trimmed.contains("subq") || trimmed.contains("sub "))
            && trimmed.contains("%rsp")
            && let Some(hex_start) = trimmed.find("$0x")
        {
            let rest = &trimmed[hex_start + 3..];
            let hex_len = rest
                .bytes()
                .take_while(|byte| byte.is_ascii_hexdigit())
                .count();
            if hex_len > 0
                && let Ok(bytes) = u64::from_str_radix(&rest[..hex_len], 16)
            {
                *total_bytes += bytes;
            }
        }
    }
    frames
}

#[test]
fn host_x86_64_colors_large_aggregates_across_calls_and_disjoint_arms() {
    let scratch = ScratchDir::create("stack-slot-coloring-large");
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let workspace_root = manifest_dir
        .join("../../../../")
        .canonicalize()
        .expect("workspace root");
    let omega_binary = resolve_omega_binary(&workspace_root);
    let library_root = workspace_root.join("source/library");
    let fixture = manifest_dir.join("tests/fixtures/stack_slot_coloring/run/large_aggregates");
    let host_target = if cfg!(target_os = "macos") {
        "macos_x86_64"
    } else {
        "linux_x86_64"
    };

    // 1. Verify Psi interpretation succeeds with clean output.
    let psi_run = checked(
        Command::new(&omega_binary)
            .env("OMEGA_LIBRARY_ROOT", &library_root)
            .arg("run")
            .arg(fixture.join("main.omg")),
    );
    assert!(
        psi_run.stdout.is_empty() && psi_run.stderr.is_empty(),
        "unexpected Psi output: {psi_run:?}"
    );

    // 2. Build native executable with --every-validator and verify exact agreement.
    let build_dir = scratch.path().join("build");
    checked(
        Command::new(&omega_binary)
            .env("OMEGA_LIBRARY_ROOT", &library_root)
            .args([
                "build",
                "--target",
                host_target,
                "--every-validator",
                "--build-dir",
            ])
            .arg(&build_dir)
            .arg(fixture.join("build.omg")),
    );
    let image = build_dir.join("omega-program");
    let native_run = checked(&mut Command::new(&image));
    assert_eq!(native_run.stdout, psi_run.stdout);
    assert_eq!(native_run.stderr, psi_run.stderr);

    // 3. Verify stack frame sizes:
    //    Without structural stack-slot reuse, sequential_big and disjoint_arms_big
    //    each reserve ~32,800 bytes (8 x 4 KiB). With reuse, every function in the
    //    binary stays <= 12,352 bytes (sequential_big / disjoint_arms_big <= 8,256 B;
    //    simultaneous_big >= 8,192 B because its two live 4 KiB locals stay disjoint).
    let frames = x86_64_function_stack_reservations(&image);
    let non_zero_frames: Vec<(String, u64)> =
        frames.into_iter().filter(|(_, bytes)| *bytes > 0).collect();
    assert!(
        non_zero_frames.len() >= 4,
        "expected fill_buf, sequential_big, disjoint_arms_big, and simultaneous_big frames; got {non_zero_frames:?}"
    );
    let max_frame = non_zero_frames
        .iter()
        .map(|(_, bytes)| *bytes)
        .max()
        .unwrap_or(0);
    assert!(
        max_frame <= 12_352,
        "large aggregate frames exceeded O(max live) bound: max={max_frame} bytes, frames={non_zero_frames:?}"
    );
    let reused_4k_frames = non_zero_frames
        .iter()
        .filter(|(_, bytes)| *bytes >= 8_192 && *bytes <= 8_256)
        .count();
    assert!(
        reused_4k_frames >= 3,
        "expected fill_buf, sequential_big, and disjoint_arms_big to each stay within 2x4KiB (<= 8,256 B); frames={non_zero_frames:?}"
    );
    let simultaneous_frame = non_zero_frames
        .iter()
        .any(|(_, bytes)| *bytes >= 12_288 && *bytes <= 12_352);
    assert!(
        simultaneous_frame,
        "expected simultaneous_big to keep both simultaneously live 4 KiB aggregates disjoint (>= 12,288 B); frames={non_zero_frames:?}"
    );
}

#[cfg(target_os = "linux")]
#[test]
fn wide_vector_pressure_emits_direct_stack_spills_and_agrees_with_psi() {
    let scratch = ScratchDir::create("wide-vector-spills");
    let manifest = Path::new(env!("CARGO_MANIFEST_DIR"));
    let root = manifest.join("../../../../").canonicalize().unwrap();
    let compiler = resolve_omega_binary(&root);
    let fixture = manifest.join("tests/fixtures/simd/positive/wide_spills/build.omg");
    let build = || {
        let mut command = Command::new(&compiler);
        command
            .env("OMEGA_LIBRARY_ROOT", root.join("source/library"))
            .args(["build", "--target", "linux_x86_64", "--build-dir"])
            .arg(scratch.path());
        command
    };
    checked(build().arg("--every-validator").arg(&fixture));
    let image = scratch.path().join("omega-program");
    let assembly = checked(
        Command::new("objdump")
            .args([
                "-D",
                "-b",
                "binary",
                "-m",
                "i386:x86-64",
                "-Mintel",
                "--no-show-raw-insn",
            ])
            .arg(&image),
    );
    let text = String::from_utf8(assembly.stdout).unwrap();
    // Match full-width transfers at the same stack displacement. A move via
    // a materialized pointer cannot satisfy either side of the pair.
    for (mnemonic, bank) in [("vmovdqu", "ymm"), ("vmovdqu64", "zmm")] {
        let mut stores = Vec::new();
        let mut paired = 0;
        let mut result_lanes = 0u16;
        for line in text.lines() {
            let Some((_, instruction)) = line.split_once(':') else {
                continue;
            };
            let Some((opcode, operands)) = instruction.trim().split_once(char::is_whitespace)
            else {
                continue;
            };
            if !stores.is_empty() {
                assert_ne!(
                    opcode, "lea",
                    "address materialized inside {bank} spill interval: {line}"
                );
            }
            let Some((destination, source)) = operands.trim().split_once(',') else {
                continue;
            };
            // The final AVX-512 result is unpacked into 16 scalar checks.
            // Require every lane load before retiring that store. It does
            // not count toward the two full-width spill pairs.
            if opcode == "mov" && stores.last() == Some(&"ZMMWORD PTR [rsp]") {
                let offset = if source == "DWORD PTR [rsp]" {
                    Some(0)
                } else {
                    source
                        .strip_prefix("DWORD PTR [rsp+0x")
                        .and_then(|text| text.strip_suffix(']'))
                        .and_then(|hex| u32::from_str_radix(hex, 16).ok())
                };
                if let Some(offset) = offset
                    && offset < 64
                    && offset.is_multiple_of(4)
                {
                    result_lanes |= 1 << (offset / 4);
                    if result_lanes == u16::MAX {
                        stores.pop();
                        result_lanes = 0;
                    }
                }
            }
            if opcode == mnemonic && source.starts_with(bank) && destination.contains("[rsp") {
                stores.push(destination);
                result_lanes = 0;
            }
            // An arithmetic instruction can consume the spill directly.
            // Match the same full-width frame operand as a standalone move.
            let reload = if opcode == mnemonic {
                Some(source)
            } else if opcode == "vaddps" {
                source
                    .split_once(',')
                    .filter(|(register, _)| register.starts_with(bank))
                    .map(|(_, slot)| slot)
            } else {
                None
            };
            if destination.starts_with(bank)
                && let Some(source) = reload.filter(|slot| slot.contains("[rsp"))
            {
                let position = stores
                    .iter()
                    .position(|slot| *slot == source)
                    .expect("reload matches a previous spill");
                stores.swap_remove(position);
                paired += 1;
            }
        }
        assert!(
            paired >= 2 && stores.is_empty(),
            "expected two or more direct {bank} spill pairs, found {paired}, unmatched {stores:?}"
        );
    }
    if std::arch::is_x86_feature_detected!("avx512f") {
        let output = checked(&mut Command::new(&image));
        assert!(output.stdout.is_empty() && output.stderr.is_empty());
        let comparison = checked(build().arg("--compare-tests").arg(&fixture));
        let report = format!(
            "{}{}",
            String::from_utf8_lossy(&comparison.stdout),
            String::from_utf8_lossy(&comparison.stderr)
        );
        for name in ["pressure_ymm", "pressure_zmm"] {
            assert!(
                report.lines().any(
                    |line| line.contains(name) && line.contains("native/Psi comparison agrees")
                ),
                "{report}"
            );
        }
    }
}
