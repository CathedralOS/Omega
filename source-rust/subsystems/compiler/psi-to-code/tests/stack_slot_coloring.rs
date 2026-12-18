//! Compile and execute AArch64 stack-slot coloring fixtures under `qemu-aarch64`
//! and verify the emitted AArch64 ELF reserves at most 384 bytes for disjoint arrays.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use platform_custody::temporary_directory::TemporaryDirectory;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

fn checked(command: &mut Command) -> Output {
    let result = command
        .stdin(Stdio::null())
        .output()
        .unwrap_or_else(|error| panic!("failed to launch {command:?}: {error}"));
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

#[test]
fn arm64_colors_disjoint_arrays_and_preserves_simultaneous_borrows() {
    let scratch = TemporaryDirectory::create("stack-slot-coloring", false).unwrap();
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
