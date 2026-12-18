// Bounded sliding-window positional relocation patcher over arbitrary slices or
// `Read + Write + Seek` streams (Mark 3 streaming emission win).
//
// We patch an arbitrarily large backing section through a caller-owned scratch
// window (default `RELOC_WINDOW_BYTES = 65_536`, minimum 8 bytes). When a
// relocation site lies outside or straddles the end of the active window, we
// flush the dirty window back to the backing store and load a fresh window
// starting at `site.offset`, keeping working-set memory bounded by
// `window.len()` regardless of output binary size.

use std::io::{Cursor, Read, Seek, SeekFrom, Write};

use diagnostics::Diagnostic;
use native_object::RelocationKind;
use target::Architecture;

use crate::patch_bytes;
use crate::relocations::{
    architecture_name, kind_architecture, patch_aarch64_add_page_offset, patch_aarch64_adrp,
    patch_aarch64_branch26, relocation_field_geometry,
};

/// Default sliding-window size (64 KiB) for streaming relocation patching.
pub const RELOC_WINDOW_BYTES: usize = 65_536;

/// One resolved relocation site to patch against a section's backing bytes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RelocationPatchSite {
    pub kind: RelocationKind,
    pub offset: u64,         // Section-relative byte offset in the backing store.
    pub target_address: u64, // Fully resolved virtual target address (symbol + addend).
}

/// Telemetry returned by sliding-window relocation patching.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct SlidingWindowStats {
    pub patched_count: usize,
    pub window_loads: usize,
    pub window_flushes: usize,
    pub peak_window_bytes: usize,
}

struct WindowCursor {
    base: u64,   // Backing-store byte offset corresponding to `window[0]`.
    len: usize,  // Valid byte count currently loaded into `window[..len]`.
    dirty: bool, // True when `window[..len]` has un-flushed patches.
    window_loads: usize,
    window_flushes: usize,
}

impl WindowCursor {
    const fn new() -> Self {
        Self {
            base: 0,
            len: 0,
            dirty: false,
            window_loads: 0,
            window_flushes: 0,
        }
    }
}

fn relocation_error(message: impl Into<String>) -> Diagnostic {
    Diagnostic::error(message.into())
        .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed)
}

fn flush_window<S: Write + Seek>(
    backing: &mut S,
    window: &[u8],
    cursor: &mut WindowCursor,
) -> Result<(), Diagnostic> {
    if !cursor.dirty || cursor.len == 0 {
        return Ok(());
    }
    backing
        .seek(SeekFrom::Start(cursor.base))
        .map_err(|error| relocation_error(format!("sliding-window seek failed: {error}")))?;
    backing
        .write_all(&window[..cursor.len])
        .map_err(|error| relocation_error(format!("sliding-window write failed: {error}")))?;
    cursor.dirty = false;
    cursor.window_flushes += 1;
    Ok(())
}

fn cover_window<S: Read + Write + Seek>(
    backing: &mut S,
    backing_len: u64,
    window: &mut [u8],
    cursor: &mut WindowCursor,
    site_offset: u64,
    site_width: usize,
) -> Result<(), Diagnostic> {
    let width_u64 = site_width as u64;
    if site_width == 0
        || site_width > window.len()
        || width_u64 > backing_len
        || site_offset > backing_len - width_u64
    {
        return Err(relocation_error(format!(
            "sliding-window relocation site {site_offset}+{site_width} exceeds backing length {backing_len}"
        )));
    }
    let already_covered = cursor.len > 0
        && site_offset >= cursor.base
        && (site_offset - cursor.base) <= cursor.len as u64
        && width_u64 <= (cursor.len as u64) - (site_offset - cursor.base);
    if already_covered {
        return Ok(());
    }
    flush_window(backing, window, cursor)?;
    let remaining = backing_len - site_offset;
    let load_len = (remaining.min(window.len() as u64)) as usize;
    backing
        .seek(SeekFrom::Start(site_offset))
        .map_err(|error| relocation_error(format!("sliding-window seek failed: {error}")))?;
    backing
        .read_exact(&mut window[..load_len])
        .map_err(|error| relocation_error(format!("sliding-window read failed: {error}")))?;
    cursor.base = site_offset;
    cursor.len = load_len;
    cursor.dirty = false;
    cursor.window_loads += 1;
    Ok(())
}

fn apply_site_in_window(
    window: &mut [u8],
    window_address: u64,
    local_offset: usize,
    site: RelocationPatchSite,
    isa: &str,
) -> Result<(), Diagnostic> {
    match site.kind {
        RelocationKind::Absolute64 => {
            patch_bytes::write_u64(window, local_offset, site.target_address, isa)
        }
        RelocationKind::X86_64Relative32 => {
            let relocation_address = window_address
                .checked_add(local_offset as u64)
                .and_then(|address| address.checked_add(4))
                .ok_or_else(|| relocation_error("x86_64 relative32 origin overflows"))?;
            let delta = i128::from(site.target_address) - i128::from(relocation_address);
            let value = i32::try_from(delta).map_err(|_| {
                relocation_error(format!(
                    "{isa} relative relocation is out of range: {delta} byte(s)"
                ))
            })?;
            patch_bytes::write_i32(window, local_offset, value, isa)
        }
        RelocationKind::Aarch64Page21 => {
            let instruction_address = window_address
                .checked_add(local_offset as u64)
                .ok_or_else(|| relocation_error("AArch64 ADRP instruction address overflows"))?;
            // Pass `site.offset` (section-relative), not `local_offset`: after
            // a reload at a misaligned `site.offset`, `local_offset` is 0 and
            // would mask the misalignment check.
            patch_aarch64_adrp(
                window,
                local_offset,
                site.offset,
                instruction_address,
                site.target_address,
                isa,
            )
        }
        RelocationKind::Aarch64PageOffset12 => patch_aarch64_add_page_offset(
            window,
            local_offset,
            site.offset,
            site.target_address,
            isa,
        ),
        RelocationKind::Aarch64Branch26 => {
            let instruction_address = window_address
                .checked_add(local_offset as u64)
                .ok_or_else(|| relocation_error("AArch64 branch instruction address overflows"))?;
            patch_aarch64_branch26(
                window,
                local_offset,
                site.offset,
                instruction_address,
                site.target_address,
                isa,
            )
        }
    }
}

/// Patch `sites` into any `Read + Write + Seek` backing stream (such as a file
/// or `Cursor`) using the caller-owned `window` buffer (minimum 8 bytes,
/// recommended [`RELOC_WINDOW_BYTES`]).
pub fn patch_relocations_sliding_window<S: Read + Write + Seek>(
    backing: &mut S,
    backing_len: u64,
    window: &mut [u8],
    section_address: u64,
    architecture: Architecture,
    sites: &[RelocationPatchSite],
) -> Result<SlidingWindowStats, Diagnostic> {
    if window.len() < 8 {
        return Err(relocation_error(
            "sliding-window buffer must be at least 8 bytes",
        ));
    }
    let isa = architecture_name(architecture);
    let mut cursor = WindowCursor::new();
    for &site in sites {
        if let Some(kind_arch) = kind_architecture(site.kind)
            && kind_arch != architecture
        {
            return Err(relocation_error(format!(
                "sliding-window {isa} section received {} relocation",
                architecture_name(kind_arch)
            )));
        }
        let geometry = relocation_field_geometry(site.kind);
        cover_window(
            backing,
            backing_len,
            window,
            &mut cursor,
            site.offset,
            geometry.byte_width,
        )?;
        let local_offset = usize::try_from(site.offset - cursor.base)
            .map_err(|_| relocation_error("sliding-window local offset overflows usize"))?;
        let window_address = section_address
            .checked_add(cursor.base)
            .ok_or_else(|| relocation_error("sliding-window virtual address overflows"))?;
        apply_site_in_window(
            &mut window[..cursor.len],
            window_address,
            local_offset,
            site,
            isa,
        )?;
        cursor.dirty = true;
    }
    flush_window(backing, window, &mut cursor)?;
    Ok(SlidingWindowStats {
        patched_count: sites.len(),
        window_loads: cursor.window_loads,
        window_flushes: cursor.window_flushes,
        peak_window_bytes: window.len(),
    })
}

/// Convenience wrapper for patching an in-memory mutable slice through a
/// bounded caller-owned sliding window.
pub fn patch_relocations_sliding_window_slice(
    backing: &mut [u8],
    window: &mut [u8],
    section_address: u64,
    architecture: Architecture,
    sites: &[RelocationPatchSite],
) -> Result<SlidingWindowStats, Diagnostic> {
    let backing_len = backing.len() as u64;
    let mut cursor = Cursor::new(backing);
    patch_relocations_sliding_window(
        &mut cursor,
        backing_len,
        window,
        section_address,
        architecture,
        sites,
    )
}

#[cfg(test)]
mod tests {
    use super::{RELOC_WINDOW_BYTES, RelocationPatchSite, patch_relocations_sliding_window_slice};
    use native_object::RelocationKind;
    use target::Architecture;

    #[test]
    fn patches_x86_64_and_straddling_absolute64_across_window_boundaries() {
        let section_address = 0x40_1000u64;
        let mut backing = vec![0u8; RELOC_WINDOW_BYTES * 2 + 128];
        let mut window = vec![0u8; RELOC_WINDOW_BYTES];
        // Site 0: in window 0; Site 1: straddles the 64 KiB boundary (offset 65532, width 8);
        // Site 2: deep in window 1.
        let sites = [
            RelocationPatchSite {
                kind: RelocationKind::X86_64Relative32,
                offset: 16,
                target_address: section_address + 0x2000,
            },
            RelocationPatchSite {
                kind: RelocationKind::Absolute64,
                offset: (RELOC_WINDOW_BYTES - 4) as u64,
                target_address: 0x1122_3344_5566_7788,
            },
            RelocationPatchSite {
                kind: RelocationKind::X86_64Relative32,
                offset: (RELOC_WINDOW_BYTES + 64) as u64,
                target_address: section_address + 0x100,
            },
        ];

        let stats = patch_relocations_sliding_window_slice(
            &mut backing,
            &mut window,
            section_address,
            Architecture::X86_64,
            &sites,
        )
        .expect("sliding-window patching should succeed");
        assert_eq!(stats.patched_count, 3);
        assert_eq!(stats.window_loads, 2);
        assert_eq!(stats.window_flushes, 2);
        assert_eq!(stats.peak_window_bytes, RELOC_WINDOW_BYTES);

        let rel0 = i32::from_le_bytes(backing[16..20].try_into().unwrap());
        assert_eq!(
            (section_address + 16 + 4).wrapping_add_signed(i64::from(rel0)),
            section_address + 0x2000
        );
        let abs_straddle = u64::from_le_bytes(
            backing[RELOC_WINDOW_BYTES - 4..RELOC_WINDOW_BYTES + 4]
                .try_into()
                .unwrap(),
        );
        assert_eq!(abs_straddle, 0x1122_3344_5566_7788);
        let rel2 = i32::from_le_bytes(
            backing[RELOC_WINDOW_BYTES + 64..RELOC_WINDOW_BYTES + 68]
                .try_into()
                .unwrap(),
        );
        assert_eq!(
            (section_address + (RELOC_WINDOW_BYTES as u64) + 64 + 4)
                .wrapping_add_signed(i64::from(rel2)),
            section_address + 0x100
        );
    }

    #[test]
    fn patches_aarch64_adrp_pageoff12_and_branch26_and_rejects_arch_mismatch() {
        let section_address = 0x1_0000_4000u64;
        let mut backing = vec![0u8; 256];
        // Base AArch64 opcodes: ADRP x0, #0 (0x90000000), ADD x0, x0, #0 (0x91000000), BL #0 (0x94000000)
        backing[0..4].copy_from_slice(&0x9000_0000u32.to_le_bytes());
        backing[4..8].copy_from_slice(&0x9100_0000u32.to_le_bytes());
        backing[64..68].copy_from_slice(&0x9400_0000u32.to_le_bytes());
        let mut window = [0u8; 64]; // Small window forces reload at offset 64.
        let target_data = section_address + 0x3456;
        let target_fn = section_address + 0x100;
        let sites = [
            RelocationPatchSite {
                kind: RelocationKind::Aarch64Page21,
                offset: 0,
                target_address: target_data,
            },
            RelocationPatchSite {
                kind: RelocationKind::Aarch64PageOffset12,
                offset: 4,
                target_address: target_data,
            },
            RelocationPatchSite {
                kind: RelocationKind::Aarch64Branch26,
                offset: 64,
                target_address: target_fn,
            },
        ];

        let stats = patch_relocations_sliding_window_slice(
            &mut backing,
            &mut window,
            section_address,
            Architecture::Aarch64,
            &sites,
        )
        .expect("AArch64 sliding-window patching should succeed");
        assert_eq!(stats.patched_count, 3);
        assert_eq!(stats.window_loads, 2);
        assert_eq!(stats.window_flushes, 2);

        let add_word = u32::from_le_bytes(backing[4..8].try_into().unwrap());
        assert_eq!((add_word >> 10) & 0xfff, 0x456);
        let bl_word = u32::from_le_bytes(backing[64..68].try_into().unwrap());
        assert_eq!(bl_word & 0x03ff_ffff, ((0x100 - 64) / 4) as u32);

        // Negative control: x86_64 relocation rejected on AArch64.
        let bad = [RelocationPatchSite {
            kind: RelocationKind::X86_64Relative32,
            offset: 0,
            target_address: section_address,
        }];
        assert!(
            patch_relocations_sliding_window_slice(
                &mut backing,
                &mut window,
                section_address,
                Architecture::Aarch64,
                &bad,
            )
            .is_err()
        );
    }
}
