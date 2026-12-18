/*
Support module for `samples`: discovers `wasmtime`, inspects Wasm core module
and component sections to enable required runtime flags (`simd`, `memory64`,
`threads`/`shared-memory`, `component-model`), runs Wasm artifacts, and
distinguishes Wasm traps from runtime failures.
*/

use crate::execution;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

#[cfg(windows)]
const DEFAULT_WASMTIME_PATH: &str = r"C:\Program Files\Wasmtime\bin\wasmtime.exe";
#[cfg(not(windows))]
const DEFAULT_WASMTIME_PATH: &str = "/usr/local/bin/wasmtime";

pub(crate) fn is_wasm_target(target: &str) -> bool {
    matches!(
        target,
        "wasm32_wasi"
            | "wasm32_freestanding"
            | "wasm32_wasi_p2"
            | "wasm64_wasi"
            | "wasm64_freestanding"
    )
}

pub(crate) fn discover_wasmtime() -> Result<PathBuf, String> {
    discover_wasmtime_with(
        std::env::var_os("OMEGA_WASMTIME_BIN").as_deref(),
        std::env::var_os("PATH").as_deref(),
        Path::new(DEFAULT_WASMTIME_PATH),
    )
}

fn discover_wasmtime_with(
    env_bin: Option<&std::ffi::OsStr>,
    path_var: Option<&std::ffi::OsStr>,
    default_path: &Path,
) -> Result<PathBuf, String> {
    if let Some(raw) = env_bin.filter(|v| !v.is_empty()) {
        let candidate = PathBuf::from(raw);
        if candidate.is_file() {
            return Ok(candidate);
        }
        return Err(format!(
            "OMEGA_WASMTIME_BIN points to `{}`, which does not exist",
            candidate.display()
        ));
    }
    if let Some(paths) = path_var {
        for directory in std::env::split_paths(paths) {
            #[cfg(windows)]
            let names = ["wasmtime.exe", "wasmtime"];
            #[cfg(not(windows))]
            let names = ["wasmtime"];
            for name in names {
                let candidate = directory.join(name);
                if candidate.is_file() {
                    return Ok(candidate);
                }
            }
        }
    }
    if default_path.is_file() {
        return Ok(default_path.to_path_buf());
    }
    Err(format!(
        "wasmtime was not found via OMEGA_WASMTIME_BIN, PATH, or {}",
        default_path.display()
    ))
}

pub(super) fn run(
    artifact: &Path,
    scratch: &Path,
    stdin: Stdio,
    evidence: &Path,
    target: &str,
) -> Result<(Output, bool), String> {
    let wasmtime = discover_wasmtime()?;
    let bytes = std::fs::read(artifact).map_err(|e| format!("{}: {e}", artifact.display()))?;
    let is_memory64 = matches!(target, "wasm64_wasi" | "wasm64_freestanding");
    let is_shared = wasm_uses_shared_memory(&bytes);
    let is_wasi = matches!(target, "wasm32_wasi" | "wasm64_wasi" | "wasm32_wasi_p2");

    let mut command = Command::new(&wasmtime);
    command
        .env_clear()
        .current_dir(scratch)
        .stdin(stdin)
        .args(["run", "-W", "simd=y"]);
    if is_memory64 {
        command.args(["-W", "memory64=y"]);
    }
    if is_shared {
        command.args(["-W", "threads=y", "-W", "shared-memory=y"]);
    }
    if target == "wasm32_wasi_p2" {
        command.args(["-W", "component-model=y", "-S", "cli=y"]);
    }
    if is_wasi {
        command.args(["--argv0=omega-program", "--dir=."]);
    }
    command.arg(artifact);

    let mut output = execution::output(&mut command, evidence, "run-wasmtime")?;
    let trapped = strip_trap_stderr(&mut output.stderr, output.status.success())?;
    Ok((output, trapped))
}

// Wasmtime prints a multi-line `Error: failed to run ... Caused by: ...`
// trailer on stderr for both guest traps and host/runtime errors. Strip that
// trailer only when it reports `wasm trap:` so guest stderr still matches Psi.
fn strip_trap_stderr(stderr: &mut Vec<u8>, exited_ok: bool) -> Result<bool, String> {
    if exited_ok {
        return Ok(false);
    }
    let Some(start) = rfind_subslice(stderr, b"Error: failed to run ") else {
        return Ok(false);
    };
    let trailer = &stderr[start..];
    if !contains_subslice(trailer, b"\nCaused by:") {
        return Ok(false);
    }
    if contains_subslice(trailer, b"wasm trap:") {
        stderr.truncate(start);
        return Ok(true);
    }
    Err(format!(
        "wasmtime execution failed: {}",
        String::from_utf8_lossy(trailer).trim()
    ))
}

fn rfind_subslice(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    if needle.is_empty() || haystack.len() < needle.len() {
        return None;
    }
    haystack.windows(needle.len()).rposition(|w| w == needle)
}

fn contains_subslice(haystack: &[u8], needle: &[u8]) -> bool {
    !needle.is_empty()
        && haystack.len() >= needle.len()
        && haystack.windows(needle.len()).any(|w| w == needle)
}

// Scan core module (version `0x01`) or component (layer `0x0d 0x00 0x01 0x00`)
// sections for any memory or imported memory whose limits flags have bit 1
// (0x02, shared) set, so we pass `-W threads=y -W shared-memory=y` only when needed.
fn wasm_uses_shared_memory(bytes: &[u8]) -> bool {
    if bytes.starts_with(b"\0asm\x01\0\0\0") {
        return core_module_uses_shared_memory(&bytes[8..]);
    }
    if bytes.starts_with(b"\0asm\x0d\0\x01\0") {
        return component_uses_shared_memory(&bytes[8..]);
    }
    false
}

fn component_uses_shared_memory(mut rest: &[u8]) -> bool {
    while !rest.is_empty() {
        let Some((&id, after_id)) = rest.split_first() else {
            break;
        };
        let Some((len, payload_start)) = read_leb_u32(after_id) else {
            break;
        };
        let len = len as usize;
        let Some(payload) = payload_start.get(..len) else {
            break;
        };
        rest = &payload_start[len..];
        if id == 1 && wasm_uses_shared_memory(payload) {
            return true;
        }
    }
    false
}

fn core_module_uses_shared_memory(mut rest: &[u8]) -> bool {
    while !rest.is_empty() {
        let Some((&id, after_id)) = rest.split_first() else {
            break;
        };
        let Some((len, payload_start)) = read_leb_u32(after_id) else {
            break;
        };
        let len = len as usize;
        let Some(payload) = payload_start.get(..len) else {
            break;
        };
        rest = &payload_start[len..];
        match id {
            2 if import_section_uses_shared_memory(payload) => return true,
            5 if memory_section_uses_shared_memory(payload) => return true,
            _ => {}
        }
    }
    false
}

fn import_section_uses_shared_memory(payload: &[u8]) -> bool {
    let Some((import_count, mut remaining_imports)) = read_leb_u32(payload) else {
        return false;
    };
    for _ in 0..import_count {
        let Some((module_name_length, module_name_and_tail)) = read_leb_u32(remaining_imports)
        else {
            return false;
        };
        let Some(after_mod_name) = module_name_and_tail.get(module_name_length as usize..) else {
            return false;
        };
        let Some((field_name_length, field_name_and_tail)) = read_leb_u32(after_mod_name) else {
            return false;
        };
        let Some(after_field_name) = field_name_and_tail.get(field_name_length as usize..) else {
            return false;
        };
        let Some((&kind, after_kind)) = after_field_name.split_first() else {
            return false;
        };
        remaining_imports = match kind {
            0x00 => match read_leb_u32(after_kind) {
                Some((_, next)) => next,
                None => return false,
            },
            0x01 => {
                let Some((_, after_reference_type)) = after_kind.split_first() else {
                    return false;
                };
                match skip_limits(after_reference_type) {
                    Some((_, next)) => next,
                    None => return false,
                }
            }
            0x02 => {
                let Some((flags, next)) = skip_limits(after_kind) else {
                    return false;
                };
                if (flags & 0x02) != 0 {
                    return true;
                }
                next
            }
            0x03 => match after_kind.get(2..) {
                Some(next) => next,
                None => return false,
            },
            _ => return false,
        };
    }
    false
}

fn memory_section_uses_shared_memory(payload: &[u8]) -> bool {
    let Some((memory_count, mut remaining_memories)) = read_leb_u32(payload) else {
        return false;
    };
    for _ in 0..memory_count {
        let Some((flags, after_memory_limits)) = skip_limits(remaining_memories) else {
            return false;
        };
        if (flags & 0x02) != 0 {
            return true;
        }
        remaining_memories = after_memory_limits;
    }
    false
}

fn skip_limits(bytes: &[u8]) -> Option<(u8, &[u8])> {
    let (&flags, after_flags) = bytes.split_first()?;
    let (_, after_min) = read_leb_u64(after_flags)?;
    let next = if (flags & 0x01) != 0 {
        let (_, after_max) = read_leb_u64(after_min)?;
        after_max
    } else {
        after_min
    };
    Some((flags, next))
}

fn read_leb_u32(bytes: &[u8]) -> Option<(u32, &[u8])> {
    let (decoded_value, remaining_bytes) = read_leb_u64(bytes)?;
    u32::try_from(decoded_value)
        .ok()
        .map(|narrowed_value| (narrowed_value, remaining_bytes))
}

fn read_leb_u64(mut bytes: &[u8]) -> Option<(u64, &[u8])> {
    let mut result = 0u64;
    let mut shift = 0u32;
    loop {
        let (&byte, rest) = bytes.split_first()?;
        bytes = rest;
        result |= u64::from(byte & 0x7f).checked_shl(shift)?;
        if (byte & 0x80) == 0 {
            return Some((result, bytes));
        }
        shift += 7;
        if shift >= 64 {
            return None;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn recognizes_all_five_wasm_targets() {
        for target in [
            "wasm32_wasi",
            "wasm32_freestanding",
            "wasm32_wasi_p2",
            "wasm64_wasi",
            "wasm64_freestanding",
        ] {
            assert!(is_wasm_target(target), "{target}");
        }
        for bare in ["wasm32", "wasm64", "unsupported", "linux_x86_64"] {
            assert!(!is_wasm_target(bare), "{bare}");
        }
    }

    #[test]
    fn detects_shared_memory_and_strips_trap_trailer() {
        let shared = [0, b'a', b's', b'm', 1, 0, 0, 0, 5, 4, 1, 3, 1, 16];
        assert!(wasm_uses_shared_memory(&shared));
        let mut stderr = b"guest\nError: failed to run main module `m.wasm`\n\nCaused by:\n    0: wasm trap: out of bounds\n".to_vec();
        assert!(strip_trap_stderr(&mut stderr, false).unwrap());
        assert_eq!(stderr, b"guest\n");
    }
}
