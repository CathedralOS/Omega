//! Execute a registered WebAssembly test under `wasmtime` and collect bounded observations.

// Support module for `registered_tests`: discovers `wasmtime`, stages an
// isolated WASI working directory, enables required Wasm proposals (including
// scanning core/component binaries for shared memory), and strips Wasmtime's
// trap trailer from stderr so guest output matches Psi observations.

use super::native::{NativeCapture, capture};
use super::observation::{
    EngineError, EngineRun, FileObservation, NativeTermination, TestObservation, TestTermination,
};
use super::{TEST_FILE_CAPTURE_BYTES, standard_input};
use crate::NativeEntryLimits;
use crate::observations::ProcessExitObservation;
use product_publication::CompletedProduct;
use source_compiler::registered_tests::{TestExpectations, TestInvocationInputs};
use std::io::Read;
use std::path::{Component, Path, PathBuf};
use std::process::Command;
use target::TargetProfile;

fn default_wasmtime_paths() -> Vec<PathBuf> {
    let mut paths = Vec::new();
    #[cfg(windows)]
    {
        if let Some(profile) = std::env::var_os("USERPROFILE").filter(|value| !value.is_empty()) {
            paths.push(
                PathBuf::from(profile)
                    .join(".wasmtime")
                    .join("bin")
                    .join("wasmtime.exe"),
            );
        }
        paths.push(PathBuf::from(r"C:\Program Files\Wasmtime\bin\wasmtime.exe"));
    }
    #[cfg(not(windows))]
    {
        if let Some(home) = std::env::var_os("HOME").filter(|value| !value.is_empty()) {
            paths.push(
                PathBuf::from(home)
                    .join(".wasmtime")
                    .join("bin")
                    .join("wasmtime"),
            );
        }
        paths.push(PathBuf::from("/opt/homebrew/bin/wasmtime"));
        paths.push(PathBuf::from("/usr/local/bin/wasmtime"));
    }
    paths
}

/// Locate `wasmtime` via `OMEGA_WASMTIME_BIN`, `"wasmtime"` on `PATH`, or standard host paths.
pub(super) fn discover_wasmtime() -> Result<PathBuf, EngineError> {
    let fallback_paths = default_wasmtime_paths();
    discover_wasmtime_with(
        std::env::var_os("OMEGA_WASMTIME_BIN").as_deref(),
        std::env::var_os("PATH").as_deref(),
        &fallback_paths,
    )
}

fn discover_wasmtime_with(
    env_bin: Option<&std::ffi::OsStr>,
    path_var: Option<&std::ffi::OsStr>,
    fallback_paths: &[PathBuf],
) -> Result<PathBuf, EngineError> {
    if let Some(raw) = env_bin.filter(|value| !value.is_empty()) {
        let candidate = PathBuf::from(raw);
        if candidate.is_file() {
            return Ok(candidate);
        }
        return Err(EngineError::Unavailable(
            format!(
                "OMEGA_WASMTIME_BIN points to `{}`, which does not exist",
                candidate.display()
            )
            .into(),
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
    for fallback_path in fallback_paths {
        if fallback_path.is_file() {
            return Ok(fallback_path.clone());
        }
    }
    let fallback_summary = fallback_paths
        .iter()
        .map(|path| path.display().to_string())
        .collect::<Vec<_>>()
        .join(", ");
    Err(EngineError::Unavailable(
        format!("wasmtime was not found via OMEGA_WASMTIME_BIN, PATH, or {fallback_summary}")
            .into(),
    ))
}

pub(super) fn supports_private_filesystem(target: TargetProfile) -> bool {
    matches!(
        target,
        TargetProfile::Wasm32Wasi | TargetProfile::Wasm64Wasi | TargetProfile::Wasm32WasiP2
    )
}

pub(super) fn execute(
    report: CompletedProduct,
    entry: semantic_vocabulary::MachineId,
    inputs: &TestInvocationInputs,
    expected: &TestExpectations,
    target: TargetProfile,
) -> EngineRun {
    let wasmtime = discover_wasmtime()?;
    let wasm_artifact = report.retained_wasm_artifact().ok_or_else(|| {
        EngineError::Failed("the scheduled Wasm test lost its retained Wasm artifact".into())
    })?;
    let semantic = wasm_artifact.psi_artifact().semantic_module();
    let can_exit = semantic.can_end_the_process_from(entry);
    let is_memory64 = target.is_64bit_wasm() || wasm_artifact.is_memory64();
    let is_shared_memory = wasm_uses_shared_memory(wasm_artifact.wasm_bytes());

    let directory =
        platform_custody::temporary_directory::TemporaryDirectory::create("test-wasm", false)
            .map_err(|error| {
                EngineError::Unavailable(format!("cannot create a test directory: {error}").into())
            })?;
    // Publish the Wasm artifact outside the working fixture directory so `--dir=.` never exposes it.
    let publish_dir = directory.path().join("product");
    std::fs::create_dir(&publish_dir).map_err(|error| {
        EngineError::Unavailable(
            format!("cannot create the test product directory: {error}").into(),
        )
    })?;
    let published = report
        .publish(&publish_dir, &publish_dir)
        .map_err(|reason| EngineError::Failed(format!("cannot be published: {reason}").into()))?;
    let executable = published.checked_native_executable_path().ok_or_else(|| {
        EngineError::Failed("Wasm test publication produced no .wasm artifact".into())
    })?;
    let working = directory.path().join("fixture");
    std::fs::create_dir(&working).map_err(|error| {
        EngineError::Unavailable(
            format!("cannot create the test's private working directory: {error}").into(),
        )
    })?;

    let is_wasi = supports_private_filesystem(target);
    if inputs.private_filesystem && is_wasi {
        seed_wasi_private_filesystem(&working, &inputs.files)?;
    }

    let mut command = Command::new(&wasmtime);
    command.env_clear().current_dir(&working);
    // Wasmtime runs under the same address-space limit (`RLIMIT_AS`, Linux
    // only) as other test children. glibc reserves a 64 MiB malloc arena per
    // allocating thread, up to eight per core, so Wasmtime's compile and
    // runtime threads alone overrun a 1 GiB ceiling on a 16-core host and
    // instantiation then fails (`mmap failed to reserve`) or aborts. Cap the
    // arena count; other C libraries ignore the variable, and Wasmtime does
    // not forward its environment to the guest.
    command.env("MALLOC_ARENA_MAX", "2");
    // Allocate guest linear memory as needed and keep JIT output in this process.
    command.args([
        "run",
        "-C",
        "cache=n",
        "-O",
        "memory-reservation=0",
        "-O",
        "memory-reservation-for-growth=0",
        "-W",
        "simd=y",
    ]);
    if is_memory64 {
        command.args(["-W", "memory64=y"]);
    }
    if is_shared_memory {
        command.args(["-W", "threads=y", "-W", "shared-memory=y"]);
    }
    if target == TargetProfile::Wasm32WasiP2 {
        command.args(["-W", "component-model=y", "-S", "cli=y"]);
    }
    if is_wasi {
        command.arg("--argv0=omega-program");
        if inputs.private_filesystem {
            command.arg("--dir=.");
        }
    }
    command.arg(executable);

    // Wasmtime's capability-confined `--dir=.` (in the fresh working directory)
    // serves as the private test filesystem across Linux, macOS, and Windows.
    let NativeCapture { mut output, .. } = capture(
        command,
        NativeEntryLimits::INSTALLED,
        None,
        standard_input(inputs, target),
    )?;
    let files = if inputs.private_filesystem && is_wasi {
        collect_wasi_private_filesystem(&working, expected.files.iter().map(|(path, _)| path))?
    } else {
        vec![None; expected.files.len()]
    };

    let raw_status = ProcessExitObservation::from(output.status);
    let exited_ok = raw_status == ProcessExitObservation::Exited(0);
    let status =
        if let Some(trap_status) = strip_wasmtime_trap_stderr(&mut output.stderr, exited_ok)? {
            trap_status
        } else {
            raw_status
        };

    let files = expected
        .files
        .iter()
        .map(|(path, _)| path.clone())
        .zip(files.into_iter().map(FileObservation::from_option))
        .collect();
    Ok(TestObservation {
        termination: TestTermination::Native(NativeTermination {
            target,
            status,
            can_exit,
        }),
        stdout: output.stdout,
        stderr: output.stderr,
        files,
    })
}

fn validate_private_relative_path(raw_bytes: &[u8]) -> Result<(&str, PathBuf), EngineError> {
    let raw = std::str::from_utf8(raw_bytes).map_err(|_| {
        EngineError::Failed("cannot prepare declared files: path is not valid UTF-8".into())
    })?;
    let path = Path::new(raw);
    if path.as_os_str().is_empty() || path.is_absolute() {
        return Err(EngineError::Failed(
            format!("cannot prepare declared files: `{raw}` is not a relative path").into(),
        ));
    }
    let mut clean = PathBuf::new();
    for component in path.components() {
        match component {
            Component::Normal(part) => clean.push(part),
            Component::Prefix(_)
            | Component::RootDir
            | Component::CurDir
            | Component::ParentDir => {
                return Err(EngineError::Failed(
                    format!("cannot prepare declared files: `{raw}` leaves the private test root")
                        .into(),
                ));
            }
        }
    }
    Ok((raw, clean))
}

fn seed_wasi_private_filesystem(
    working: &Path,
    files: &[(Vec<u8>, std::sync::Arc<[u8]>)],
) -> Result<(), EngineError> {
    for (relative_bytes, contents) in files {
        let (relative, clean) = validate_private_relative_path(relative_bytes)?;
        let destination = working.join(clean);
        if let Some(parent) = destination.parent() {
            std::fs::create_dir_all(parent).map_err(|error| {
                EngineError::Failed(
                    format!(
                        "cannot prepare declared files: failed to create parent directory for `{relative}`: {error}"
                    )
                    .into(),
                )
            })?;
        }
        std::fs::write(&destination, contents).map_err(|error| {
            EngineError::Failed(
                format!("cannot prepare declared files: failed to write `{relative}`: {error}")
                    .into(),
            )
        })?;
    }
    Ok(())
}

fn collect_wasi_private_filesystem<'a>(
    working: &Path,
    expected_paths: impl Iterator<Item = &'a Vec<u8>>,
) -> Result<Vec<Option<Vec<u8>>>, EngineError> {
    let mut observed = Vec::with_capacity(expected_paths.size_hint().0);
    for relative_bytes in expected_paths {
        let (relative, clean) = validate_private_relative_path(relative_bytes)?;
        let path = working.join(clean);
        let metadata = match std::fs::symlink_metadata(&path) {
            Ok(meta) => meta,
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
                observed.push(None);
                continue;
            }
            Err(error) => {
                return Err(EngineError::Incomplete(
                    format!("cannot observe declared file `{relative}`: {error}").into(),
                ));
            }
        };
        if metadata.file_type().is_symlink() || !metadata.is_file() {
            observed.push(None);
            continue;
        }
        let mut file = std::fs::File::open(&path).map_err(|error| {
            EngineError::Incomplete(
                format!("cannot open declared file `{relative}`: {error}").into(),
            )
        })?;
        let mut buffer = Vec::new();
        let read = (&mut file)
            .take(TEST_FILE_CAPTURE_BYTES.saturating_add(1) as u64)
            .read_to_end(&mut buffer)
            .map_err(|error| {
                EngineError::Incomplete(
                    format!("cannot read declared file `{relative}`: {error}").into(),
                )
            })?;
        if read > TEST_FILE_CAPTURE_BYTES {
            return Err(EngineError::Incomplete(
                format!(
                    "declared file `{relative}` exceeded its {TEST_FILE_CAPTURE_BYTES}-byte observation allowance"
                )
                .into(),
            ));
        }
        observed.push(Some(buffer));
    }
    Ok(observed)
}

// @Volatile: depends on Wasmtime's CLI error format ("Error: failed to run ...",
// "\nCaused by:", "wasm trap:"). If Wasmtime changes its trap banner, guest traps
// will be misclassified as runner failures or leave host text in guest stderr.
fn strip_wasmtime_trap_stderr(
    stderr: &mut Vec<u8>,
    exited_ok: bool,
) -> Result<Option<ProcessExitObservation>, EngineError> {
    if exited_ok {
        return Ok(None);
    }
    let Some(start) = rfind_subslice(stderr, b"Error: failed to run ") else {
        return Ok(None);
    };
    let trailer = &stderr[start..];
    if !contains_subslice(trailer, b"\nCaused by:") {
        return Ok(None);
    }
    if contains_subslice(trailer, b"wasm trap:") {
        stderr.truncate(start);
        return Ok(Some(ProcessExitObservation::WasmTrap));
    }
    Err(EngineError::Failed(
        format!(
            "wasmtime runner failed before or outside guest completion: {}",
            String::from_utf8_lossy(trailer).trim()
        )
        .into(),
    ))
}

fn rfind_subslice(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    if needle.is_empty() || haystack.len() < needle.len() {
        return None;
    }
    haystack
        .windows(needle.len())
        .rposition(|window| window == needle)
}

fn contains_subslice(haystack: &[u8], needle: &[u8]) -> bool {
    !needle.is_empty()
        && haystack.len() >= needle.len()
        && haystack
            .windows(needle.len())
            .any(|window| window == needle)
}

// Bounded recursion depth for nested Wasm components so malformed inputs cannot
// blow the stack while scanning for shared memories.
const MAX_WASM_COMPONENT_SCAN_DEPTH: usize = 32;

/// Inspect a core Wasm binary (or component containing core modules) for a shared memory (`flags & 0x02`).
pub fn wasm_uses_shared_memory(bytes: &[u8]) -> bool {
    wasm_uses_shared_memory_bounded(bytes, MAX_WASM_COMPONENT_SCAN_DEPTH)
}

fn wasm_uses_shared_memory_bounded(bytes: &[u8], remaining_depth: usize) -> bool {
    if bytes.starts_with(b"\0asm\x01\0\0\0") {
        return core_module_uses_shared_memory(&bytes[8..]);
    }
    if remaining_depth > 0 && bytes.starts_with(b"\0asm\x0d\0\x01\0") {
        return component_uses_shared_memory(&bytes[8..], remaining_depth - 1);
    }
    false
}

fn component_uses_shared_memory(mut rest: &[u8], remaining_depth: usize) -> bool {
    while !rest.is_empty() {
        let (&id, after_id) = match rest.split_first() {
            Some(pair) => pair,
            None => break,
        };
        let Some((len, payload_start)) = read_leb_u32(after_id) else {
            break;
        };
        let len = len as usize;
        let Some(payload) = payload_start.get(..len) else {
            break;
        };
        rest = &payload_start[len..];
        if id == 1 && wasm_uses_shared_memory_bounded(payload, remaining_depth) {
            return true;
        }
    }
    false
}

fn core_module_uses_shared_memory(mut rest: &[u8]) -> bool {
    while !rest.is_empty() {
        let (&id, after_id) = match rest.split_first() {
            Some(pair) => pair,
            None => break,
        };
        // Standard core Wasm sections appear in strictly increasing section ID
        // order (custom section 0 may appear anywhere), so once we pass section
        // 5 (Memory), neither Import (2) nor Memory (5) can appear again.
        if id > 5 {
            break;
        }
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
    let Some((count, mut cur)) = read_leb_u32(payload) else {
        return false;
    };
    for _ in 0..count {
        let Some((mod_len, after_mod)) = read_leb_u32(cur) else {
            return false;
        };
        let Some(after_mod_name) = after_mod.get(mod_len as usize..) else {
            return false;
        };
        let Some((field_len, after_field)) = read_leb_u32(after_mod_name) else {
            return false;
        };
        let Some(after_field_name) = after_field.get(field_len as usize..) else {
            return false;
        };
        let Some((&kind, after_kind)) = after_field_name.split_first() else {
            return false;
        };
        cur = match kind {
            0x00 => match read_leb_u32(after_kind) {
                Some((_, next)) => next,
                None => return false,
            },
            0x01 => {
                let Some((_, after_reftype)) = after_kind.split_first() else {
                    return false;
                };
                match skip_limits(after_reftype) {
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
    let Some((count, mut cur)) = read_leb_u32(payload) else {
        return false;
    };
    for _ in 0..count {
        let Some((flags, next)) = skip_limits(cur) else {
            return false;
        };
        if (flags & 0x02) != 0 {
            return true;
        }
        cur = next;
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
    let (value, rest) = read_leb_u64(bytes)?;
    u32::try_from(value).ok().map(|narrow| (narrow, rest))
}

fn read_leb_u64(mut bytes: &[u8]) -> Option<(u64, &[u8])> {
    let mut result = 0u64;
    let mut shift = 0u32;
    loop {
        let (&byte, rest) = bytes.split_first()?;
        bytes = rest;
        if shift == 63 && (byte & 0x7e) != 0 {
            return None;
        }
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
    fn wasmtime_discovery_prefers_env_then_path_then_default() {
        let dir = platform_custody::temporary_directory::TemporaryDirectory::create(
            "wasmtime-discover",
            false,
        )
        .unwrap();
        let bin_name = if cfg!(windows) {
            "wasmtime.exe"
        } else {
            "wasmtime"
        };
        let env_dir = dir.path().join("env");
        let path_dir = dir.path().join("path");
        let def_dir = dir.path().join("default");
        std::fs::create_dir_all(&env_dir).unwrap();
        std::fs::create_dir_all(&path_dir).unwrap();
        std::fs::create_dir_all(&def_dir).unwrap();
        let env_bin = env_dir.join("custom-wasmtime");
        let path_bin = path_dir.join(bin_name);
        let def_bin = def_dir.join(bin_name);
        std::fs::write(&env_bin, b"").unwrap();
        std::fs::write(&path_bin, b"").unwrap();
        std::fs::write(&def_bin, b"").unwrap();

        let path_joined = std::env::join_paths([&path_dir]).unwrap();
        let missing = dir.path().join("missing-wasmtime");
        let fallbacks = [missing.clone(), def_bin.clone()];
        assert_eq!(
            discover_wasmtime_with(Some(env_bin.as_os_str()), Some(&path_joined), &fallbacks)
                .unwrap(),
            env_bin
        );
        assert_eq!(
            discover_wasmtime_with(None, Some(&path_joined), &fallbacks).unwrap(),
            path_bin
        );
        assert_eq!(
            discover_wasmtime_with(None, None, &fallbacks).unwrap(),
            def_bin
        );

        assert!(matches!(
            discover_wasmtime_with(Some(missing.as_os_str()), Some(&path_joined), &fallbacks),
            Err(EngineError::Unavailable(_))
        ));
        assert!(matches!(
            discover_wasmtime_with(None, None, std::slice::from_ref(&missing)),
            Err(EngineError::Unavailable(_))
        ));
    }

    #[test]
    fn shared_memory_scanner_detects_shared_and_unshared_memories() {
        // Core module with 1 unshared memory (min=1)
        let unshared = [
            0x00, b'a', b's', b'm', 0x01, 0x00, 0x00, 0x00, // header
            0x05, 0x03, 0x01, 0x00, 0x01, // section 5: count 1, flags 0x00, min 1
        ];
        assert!(!wasm_uses_shared_memory(&unshared));

        // Core module with 1 shared memory (flags=0x03, min=1, max=16)
        let shared = [
            0x00, b'a', b's', b'm', 0x01, 0x00, 0x00, 0x00, // header
            0x05, 0x04, 0x01, 0x03, 0x01,
            0x10, // section 5: count 1, flags 0x03, min 1, max 16
        ];
        assert!(wasm_uses_shared_memory(&shared));

        // Memory64 shared memory (flags=0x07, min=1, max=16)
        let shared64 = [
            0x00, b'a', b's', b'm', 0x01, 0x00, 0x00, 0x00, // header
            0x05, 0x04, 0x01, 0x07, 0x01, 0x10,
        ];
        assert!(wasm_uses_shared_memory(&shared64));

        // Core module importing a shared memory in section 2, wrapped in a component (section 1)
        let imported_shared = [
            0x00, b'a', b's', b'm', 0x01, 0x00, 0x00, 0x00, // core header
            0x02, 0x09, 0x01, // import section, 9 bytes, 1 import
            0x01, b'e', 0x01, b'm', // module "e", field "m"
            0x02, 0x03, 0x01, 0x04, // memory import, flags=0x03 (shared+max), min=1, max=4
        ];
        assert!(wasm_uses_shared_memory(&imported_shared));
        let mut component = vec![
            0x00,
            b'a',
            b's',
            b'm',
            0x0d,
            0x00,
            0x01,
            0x00, // component header
            0x01,
            imported_shared.len() as u8, // core module section
        ];
        component.extend_from_slice(&imported_shared);
        assert!(wasm_uses_shared_memory(&component));

        // LEB128 u64 boundary: accepts u64::MAX, rejects overflow on the 10th byte
        let max_u64_leb = [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x01];
        assert_eq!(read_leb_u64(&max_u64_leb), Some((u64::MAX, &[][..])));
        let overflow_u64_leb = [0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x02];
        assert_eq!(read_leb_u64(&overflow_u64_leb), None);
    }

    #[test]
    fn strips_wasmtime_trap_trailer_preserving_guest_stderr() {
        let mut stderr = b"before-trap\nError: failed to run main module `foo.wasm`\n\nCaused by:\n    0: wasm trap: wasm `unreachable` instruction executed\n".to_vec();
        let trap = strip_wasmtime_trap_stderr(&mut stderr, false).unwrap();
        assert_eq!(trap, Some(ProcessExitObservation::WasmTrap));
        assert_eq!(stderr, b"before-trap\n");

        let mut non_trap =
            b"Error: failed to run main module `foo.wasm`\n\nCaused by:\n    unknown import\n"
                .to_vec();
        assert!(matches!(
            strip_wasmtime_trap_stderr(&mut non_trap, false),
            Err(EngineError::Failed(_))
        ));
    }
}
