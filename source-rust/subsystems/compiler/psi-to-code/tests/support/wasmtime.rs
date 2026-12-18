// We provide cross-platform `wasmtime` binary discovery for `native-compiler`
// WebAssembly integration tests.

use std::path::PathBuf;

fn fallback_wasmtime_paths() -> Vec<PathBuf> {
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

fn format_fallback_paths(paths: &[PathBuf]) -> String {
    paths
        .iter()
        .map(|path| path.display().to_string())
        .collect::<Vec<_>>()
        .join(", ")
}

/// Locate `wasmtime` via `OMEGA_WASMTIME_BIN`, `PATH`, or standard host install directories.
#[allow(dead_code)]
pub fn discover_wasmtime() -> Option<PathBuf> {
    if let Some(raw) = std::env::var_os("OMEGA_WASMTIME_BIN").filter(|value| !value.is_empty()) {
        let candidate = PathBuf::from(raw);
        return candidate.is_file().then_some(candidate);
    }
    if let Some(path_entries) = std::env::var_os("PATH") {
        #[cfg(windows)]
        let binary_names = ["wasmtime.exe", "wasmtime"];
        #[cfg(not(windows))]
        let binary_names = ["wasmtime"];
        for directory in std::env::split_paths(&path_entries) {
            for binary_name in binary_names {
                let candidate = directory.join(binary_name);
                if candidate.is_file() {
                    return Some(candidate);
                }
            }
        }
    }
    fallback_wasmtime_paths()
        .into_iter()
        .find(|candidate| candidate.is_file())
}

/// Return the discovered `wasmtime` executable or panic with every checked location.
#[allow(dead_code)]
pub fn require_wasmtime(suite_name: &str) -> PathBuf {
    discover_wasmtime().unwrap_or_else(|| {
        let fallbacks = format_fallback_paths(&fallback_wasmtime_paths());
        panic!(
            "wasmtime is required for {suite_name} (checked OMEGA_WASMTIME_BIN, PATH, and {fallbacks})"
        )
    })
}
