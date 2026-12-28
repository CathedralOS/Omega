//! Explicit shipped Format 330 stdlib `.psi` artifact discovery, live-source
//! BLAKE3 digest computation, and zero-copy `mmap` proof-ledger verification.
//!
//! Zero implicit caches: this module never creates directories, never writes to
//! disk, and never reads `.cache` or `$TEMP`. If the explicit shipped directory
//! is absent or any BLAKE3, compiler binary identity, or live source digest
//! check fails, callers fail closed cleanly to ordinary cold compilation from
//! `source/library`.

use build_consent::source_acquisition::capture::CapturedSourceTree;
use std::cell::Cell;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, OnceLock};
use terminal_codec::proof_ledger::MappedStdlibLedger;
use wire::digest_encoder::DomainDigestEncoder;

const BUILD_SOURCE_DIGEST_DOMAIN: &[u8] = b"omega-stdlib-build-psi-source-v1\0";
const PRODUCT_SOURCE_DIGEST_DOMAIN: &[u8] = b"omega-stdlib-product-psi-source-v1\0";

thread_local! {
    /// Scoped disable counter used by `--verify` and `--floor-only` checks so
    /// every verification run starts fresh without consulting shipped `.psi`.
    static STDLIB_PSI_DISABLED: Cell<u32> = const { Cell::new(0) };
}

struct DisableGuard;

impl Drop for DisableGuard {
    fn drop(&mut self) {
        STDLIB_PSI_DISABLED.with(|counter| {
            counter.set(counter.get().saturating_sub(1));
        });
    }
}

/// Runs `body` with shipped stdlib `.psi` reuse disabled on this thread.
pub fn with_stdlib_psi_disabled<R>(body: impl FnOnce() -> R) -> R {
    STDLIB_PSI_DISABLED.with(|counter| {
        counter.set(counter.get().saturating_add(1));
    });
    let _guard = DisableGuard;
    body()
}

/// Returns `true` when shipped stdlib `.psi` loading is explicitly suppressed
/// (for `--verify`, `--floor-only`, or emission runs).
pub fn stdlib_psi_disabled() -> bool {
    STDLIB_PSI_DISABLED.with(|counter| counter.get() > 0)
}

/// Resolves the explicit shipped stdlib `.psi` directory, if present:
/// 1. `OMEGA_STDLIB_PSI_DIR` (empty string or non-absolute value such as `"off"`
///    fails closed as `None`; absolute existing directories are accepted).
/// 2. `<install>/lib/omega/stdlib` beside the installed `omega` executable.
/// 3. `<exe_dir>/stdlib` in non-release development checkouts.
pub fn shipped_stdlib_dir() -> Option<PathBuf> {
    if stdlib_psi_disabled() {
        return None;
    }
    if let Some(explicit) = std::env::var_os("OMEGA_STDLIB_PSI_DIR") {
        if explicit.is_empty() {
            return None;
        }
        let path = PathBuf::from(explicit);
        if !path.is_absolute() || !path.is_dir() {
            return None;
        }
        return Some(path);
    }
    let executable = std::env::current_exe().ok()?.canonicalize().ok()?;
    if let Some(installation) = executable.parent().and_then(Path::parent) {
        let installed = installation.join("lib").join("omega").join("stdlib");
        if installed.is_dir() {
            return Some(installed);
        }
    }
    if option_env!("OMEGA_RELEASE_LIBRARY_SHA256").is_none()
        && let Some(exe_dir) = executable.parent()
    {
        let dev_dir = exe_dir.join("stdlib");
        if dev_dir.is_dir() {
            return Some(dev_dir);
        }
    }
    None
}

/// Canonical path for a shipped stdlib Build `.psi` artifact.
pub fn stdlib_build_psi_path(stdlib_dir: &Path, package_name: &str) -> PathBuf {
    stdlib_dir.join("build").join(format!("{package_name}.psi"))
}

/// Canonical path for a shipped stdlib Product `.psi` artifact.
pub fn stdlib_product_psi_path(
    stdlib_dir: &Path,
    target_name: &str,
    package_name: &str,
) -> PathBuf {
    stdlib_dir
        .join("product")
        .join(target_name)
        .join(format!("{package_name}.psi"))
}

/// The release inventory is shared by emission and selection. Supplementary
/// products are ordinary checked programs, bound to the same live source tree
/// as their owner but with distinct file names and digest domains.
#[derive(Clone, Copy)]
pub enum StdlibProduct<'a> {
    Package(&'a str),
    Core,
    Buffers,
}

impl<'a> StdlibProduct<'a> {
    pub fn name(self) -> &'a str {
        match self {
            Self::Package(name) => name,
            Self::Core => "core",
            Self::Buffers => "system.buffers",
        }
    }
}

pub fn bundled_products(package: &str) -> impl Iterator<Item = StdlibProduct<'_>> {
    let primary = if package == "core" {
        StdlibProduct::Core
    } else {
        StdlibProduct::Package(package)
    };
    std::iter::once(primary).chain((package == "system").then_some(StdlibProduct::Buffers))
}

/// Reads `<library_root>/packages.tsv` into `(package_name, directory_name)` pairs.
pub fn bundled_package_entries(library_root: &Path) -> Result<Vec<(String, String)>, String> {
    let catalog_path = library_root.join(super::toolchain_library::PACKAGE_CATALOG);
    let text = std::fs::read_to_string(&catalog_path).map_err(|error| {
        format!(
            "cannot read bundled package catalog {}: {error}",
            catalog_path.display()
        )
    })?;
    let mut entries = Vec::new();
    for raw_line in text.lines() {
        let line = raw_line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let Some((name, directory)) = line.split_once('\t') else {
            return Err(format!("malformed bundled package catalog line: `{line}`"));
        };
        let name = name.trim();
        let directory = directory.trim();
        if name.is_empty() || directory.is_empty() {
            return Err(format!("empty bundled package catalog entry: `{line}`"));
        }
        entries.push((name.to_owned(), directory.to_owned()));
    }
    Ok(entries)
}

/// Returns the bundled package name when `canonical_package_root` matches an
/// exact entry in `<toolchain_library::root()>/packages.tsv`.
pub fn bundled_package_name_for_root(canonical_package_root: &Path) -> Option<String> {
    let library_root = super::toolchain_library::root().ok()?;
    let relative = canonical_package_root.strip_prefix(&library_root).ok()?;
    let directory = relative.to_str()?;
    let entries = bundled_package_entries(&library_root).ok()?;
    entries
        .into_iter()
        .find_map(|(name, dir)| (dir == directory).then_some(name))
}

/// Domain-separated BLAKE3 digest committing to every live source byte that
/// governs a bundled package's Build `.psi` artifact.
pub fn bundled_build_source_digest(
    package_name: &str,
    package_tree: &CapturedSourceTree,
    core_tree: &CapturedSourceTree,
    build_library_tree: Option<&CapturedSourceTree>,
) -> [u8; 32] {
    let mut encoder = DomainDigestEncoder::new(BUILD_SOURCE_DIGEST_DOMAIN);
    encoder.bytes(package_name.as_bytes());
    encoder.raw(&package_tree.tree_digest());
    encoder.raw(&core_tree.tree_digest());
    match build_library_tree {
        Some(tree) => {
            encoder.bool(true);
            encoder.raw(&tree.tree_digest());
        }
        None => encoder.bool(false),
    }
    let prelude = crate::build_declarations::shared_build_prelude();
    encoder.bytes(prelude.declarations.as_bytes());
    encoder.u64(prelude.modules.len() as u64);
    for &(namespace, ref text) in &prelude.modules {
        encoder.bytes(namespace.as_bytes());
        encoder.bytes(text.as_bytes());
    }
    encoder.finish()
}

/// Domain-separated BLAKE3 digest committing to every live source byte that
/// governs a bundled package's target-partitioned Product `.psi` proof ledger.
pub fn bundled_product_source_digest(
    package_name: &str,
    target_name: &str,
    package_tree: &CapturedSourceTree,
    core_tree: &CapturedSourceTree,
) -> [u8; 32] {
    let mut encoder = DomainDigestEncoder::new(PRODUCT_SOURCE_DIGEST_DOMAIN);
    encoder.bytes(package_name.as_bytes());
    encoder.bytes(target_name.as_bytes());
    encoder.raw(&package_tree.tree_digest());
    encoder.raw(&core_tree.tree_digest());
    encoder.finish()
}

/// In-process memoized verified stdlib Product ledgers keyed by
/// `(stdlib_dir, compiler_identity, source_digest)`. Never persists across
/// invocations and never masks live source edits because `source_digest` is
/// derived freshly from the live `CapturedSourceTree`.
type RetainedLedgerEntry = (PathBuf, [u8; 32], [u8; 32], Option<Arc<MappedStdlibLedger>>);

static RETAINED_STDLIB_LEDGERS: OnceLock<Mutex<Vec<RetainedLedgerEntry>>> = OnceLock::new();

fn retained_ledgers() -> &'static Mutex<Vec<RetainedLedgerEntry>> {
    RETAINED_STDLIB_LEDGERS.get_or_init(|| Mutex::new(Vec::new()))
}

/// Releases process-local verified stdlib Product ledgers when an invocation
/// clears its retained bundled records.
pub fn clear_in_process_stdlib_ledgers() {
    if let Some(table) = RETAINED_STDLIB_LEDGERS.get()
        && let Ok(mut guard) = table.lock()
    {
        guard.clear();
        guard.shrink_to_fit();
    }
}

/// Opens and verifies `<stdlib_dir>/product/<target>/<pkg>.psi` via zero-copy
/// `MappedPsiFile` without unpacking semantic tables or eagerly decoding unused
/// machine proof seals. Fails closed (`None`) on missing, truncated, tampered,
/// or mismatched artifacts.
pub fn load_verified_stdlib_product_ledger(
    package_name: &str,
    target_name: &str,
    package_tree: &CapturedSourceTree,
    core_tree: &CapturedSourceTree,
) -> Option<Arc<MappedStdlibLedger>> {
    let stdlib_dir = shipped_stdlib_dir()?;
    let compiler = compiler_identity::compiler_identity();
    let expected_source_digest =
        bundled_product_source_digest(package_name, target_name, package_tree, core_tree);
    let psi_path = stdlib_product_psi_path(&stdlib_dir, target_name, package_name);

    if let Ok(guard) = retained_ledgers().lock()
        && let Some((_, _, _, cached)) = guard.iter().find(|(path, comp, digest, _)| {
            *path == psi_path && *comp == compiler && *digest == expected_source_digest
        })
    {
        return cached.clone();
    }

    let verified = terminal_codec::MappedPsiFile::open(&psi_path)
        .ok()
        .and_then(|mapped| {
            terminal_codec::CanonicalTerminalArtifact::open_verified_stdlib_ledger(
                Arc::new(mapped),
                compiler,
                expected_source_digest,
            )
        });
    if let Ok(mut guard) = retained_ledgers().lock()
        && !guard.iter().any(|(path, comp, digest, _)| {
            *path == psi_path && *comp == compiler && *digest == expected_source_digest
        })
    {
        guard.push((psi_path, compiler, expected_source_digest, verified.clone()));
    }
    verified
}

#[cfg(test)]
mod tests {
    use super::*;
    use build_consent::source_acquisition::capture::{CapturedSourceNode, SlabBytes};

    fn single_file_tree(name: &str, bytes: &[u8]) -> CapturedSourceTree {
        CapturedSourceTree::new([(
            PathBuf::from(name),
            CapturedSourceNode::File {
                bytes: SlabBytes::from(bytes),
                executable: false,
            },
        )])
        .unwrap()
    }

    #[test]
    fn source_digests_commit_to_package_core_build_library_and_target() {
        let pkg = single_file_tree("build.omg", b"machine build() {}");
        let pkg_edited = single_file_tree("build.omg", b"machine build() { }");
        let core = single_file_tree("core.omg", b"public data Core {}");
        let core_edited = single_file_tree("core.omg", b"public data Core { x: u8; }");
        let build_lib = single_file_tree("dependency.omg", b"public data Dep {}");

        let build_base = bundled_build_source_digest("system", &pkg, &core, Some(&build_lib));
        assert_eq!(
            build_base,
            bundled_build_source_digest("system", &pkg, &core, Some(&build_lib))
        );
        assert_ne!(
            build_base,
            bundled_build_source_digest("system", &pkg_edited, &core, Some(&build_lib))
        );
        assert_ne!(
            build_base,
            bundled_build_source_digest("system", &pkg, &core_edited, Some(&build_lib))
        );
        assert_ne!(
            build_base,
            bundled_build_source_digest("system", &pkg, &core, None)
        );
        assert_ne!(
            build_base,
            bundled_build_source_digest("window", &pkg, &core, Some(&build_lib))
        );

        let prod_win = bundled_product_source_digest("system", "windows_x86_64", &pkg, &core);
        let prod_linux = bundled_product_source_digest("system", "linux_x86_64", &pkg, &core);
        assert_ne!(prod_win, prod_linux);
        assert_ne!(
            prod_win,
            bundled_product_source_digest("system", "windows_x86_64", &pkg_edited, &core)
        );
    }

    #[test]
    fn disable_guard_nests_and_restores_cleanly() {
        assert!(!stdlib_psi_disabled());
        with_stdlib_psi_disabled(|| {
            assert!(stdlib_psi_disabled());
            with_stdlib_psi_disabled(|| {
                assert!(stdlib_psi_disabled());
            });
            assert!(stdlib_psi_disabled());
        });
        assert!(!stdlib_psi_disabled());
    }
}
