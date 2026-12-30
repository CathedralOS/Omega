//! Explicit shipped Format 332 stdlib `.psi` artifact discovery, live-source
//! BLAKE3 digest computation, and zero-copy `mmap` proof-ledger verification.
//!
//! Zero implicit caches: this module never creates directories, never writes to
//! disk, and never reads `.cache` or `$TEMP`. If the explicit shipped directory
//! is absent or any BLAKE3, compiler binary identity, or live source digest
//! check fails, callers fail closed cleanly to ordinary cold compilation from
//! `source/library`.

use build_consent::source_acquisition::capture::CapturedSourceTree;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use terminal_codec::proof_ledger::MappedProofLedger;
use wire::digest_encoder::DomainDigestEncoder;

const BUILD_SOURCE_DIGEST_DOMAIN: &[u8] = b"omega-stdlib-build-psi-source-v1\0";
const PRODUCT_SOURCE_DIGEST_DOMAIN: &[u8] = b"omega-stdlib-product-psi-source-v1\0";

/// Explicit per-invocation policy controlling whether verified shipped stdlib
/// `.psi` artifacts may be consulted. Replaces process-global/TLS disable flags.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum StdlibReusePolicy {
    /// Consult verified shipped stdlib `.psi` artifacts when present and matching.
    #[default]
    Enabled,
    /// Never consult shipped stdlib `.psi` artifacts (used by `--verify`,
    /// `--floor-only`, and stdlib emission).
    Disabled,
}

impl StdlibReusePolicy {
    pub const fn is_enabled(self) -> bool {
        matches!(self, Self::Enabled)
    }
}

/// Resolves the explicit shipped stdlib `.psi` directory under `policy`, if present:
/// 1. `OMEGA_STDLIB_PSI_DIR` (empty string or non-absolute value such as `"off"`
///    fails closed as `None`; absolute existing directories are accepted).
/// 2. `<install>/lib/omega/stdlib` beside the installed `omega` executable.
/// 3. `<exe_dir>/stdlib` in non-release development checkouts.
pub fn shipped_stdlib_dir(policy: StdlibReusePolicy) -> Option<PathBuf> {
    if !policy.is_enabled() {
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

/// Session-scoped memoized table of verified shipped stdlib Product proof
/// ledgers keyed by `(psi_path, compiler_identity, source_digest)`.
/// Owned directly by one build invocation (`ProductStage`) — zero process-global
/// locks or thread-local flags, released automatically when the stage drops.
#[derive(Debug, Default)]
pub struct StdlibLedgerSession {
    policy: StdlibReusePolicy,
    entries: Vec<SessionLedgerEntry>,
}

#[derive(Debug)]
struct SessionLedgerEntry {
    psi_path: PathBuf,
    compiler_identity: [u8; 32],
    source_digest: [u8; 32],
    ledger: Option<Arc<MappedProofLedger>>,
}

impl StdlibLedgerSession {
    pub const fn new(policy: StdlibReusePolicy) -> Self {
        Self {
            policy,
            entries: Vec::new(),
        }
    }

    pub const fn policy(&self) -> StdlibReusePolicy {
        self.policy
    }

    pub fn set_policy(&mut self, policy: StdlibReusePolicy) {
        self.policy = policy;
        if !policy.is_enabled() {
            self.entries.clear();
        }
    }

    pub fn shipped_stdlib_dir(&self) -> Option<PathBuf> {
        shipped_stdlib_dir(self.policy)
    }

    /// Opens and verifies `<stdlib_dir>/product/<target>/<pkg>.psi` via zero-copy
    /// `MappedPsiFile` without unpacking semantic tables or eagerly decoding
    /// unused machine proof seals. Fails closed (`None`) when disabled or on any
    /// missing, truncated, tampered, or mismatched artifact.
    pub fn load_verified_product_ledger(
        &mut self,
        package_name: &str,
        target_name: &str,
        package_tree: &CapturedSourceTree,
        core_tree: &CapturedSourceTree,
    ) -> Option<Arc<MappedProofLedger>> {
        let stdlib_dir = self.shipped_stdlib_dir()?;
        let compiler = compiler_identity::compiler_identity();
        let expected_source_digest =
            bundled_product_source_digest(package_name, target_name, package_tree, core_tree);
        let psi_path = stdlib_product_psi_path(&stdlib_dir, target_name, package_name);

        if let Some(existing) = self.entries.iter().find(|entry| {
            entry.psi_path == psi_path
                && entry.compiler_identity == compiler
                && entry.source_digest == expected_source_digest
        }) {
            return existing.ledger.clone();
        }

        let verified = terminal_codec::MappedPsiFile::open(&psi_path)
            .ok()
            .and_then(|mapped| {
                terminal_codec::CanonicalTerminalArtifact::open_verified_proof_ledger(
                    Arc::new(mapped),
                    compiler,
                    Some(expected_source_digest),
                )
            });
        self.entries.push(SessionLedgerEntry {
            psi_path,
            compiler_identity: compiler,
            source_digest: expected_source_digest,
            ledger: verified.clone(),
        });
        verified
    }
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
    fn disabled_reuse_policy_suppresses_stdlib_dir_and_session_loads() {
        assert_eq!(StdlibReusePolicy::default(), StdlibReusePolicy::Enabled);
        assert!(shipped_stdlib_dir(StdlibReusePolicy::Disabled).is_none());
        let mut session = StdlibLedgerSession::new(StdlibReusePolicy::Disabled);
        assert_eq!(session.policy(), StdlibReusePolicy::Disabled);
        assert!(session.shipped_stdlib_dir().is_none());
        let pkg = single_file_tree("build.omg", b"machine build() {}");
        let core = single_file_tree("core.omg", b"public data Core {}");
        assert!(
            session
                .load_verified_product_ledger("system", "linux_x86_64", &pkg, &core)
                .is_none()
        );
    }
}
