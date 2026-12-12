use crate::lock::{PackageLock, PackageLockError, PackageLockRecoveryLimits};

/// A host can pin an existing application package lock for saved Psi programs.
/// Only the host selects this path and digest. Artifact and current-directory
/// contents play no part in selecting an installation.
pub struct ReviewedHostPackages(PackageLock);

impl ReviewedHostPackages {
    pub fn open(path: &std::path::Path, expected_blake3: &str) -> Result<Self, String> {
        use std::io::Read;
        if !path.is_absolute() {
            return Err("the host package lock path must be absolute".into());
        }
        let expected = decode_hex_digest_ignore_case(expected_blake3)
            .ok_or("the host package lock pin must be a 64-digit hexadecimal BLAKE3 digest")?;
        let limits = PackageLockRecoveryLimits::default();
        let file = std::fs::File::open(path)
            .map_err(|e| format!("cannot open host package lock {}: {e}", path.display()))?;
        let initial_capacity = file
            .metadata()
            .ok()
            .map(|metadata| metadata.len().min(limits.maximum_bytes as u64) as usize)
            .unwrap_or(0);
        let mut bytes = Vec::with_capacity(initial_capacity);
        file.take(limits.maximum_bytes as u64 + 1)
            .read_to_end(&mut bytes)
            .map_err(|e| format!("cannot read host package lock {}: {e}", path.display()))?;
        if bytes.len() > limits.maximum_bytes {
            return Err(PackageLockError::ByteLimitExceeded.to_string());
        }
        if crate::digest_encoder::content_identity(&bytes) != expected {
            return Err("host package lock differs from its approved BLAKE3 digest".into());
        }
        let text =
            std::str::from_utf8(&bytes).map_err(|e| format!("host package lock text: {e}"))?;
        PackageLock::recover_text(text, limits)
            .map(Self)
            .map_err(|e| e.to_string())
    }

    pub fn providers(
        &self,
        profile: target::TargetProfile,
    ) -> Result<host_provider_inputs::InstalledPackageProviders, String> {
        use declaration_scope::ProductDeclarationScope;
        let target = self.0.target(profile).ok_or_else(|| {
            format!(
                "host package lock has no reviewed {} installation",
                profile.target_name()
            )
        })?;
        if !matches!(
            target.source().root_role(),
            crate::declarations::BuildDeclarationKind::Application
                | crate::declarations::BuildDeclarationKind::SharedLibrary
        ) {
            return Err(
                "host package permissions must come from an application or shared-library root"
                    .into(),
            );
        }
        let root = target.source().root().selected().key().identity();
        let mut packages = Vec::with_capacity(target.occurrences().len());
        let mut bindings = Vec::new();
        let mut root_grants = None;
        for occurrence in target
            .occurrences()
            .iter()
            .filter(|row| row.context().purpose().is_product())
        {
            let package = occurrence.acceptance().package();
            let compilation = occurrence.compilation();
            packages.push(package);
            bindings.extend(compilation.native_bindings().iter().cloned());
            if package == root {
                root_grants = Some(compilation.semantic_bindings());
            }
        }
        let dependencies = target
            .source()
            .dependency_requests()
            .iter()
            .filter(|edge| edge.purpose().is_product())
            .map(|edge| {
                (
                    edge.requester().identity(),
                    edge.selected().key().identity(),
                )
            });
        let declarations =
            ProductDeclarationScope::from_direct_dependencies(&packages, dependencies);
        let root_grants =
            root_grants.ok_or_else(|| PackageLockError::OccurrenceCoverage.to_string())?;
        let mut previous_role = None;
        let mut seen_roles = Vec::new();
        for (grant_index, binding) in root_grants.iter().enumerate() {
            if !declarations.allows_declaration_selection(binding.package(), binding.package()) {
                return Err(
                    "host semantic role names a package outside its Product dependencies".into(),
                );
            }
            let role = binding.role();
            if !seen_roles.is_empty() {
                if !insert_sorted_unique_role(&mut seen_roles, role) {
                    return Err("host application supplies a semantic role more than once".into());
                }
            } else if previous_role.is_none_or(|previous| previous < role) {
                previous_role = Some(role);
            } else if previous_role == Some(role) {
                return Err("host application supplies a semantic role more than once".into());
            } else {
                // Prior roles were strictly ascending, so extending directly seeds
                // a strictly sorted table without re-sorting.
                seen_roles.reserve(root_grants.len());
                seen_roles.extend(root_grants[..grant_index].iter().map(|prior| prior.role()));
                if !insert_sorted_unique_role(&mut seen_roles, role) {
                    return Err("host application supplies a semantic role more than once".into());
                }
            }
        }
        Ok(host_provider_inputs::InstalledPackageProviders::new(
            profile,
            bindings,
            declarations,
            root_grants.into(),
        ))
    }
}

fn insert_sorted_unique_role<T: Ord>(seen_roles: &mut Vec<T>, role: T) -> bool {
    let Some(last) = seen_roles.last() else {
        seen_roles.push(role);
        return true;
    };
    let last_index = seen_roles.len() - 1;
    match last.cmp(&role) {
        std::cmp::Ordering::Less => {
            seen_roles.push(role);
            return true;
        }
        std::cmp::Ordering::Equal => return false,
        std::cmp::Ordering::Greater => {}
    }
    if last_index == 0 {
        seen_roles.insert(0, role);
        return true;
    }
    match seen_roles[0].cmp(&role) {
        std::cmp::Ordering::Greater => {
            seen_roles.insert(0, role);
            return true;
        }
        std::cmp::Ordering::Equal => return false,
        std::cmp::Ordering::Less => {}
    }
    if last_index == 1 {
        seen_roles.insert(1, role);
        return true;
    }
    match seen_roles[1..last_index].binary_search(&role) {
        Ok(_) => false,
        Err(offset) => {
            seen_roles.insert(offset + 1, role);
            true
        }
    }
}

fn decode_hex_digest_ignore_case(text: &str) -> Option<[u8; 32]> {
    let bytes = text.as_bytes();
    if bytes.len() != 64 {
        return None;
    }
    let mut digest = [0u8; 32];
    let (pairs, _) = bytes.as_chunks::<2>();
    for (slot, &[hi, lo]) in digest.iter_mut().zip(pairs) {
        let high = ascii_hex_nibble(hi)?;
        let low = ascii_hex_nibble(lo)?;
        *slot = (high << 4) | low;
    }
    Some(digest)
}

fn ascii_hex_nibble(byte: u8) -> Option<u8> {
    match byte {
        b'0'..=b'9' => Some(byte - b'0'),
        b'a'..=b'f' => Some(byte - b'a' + 10),
        b'A'..=b'F' => Some(byte - b'A' + 10),
        _ => None,
    }
}
