// Direct package permissions for choosing declarations during compilation.
//
// `PackageDeclarationScope` stores each package's allowed declaration owners
// (itself plus its direct dependencies) in a flat CSR layout: `requesters` is
// sorted and deduplicated, `owner_offsets` holds prefix offsets into `owner_pool`,
// and each requester's slice in `owner_pool` is sorted and deduplicated. Lookups
// binary-search `requesters` and the slice; `require_current` checks monotonic
// grant preservation with a linear sorted-subset merge (`is_sorted_subset`).
// Edges mentioning packages outside `requesters` are ignored.

// This crate decides only whether an already-resolved declaration selection is
// permitted. It does not resolve names, grant execution effects, or change what
// a name resolves to — which is why a retained check that passed with fewer
// grants remains valid after new grants are added.

// Custody-level enforcement lives in `custody.rs`; unit tests at the bottom of
// both files cover direct vs. transitive edges, monotonic reuse, diagnostic
// labeling, and closed-contract custody.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

mod custody;
pub use custody::require_declaration_selection;

use semantic_vocabulary::PackageKeyIdentity;
use std::sync::Arc;

pub trait DeclarationSelectionAuthority: Send + Sync {
    fn allows_declaration_selection(
        &self,
        requester: PackageKeyIdentity,
        owner: PackageKeyIdentity,
    ) -> bool;
    fn package_label(&self, identity: PackageKeyIdentity) -> String;
}

/// Each requester can name its own declarations and those of its direct dependencies.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackageDeclarationScope {
    requesters: Vec<PackageKeyIdentity>, // Sorted, unique requesting packages.
    owner_offsets: Vec<u32>, // CSR prefix offsets into `owner_pool` (`len == requesters.len() + 1`).
    owner_pool: Vec<PackageKeyIdentity>, // Concatenated sorted, unique allowed owners per requester.
    names: Option<Vec<(PackageKeyIdentity, Arc<str>)>>, // Sorted diagnostic labels only; never affects selection authority.
}

pub use PackageDeclarationScope as ProductDeclarationScope;

impl PackageDeclarationScope {
    pub fn from_direct_dependencies<'a>(
        packages: impl IntoIterator<Item = &'a PackageKeyIdentity>,
        edges: impl IntoIterator<Item = (PackageKeyIdentity, PackageKeyIdentity)>,
    ) -> Self {
        let mut requesters = packages.into_iter().copied().collect::<Vec<_>>();
        // Pre-scan order so already-sorted caller lists skip `sort_unstable` and `dedup`.
        let (mut requesters_need_sort, mut requesters_need_dedup) = (false, false);
        for pair in requesters.windows(2) {
            match pair[0].cmp(&pair[1]) {
                std::cmp::Ordering::Less => {}
                std::cmp::Ordering::Equal => requesters_need_dedup = true,
                std::cmp::Ordering::Greater => {
                    requesters_need_sort = true;
                    requesters_need_dedup = true;
                    break;
                }
            }
        }
        if requesters_need_sort {
            requesters.sort_unstable();
        }
        if requesters_need_dedup {
            requesters.dedup();
        }
        let mut pairs = Vec::with_capacity(requesters.len());
        for (index, &package) in requesters.iter().enumerate() {
            pairs.push((index as u32, package));
        }
        for (requester, owner) in edges {
            if find_sorted_package(&requesters, owner).is_some()
                && let Some(requester_index) = find_sorted_package(&requesters, requester)
            {
                pairs.push((requester_index as u32, owner));
            }
        }
        let (mut pairs_need_sort, mut pairs_need_dedup) = (false, false);
        for pair in pairs.windows(2) {
            match pair[0].cmp(&pair[1]) {
                std::cmp::Ordering::Less => {}
                std::cmp::Ordering::Equal => pairs_need_dedup = true,
                std::cmp::Ordering::Greater => {
                    pairs_need_sort = true;
                    pairs_need_dedup = true;
                    break;
                }
            }
        }
        if pairs_need_sort {
            pairs.sort_unstable();
        }
        if pairs_need_dedup {
            pairs.dedup();
        }
        let mut owner_offsets = Vec::with_capacity(requesters.len() + 1);
        let mut owner_pool = Vec::with_capacity(pairs.len());
        let mut cursor = 0usize;
        for requester_index in 0..requesters.len() {
            owner_offsets.push(owner_pool.len() as u32);
            while cursor < pairs.len() && pairs[cursor].0 as usize == requester_index {
                owner_pool.push(pairs[cursor].1);
                cursor += 1;
            }
        }
        owner_offsets.push(owner_pool.len() as u32);
        Self {
            requesters,
            owner_offsets,
            owner_pool,
            names: None,
        }
    }

    pub fn with_package_names(
        mut self,
        names: impl IntoIterator<Item = (PackageKeyIdentity, String)>,
    ) -> Self {
        let mut flat: Vec<(PackageKeyIdentity, Arc<str>)> = names
            .into_iter()
            .map(|(identity, name)| (identity, Arc::from(name)))
            .collect();
        let (mut needs_sort, mut needs_dedup) = (false, false);
        for pair in flat.windows(2) {
            match pair[0].0.cmp(&pair[1].0) {
                std::cmp::Ordering::Less => {}
                std::cmp::Ordering::Equal => needs_dedup = true,
                std::cmp::Ordering::Greater => {
                    needs_sort = true;
                    needs_dedup = true;
                    break;
                }
            }
        }
        if needs_sort {
            flat.sort_by_key(|entry| entry.0);
        }
        if needs_dedup {
            let mut write_index = 0usize;
            for read_index in 0..flat.len() {
                if write_index > 0 && flat[write_index - 1].0 == flat[read_index].0 {
                    flat.swap(write_index - 1, read_index);
                } else {
                    if write_index != read_index {
                        flat.swap(write_index, read_index);
                    }
                    write_index += 1;
                }
            }
            flat.truncate(write_index);
        }
        self.names = Some(flat);
        self
    }

    fn owners_of(&self, requester: PackageKeyIdentity) -> Option<&[PackageKeyIdentity]> {
        let index = find_sorted_package(&self.requesters, requester)?;
        let start = self.owner_offsets[index] as usize;
        let end = self.owner_offsets[index + 1] as usize;
        Some(&self.owner_pool[start..end])
    }

    /// Whether source checked under `previous` may be reused under `current`.
    ///
    /// Each requester must keep every package it was allowed to select.
    /// A grant only decides whether an already resolved selection is
    /// permitted; it never changes what a name resolves to. A retained check
    /// that passed with fewer grants therefore still passes with more.
    ///
    /// No scope means a package selects only its own and toolchain
    /// declarations, the smallest grant any current scope can give it.
    /// Losing a grant, or losing the scope, requires a new check.
    pub fn require_current(
        previous: Option<&Self>,
        current: Option<&Self>,
        requesters: impl IntoIterator<Item = PackageKeyIdentity>,
    ) -> Result<(), &'static str> {
        let Some(current) = current else {
            if previous.is_some() {
                return Err("current source has lost its declaration selection authority");
            }
            return Ok(());
        };
        for requester in requesters {
            let current_owners = current
                .owners_of(requester)
                .ok_or("current declaration scope does not cover a requesting package")?;
            let grants_preserved = match previous {
                None => find_sorted_package(current_owners, requester).is_some(),
                Some(previous) => {
                    let previous_owners = previous
                        .owners_of(requester)
                        .ok_or("retained declaration scope does not cover a requesting package")?;
                    is_sorted_subset(previous_owners, current_owners)
                }
            };
            if !grants_preserved {
                return Err("requesting package lost a declaration selection grant");
            }
        }
        Ok(())
    }

    pub fn allows_declaration_selection(
        &self,
        requester: PackageKeyIdentity,
        owner: PackageKeyIdentity,
    ) -> bool {
        self.owners_of(requester)
            .is_some_and(|owners| find_sorted_package(owners, owner).is_some())
    }

    pub fn package_name(&self, identity: PackageKeyIdentity) -> Option<&str> {
        let names = self.names.as_ref()?;
        let index = find_sorted_name(names, identity)?;
        Some(names[index].1.as_ref())
    }
}

impl DeclarationSelectionAuthority for PackageDeclarationScope {
    fn allows_declaration_selection(
        &self,
        requester: PackageKeyIdentity,
        owner: PackageKeyIdentity,
    ) -> bool {
        self.allows_declaration_selection(requester, owner)
    }
    fn package_label(&self, identity: PackageKeyIdentity) -> String {
        const HEX: &[u8; 16] = b"0123456789abcdef";
        let mut hex_bytes = [0u8; 64];
        for (byte_index, byte) in identity.digest().into_iter().enumerate() {
            hex_bytes[byte_index * 2] = HEX[(byte >> 4) as usize];
            hex_bytes[byte_index * 2 + 1] = HEX[(byte & 0x0f) as usize];
        }
        let digest =
            std::str::from_utf8(&hex_bytes).expect("hex nibbles are always valid ASCII UTF-8");
        match &self.names {
            Some(names) => match find_sorted_name(names, identity) {
                Some(index) => {
                    let name = &names[index].1;
                    let mut output_text = String::with_capacity(name.len() + 64 + 5);
                    output_text.push('`');
                    output_text.push_str(name);
                    output_text.push_str("` (");
                    output_text.push_str(digest);
                    output_text.push(')');
                    output_text
                }
                None => digest.to_owned(),
            },
            None => {
                let mut output_text = String::with_capacity(8 + 64);
                output_text.push_str("package ");
                output_text.push_str(digest);
                output_text
            }
        }
    }
}

// Check the endpoints first so out-of-range misses and single/two-element slices
// avoid binary-search overhead on small package graphs.
fn find_sorted_package(
    entries: &[PackageKeyIdentity],
    target: PackageKeyIdentity,
) -> Option<usize> {
    let first = *entries.first()?;
    if target < first {
        return None;
    }
    if target == first {
        return Some(0);
    }
    let last_index = entries.len() - 1;
    if last_index == 0 {
        return None;
    }
    let last = entries[last_index];
    if target > last {
        return None;
    }
    if target == last {
        return Some(last_index);
    }
    if last_index <= 1 {
        return None;
    }
    entries[1..last_index]
        .binary_search(&target)
        .ok()
        .map(|offset| offset + 1)
}

fn find_sorted_name(
    entries: &[(PackageKeyIdentity, Arc<str>)],
    target: PackageKeyIdentity,
) -> Option<usize> {
    let first = entries.first()?.0;
    if target < first {
        return None;
    }
    if target == first {
        return Some(0);
    }
    let last_index = entries.len() - 1;
    if last_index == 0 {
        return None;
    }
    let last = entries[last_index].0;
    if target > last {
        return None;
    }
    if target == last {
        return Some(last_index);
    }
    if last_index <= 1 {
        return None;
    }
    entries[1..last_index]
        .binary_search_by_key(&target, |(id, _)| *id)
        .ok()
        .map(|offset| offset + 1)
}

fn is_sorted_subset(subset: &[PackageKeyIdentity], superset: &[PackageKeyIdentity]) -> bool {
    if subset.is_empty() {
        return true;
    }
    if subset.len() > superset.len() {
        return false;
    }
    if subset[0] < superset[0] || subset[subset.len() - 1] > superset[superset.len() - 1] {
        return false;
    }
    let mut superset_index = 0usize;
    for (subset_index, required_package) in subset.iter().enumerate() {
        while superset_index < superset.len() && superset[superset_index] < *required_package {
            superset_index += 1;
        }
        if superset_index == superset.len()
            || superset[superset_index] != *required_package
            || superset.len() - superset_index < subset.len() - subset_index
        {
            return false;
        }
        superset_index += 1;
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scope_grants_only_listed_packages_and_their_direct_dependencies() {
        let package = |byte| PackageKeyIdentity::from_digest([byte; 32]).unwrap();
        let (requesting_package, direct_dependency, transitive_dependency, outsider) =
            (package(1), package(2), package(3), package(4));
        let scope = PackageDeclarationScope::from_direct_dependencies(
            &[requesting_package, direct_dependency, transitive_dependency],
            [
                (requesting_package, direct_dependency),
                (requesting_package, direct_dependency),
                (direct_dependency, transitive_dependency),
                (requesting_package, outsider),
                (outsider, direct_dependency),
            ],
        );
        assert!(scope.allows_declaration_selection(requesting_package, requesting_package));
        assert!(scope.allows_declaration_selection(requesting_package, direct_dependency));
        assert!(!scope.allows_declaration_selection(requesting_package, transitive_dependency));
        assert!(!scope.allows_declaration_selection(requesting_package, outsider));
        assert!(!scope.allows_declaration_selection(outsider, direct_dependency));
        assert_eq!(
            scope.owners_of(requesting_package),
            Some(&[requesting_package, direct_dependency][..])
        );
    }

    #[test]
    fn retained_source_survives_a_new_grant_but_not_a_lost_one() {
        let package = |byte| PackageKeyIdentity::from_digest([byte; 32]).unwrap();
        let (root, kit, other) = (package(1), package(2), package(3));
        let scope = |edges: &[(PackageKeyIdentity, PackageKeyIdentity)]| {
            PackageDeclarationScope::from_direct_dependencies(
                &[root, kit, other],
                edges.iter().copied(),
            )
        };
        let reuse = |previous: Option<&PackageDeclarationScope>,
                     current: Option<&PackageDeclarationScope>| {
            PackageDeclarationScope::require_current(previous, current, [root]).is_ok()
        };
        let none = scope(&[]);
        let with_kit = scope(&[(root, kit)]);
        let with_both = scope(&[(root, kit), (root, other)]);
        let only_other = scope(&[(root, other)]);

        // A Build checked before any dependency existed, and one checked
        // before `kit` was prepared, both keep their prefix once it is.
        assert!(reuse(None, None));
        assert!(reuse(None, Some(&with_kit)));
        assert!(reuse(Some(&none), Some(&with_kit)));
        assert!(reuse(Some(&with_kit), Some(&with_both)));
        assert!(reuse(Some(&with_kit), Some(&with_kit)));

        // Losing `kit`, or every grant, requires a new check.
        assert!(!reuse(Some(&with_kit), Some(&only_other)));
        assert!(!reuse(Some(&with_kit), Some(&none)));
        assert!(!reuse(Some(&with_kit), None));
        // A requester the current scope does not know is never reused.
        let unrelated = PackageDeclarationScope::from_direct_dependencies(&[kit], []);
        assert!(!reuse(None, Some(&unrelated)));
        assert!(!reuse(Some(&with_kit), Some(&unrelated)));
    }

    #[test]
    fn package_label_formats_named_unnamed_and_unindexed_identities() {
        let indexed_package = PackageKeyIdentity::from_digest([0xab; 32]).unwrap();
        let unindexed_package = PackageKeyIdentity::from_digest([0x01; 32]).unwrap();
        let indexed_digest = "ab".repeat(32);
        let unindexed_digest = "01".repeat(32);
        let unnamed = PackageDeclarationScope::from_direct_dependencies(&[indexed_package], []);
        assert_eq!(
            unnamed.package_label(indexed_package),
            format!("package {indexed_digest}")
        );
        let named = unnamed.with_package_names([(indexed_package, "alpha".to_owned())]);
        assert_eq!(
            named.package_label(indexed_package),
            format!("`alpha` ({indexed_digest})")
        );
        assert_eq!(named.package_label(unindexed_package), unindexed_digest);
    }

    #[test]
    fn with_package_names_sorts_unsorted_entries_and_keeps_last_duplicate() {
        let p1 = PackageKeyIdentity::from_digest([0x01; 32]).unwrap();
        let p2 = PackageKeyIdentity::from_digest([0x02; 32]).unwrap();
        let p3 = PackageKeyIdentity::from_digest([0x03; 32]).unwrap();
        let missing = PackageKeyIdentity::from_digest([0x04; 32]).unwrap();
        let scope = PackageDeclarationScope::from_direct_dependencies(&[p1, p2, p3], [])
            .with_package_names([
                (p3, "gamma".to_owned()),
                (p1, "stale".to_owned()),
                (p2, "beta".to_owned()),
                (p1, "alpha".to_owned()),
            ]);
        assert_eq!(
            scope.package_label(p1),
            format!("`alpha` ({})", "01".repeat(32))
        );
        assert_eq!(
            scope.package_label(p2),
            format!("`beta` ({})", "02".repeat(32))
        );
        assert_eq!(
            scope.package_label(p3),
            format!("`gamma` ({})", "03".repeat(32))
        );
        assert_eq!(scope.package_label(missing), "04".repeat(32));
    }
}
