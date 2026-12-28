// Defines portable dependency service-reach sets, execution reach policies, and flat sorted call-origin lookup tables.

use std::sync::Arc;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Default, record_storage::Record)]
pub struct DependencyReach {
    services: Vec<Arc<str>>, // Strictly ascending, deduplicated canonical application identities.
    deferred: Vec<Arc<str>>, // Strictly ascending, deduplicated unresolved source paths; never treated as active grants.
}

impl DependencyReach {
    /// Callers supply the full canonical application identities and their normalized parents.
    pub fn from_checked_services(services: impl IntoIterator<Item = impl Into<Arc<str>>>) -> Self {
        let mut services: Vec<Arc<str>> = services.into_iter().map(Into::into).collect();
        if !services.windows(2).all(|pair| pair[0] < pair[1]) {
            services.sort_unstable();
            services.dedup();
        }
        Self {
            services,
            deferred: Vec::new(),
        }
    }

    /// Pending source paths are not service grants. They remain separate
    /// until the Product supplies the corresponding checked applications.
    pub fn with_deferred(mut self, paths: impl IntoIterator<Item = impl Into<Arc<str>>>) -> Self {
        self.deferred.extend(paths.into_iter().map(Into::into));
        self.deferred.sort_unstable();
        self.deferred.dedup();
        self
    }

    pub fn deferred_service_paths(&self) -> impl ExactSizeIterator<Item = &str> {
        self.deferred.iter().map(AsRef::as_ref)
    }

    pub fn resolve_available(
        &self,
        mut resolve: impl FnMut(&str) -> Result<Option<Vec<String>>, String>,
    ) -> Result<Self, String> {
        if self.deferred.is_empty() {
            return Ok(self.clone());
        }
        let mut services = self.services.clone();
        let mut pending = Vec::new();
        for path in &self.deferred {
            if let Some(identities) = resolve(path)? {
                services.extend(identities.into_iter().map(Arc::from));
            } else {
                pending.push(Arc::clone(path));
            }
        }
        Ok(Self::from_checked_services(services).with_deferred(pending))
    }

    pub fn resolve_deferred(
        &self,
        mut resolve: impl FnMut(&str) -> Result<Vec<String>, String>,
    ) -> Result<Self, String> {
        self.resolve_available(|path| resolve(path).map(Some))
    }

    pub fn admits(&self, service: &str) -> bool {
        // :EndpointGuardedSearch
        // Most reach tables hold 0–2 entries or miss outside the sorted bounds;
        // probing both endpoints first settles those cases in 1–2 comparisons
        // before binary-searching the interior `1..last_index`.
        let Some(first) = self.services.first() else {
            return false;
        };
        match first.as_ref().cmp(service) {
            std::cmp::Ordering::Equal => return true,
            std::cmp::Ordering::Greater => return false,
            std::cmp::Ordering::Less => {}
        }
        let last_index = self.services.len() - 1;
        if last_index == 0 {
            return false;
        }
        match self.services[last_index].as_ref().cmp(service) {
            std::cmp::Ordering::Equal => return true,
            std::cmp::Ordering::Less => return false,
            std::cmp::Ordering::Greater => {}
        }
        if last_index <= 1 {
            return false;
        }
        self.services[1..last_index]
            .binary_search_by(|candidate| candidate.as_ref().cmp(service))
            .is_ok()
    }

    pub fn is_subset_of(&self, limit: &Self) -> bool {
        if self.services.len() > limit.services.len()
            || self
                .deferred
                .iter()
                .any(|path| limit.deferred.binary_search(path).is_err())
        {
            return false;
        }
        // Both `services` lists are strictly sorted, so a single two-pointer
        // merge walk checks inclusion in O(|self| + |limit|) without binary search.
        let mut limit_index = 0usize;
        for service in &self.services {
            while limit_index < limit.services.len() && limit.services[limit_index] < *service {
                limit_index += 1;
            }
            if limit_index == limit.services.len() || limit.services[limit_index] != *service {
                return false;
            }
            limit_index += 1;
        }
        true
    }

    pub fn services(&self) -> impl Iterator<Item = &str> {
        self.services.iter().map(AsRef::as_ref)
    }
}

/// One checked incoming edge in a particular activation. Anonymous Build roots have no package key.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DependencyServiceEdge {
    pub requester: Option<crate::PackageKeyIdentity>,
    pub package: crate::PackageKeyIdentity,
    pub alias: Arc<str>,
    pub max_reach: DependencyReach,
}

/// The same spelling in different requesters can denote different declarations.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DependencyServiceDescription {
    pub requester: crate::PackageKeyIdentity,
    pub path: Arc<str>,
    pub declaration: [u8; 32],
}

pub use language_core::core_vocabulary::{UnsafeAtom, UnsafeAtomSet};

/// Execution policy of the actual Product or Build being admitted. Each package
/// supplies its own opt-ins, independently of its requester's edge ceiling.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ExecutionReachPolicy {
    pub root: Option<crate::PackageKeyIdentity>,
    /// Authored Product names used to display a witnessed call path (sorted by key).
    pub package_names: Vec<(crate::PackageKeyIdentity, Arc<str>)>,
    pub edges: Vec<DependencyServiceEdge>,
    /// Boundary declarations retained in the requesting package's own Build scope.
    /// A declaration becomes a service grant only after joining this Product's applications.
    pub service_descriptions: Vec<DependencyServiceDescription>,
    /// Per-package enabled unsafe opt-ins (sorted by owner key).
    pub enabled_unsafe: Vec<(Option<crate::PackageKeyIdentity>, UnsafeAtomSet)>,
}

fn find_sorted_pair_key<K: Ord, V>(entries: &[(K, V)], target: &K) -> Result<usize, usize> {
    // :EndpointGuardedSearch
    let Some((first, _)) = entries.first() else {
        return Err(0);
    };
    match first.cmp(target) {
        std::cmp::Ordering::Equal => return Ok(0),
        std::cmp::Ordering::Greater => return Err(0),
        std::cmp::Ordering::Less => {}
    }
    let last_index = entries.len() - 1;
    if last_index == 0 {
        return Err(1);
    }
    match entries[last_index].0.cmp(target) {
        std::cmp::Ordering::Equal => return Ok(last_index),
        std::cmp::Ordering::Less => return Err(entries.len()),
        std::cmp::Ordering::Greater => {}
    }
    if last_index <= 1 {
        return Err(1);
    }
    match entries[1..last_index].binary_search_by(|(key, _)| key.cmp(target)) {
        Ok(offset) => Ok(offset + 1),
        Err(offset) => Err(offset + 1),
    }
}

fn extend_sorted_pairs<K: Ord, V>(
    entries: &mut Vec<(K, V)>,
    incoming: impl IntoIterator<Item = (K, V)>,
) {
    // Fast-path when incoming keys arrive already strictly ascending; otherwise
    // `sort_by` (stable) + overwrite-on-duplicate preserves last-write-wins order.
    let mut needs_sort = false;
    let mut needs_dedup = false;
    for (key, value) in incoming {
        if !needs_sort && let Some((last_key, last_value)) = entries.last_mut() {
            match (*last_key).cmp(&key) {
                std::cmp::Ordering::Less => {}
                std::cmp::Ordering::Equal => {
                    *last_value = value;
                    continue;
                }
                std::cmp::Ordering::Greater => {
                    needs_sort = true;
                    needs_dedup = true;
                }
            }
        }
        entries.push((key, value));
    }
    if needs_sort {
        entries.sort_by(|left, right| left.0.cmp(&right.0));
    }
    if needs_dedup {
        let mut write_index = 0usize;
        for read_index in 0..entries.len() {
            if write_index > 0 && entries[write_index - 1].0 == entries[read_index].0 {
                entries.swap(write_index - 1, read_index);
            } else {
                if write_index != read_index {
                    entries.swap(write_index, read_index);
                }
                write_index += 1;
            }
        }
        entries.truncate(write_index);
    }
}

impl ExecutionReachPolicy {
    pub fn package_name(&self, package: crate::PackageKeyIdentity) -> Option<&str> {
        find_sorted_pair_key(&self.package_names, &package)
            .ok()
            .map(|index| self.package_names[index].1.as_ref())
    }

    pub fn enabled_unsafe_for(&self, owner: Option<crate::PackageKeyIdentity>) -> UnsafeAtomSet {
        find_sorted_pair_key(&self.enabled_unsafe, &owner)
            .ok()
            .map_or(UnsafeAtomSet::new(), |index| self.enabled_unsafe[index].1)
    }

    pub fn insert_enabled_unsafe(
        &mut self,
        owner: Option<crate::PackageKeyIdentity>,
        atoms: UnsafeAtomSet,
    ) {
        match self.enabled_unsafe.last_mut() {
            None => self.enabled_unsafe.push((owner, atoms)),
            Some((last, last_atoms)) => match (*last).cmp(&owner) {
                std::cmp::Ordering::Less => self.enabled_unsafe.push((owner, atoms)),
                std::cmp::Ordering::Equal => *last_atoms = atoms,
                std::cmp::Ordering::Greater => {
                    match find_sorted_pair_key(&self.enabled_unsafe, &owner) {
                        Ok(index) => self.enabled_unsafe[index].1 = atoms,
                        Err(index) => self.enabled_unsafe.insert(index, (owner, atoms)),
                    }
                }
            },
        }
    }

    pub fn extend_package_names(
        &mut self,
        entries: impl IntoIterator<Item = (crate::PackageKeyIdentity, impl Into<Arc<str>>)>,
    ) {
        extend_sorted_pairs(
            &mut self.package_names,
            entries.into_iter().map(|(key, name)| (key, name.into())),
        );
    }

    pub fn extend_enabled_unsafe(
        &mut self,
        entries: impl IntoIterator<Item = (Option<crate::PackageKeyIdentity>, UnsafeAtomSet)>,
    ) {
        extend_sorted_pairs(&mut self.enabled_unsafe, entries);
    }
}

pub type UnsafeServices = arena::IdTable<crate::ServiceId, Option<UnsafeAtom>>;

/// The dependency selected at an emitted direct-call site. Package imports are
/// requester-local; the callable's canonical declaration alone cannot name this edge.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct DependencyCallOrigin {
    pub package: crate::PackageKeyIdentity,
    pub alias: Arc<str>,
}

pub type DependencyCallSite = (crate::MachineId, crate::CallableInvocationSite);

/// Flat sorted, deduplicated table mapping direct call sites to their dependency origins.
///
/// Storing `(site, origin)` pairs in a single contiguous `Vec` avoids per-site B-tree nodes
/// and inner `BTreeSet` heap allocations while preserving deterministic sorted order.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct DependencyCallOrigins {
    entries: Vec<(DependencyCallSite, DependencyCallOrigin)>,
}

#[derive(Debug, Clone, Copy)]
pub struct DependencyCallOriginList<'a> {
    entries: &'a [(DependencyCallSite, DependencyCallOrigin)],
}

impl<'a> DependencyCallOriginList<'a> {
    pub fn len(self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(self) -> bool {
        self.entries.is_empty()
    }

    pub fn contains(self, origin: &DependencyCallOrigin) -> bool {
        // :EndpointGuardedSearch
        let Some((_, first)) = self.entries.first() else {
            return false;
        };
        match first.cmp(origin) {
            std::cmp::Ordering::Equal => return true,
            std::cmp::Ordering::Greater => return false,
            std::cmp::Ordering::Less => {}
        }
        let last_index = self.entries.len() - 1;
        if last_index == 0 {
            return false;
        }
        match self.entries[last_index].1.cmp(origin) {
            std::cmp::Ordering::Equal => return true,
            std::cmp::Ordering::Less => return false,
            std::cmp::Ordering::Greater => {}
        }
        if last_index <= 1 {
            return false;
        }
        self.entries[1..last_index]
            .binary_search_by(|(_, candidate)| candidate.cmp(origin))
            .is_ok()
    }

    pub fn iter(self) -> DependencyCallOriginIter<'a> {
        DependencyCallOriginIter {
            entries: self.entries.iter(),
        }
    }
}

#[derive(Debug, Clone)]
pub struct DependencyCallOriginIter<'a> {
    entries: std::slice::Iter<'a, (DependencyCallSite, DependencyCallOrigin)>,
}

impl<'a> Iterator for DependencyCallOriginIter<'a> {
    type Item = &'a DependencyCallOrigin;

    fn next(&mut self) -> Option<Self::Item> {
        self.entries.next().map(|(_, origin)| origin)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.entries.size_hint()
    }
}

impl ExactSizeIterator for DependencyCallOriginIter<'_> {}

impl<'a> IntoIterator for DependencyCallOriginList<'a> {
    type Item = &'a DependencyCallOrigin;
    type IntoIter = DependencyCallOriginIter<'a>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl DependencyCallOrigins {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn from_entries(mut entries: Vec<(DependencyCallSite, DependencyCallOrigin)>) -> Self {
        if !entries.windows(2).all(|pair| pair[0] < pair[1]) {
            entries.sort();
            entries.dedup();
        }
        Self { entries }
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Number of distinct call sites recorded in this table.
    pub fn len(&self) -> usize {
        self.entries
            .chunk_by(|left, right| left.0 == right.0)
            .count()
    }

    pub fn get(&self, key: &DependencyCallSite) -> Option<DependencyCallOriginList<'_>> {
        // :EndpointGuardedSearch
        let (first_site, _) = self.entries.first()?;
        if key < first_site {
            return None;
        }
        let last_index = self.entries.len() - 1;
        let last_site = &self.entries[last_index].0;
        if key > last_site {
            return None;
        }
        if first_site == last_site {
            return Some(DependencyCallOriginList {
                entries: &self.entries,
            });
        }
        if first_site == key {
            let mut end = 1;
            while end < self.entries.len() && &self.entries[end].0 == key {
                end += 1;
            }
            return Some(DependencyCallOriginList {
                entries: &self.entries[..end],
            });
        }
        if last_site == key {
            let mut start = last_index;
            while start > 0 && &self.entries[start - 1].0 == key {
                start -= 1;
            }
            return Some(DependencyCallOriginList {
                entries: &self.entries[start..],
            });
        }
        if last_index <= 1 {
            return None;
        }
        let start = 1 + self.entries[1..last_index].partition_point(|(site, _)| site < key);
        if self.entries.get(start).is_none_or(|(site, _)| site != key) {
            return None;
        }
        let mut end = start + 1;
        while self.entries.get(end).is_some_and(|(site, _)| site == key) {
            end += 1;
        }
        Some(DependencyCallOriginList {
            entries: &self.entries[start..end],
        })
    }

    pub fn values(&self) -> impl Iterator<Item = DependencyCallOriginList<'_>> + '_ {
        self.entries
            .chunk_by(|left, right| left.0 == right.0)
            .map(|entries| DependencyCallOriginList { entries })
    }
}

#[cfg(test)]
mod tests {
    use super::DependencyReach;

    #[test]
    fn a_deferred_service_is_replaced_by_its_resolved_identities() {
        let reach = DependencyReach::from_checked_services([
            "ordinary".to_owned(),
            "deferred-product-service(parts)".to_owned(),
        ])
        .with_deferred(["|producer|::AddressParts".to_owned()]);
        assert!(reach.admits("deferred-product-service(parts)"));
        assert!(!reach.admits("|producer|::AddressParts"));
        assert!(!reach.admits("parts"));
        assert_eq!(
            reach.deferred_service_paths().collect::<Vec<_>>(),
            ["|producer|::AddressParts"]
        );
        let resolved = reach
            .resolve_deferred(|path| {
                assert_eq!(path, "|producer|::AddressParts");
                Ok(vec!["parts".to_owned(), "parent".to_owned()])
            })
            .unwrap();
        assert!(
            resolved.admits("ordinary") && resolved.admits("parts") && resolved.admits("parent")
        );
        assert_eq!(resolved.deferred_service_paths().count(), 0);
        assert!(
            reach
                .resolve_deferred(|_| Err("unresolved".to_owned()))
                .is_err()
        );
    }

    #[test]
    fn non_deferred_reach_fast_paths_and_checks_subsets() {
        let small = DependencyReach::from_checked_services([
            "alpha".to_owned(),
            "gamma".to_owned(),
            "alpha".to_owned(),
        ]);
        let large = DependencyReach::from_checked_services([
            "alpha".to_owned(),
            "beta".to_owned(),
            "gamma".to_owned(),
        ]);
        let disjoint =
            DependencyReach::from_checked_services(["alpha".to_owned(), "delta".to_owned()]);

        let unchanged = small
            .resolve_deferred(|_| Err("callback must not run without deferred entries".to_owned()))
            .unwrap();
        assert_eq!(unchanged, small);
        assert!(small.is_subset_of(&large));
        assert!(large.is_subset_of(&large));
        assert!(!large.is_subset_of(&small));
        assert!(!disjoint.is_subset_of(&large));
    }

    #[test]
    fn dependency_call_origins_groups_sorts_and_deduplicates_flat_entries() {
        use super::{DependencyCallOrigin, DependencyCallOrigins};
        let pkg_a = crate::PackageKeyIdentity::from_digest([0x11; 32]).unwrap();
        let pkg_b = crate::PackageKeyIdentity::from_digest([0x22; 32]).unwrap();
        let first_call_site = (
            crate::MachineId::new(1).unwrap(),
            crate::CallableInvocationSite::Invocation(crate::InvocationSite::Operation(
                crate::OperationId::new(2).unwrap(),
            )),
        );
        let second_call_site = (
            crate::MachineId::new(1).unwrap(),
            crate::CallableInvocationSite::Invocation(crate::InvocationSite::Operation(
                crate::OperationId::new(5).unwrap(),
            )),
        );
        let site_missing = (
            crate::MachineId::new(2).unwrap(),
            crate::CallableInvocationSite::Invocation(crate::InvocationSite::Operation(
                crate::OperationId::new(1).unwrap(),
            )),
        );
        let origin_a = DependencyCallOrigin {
            package: pkg_a,
            alias: "alpha".into(),
        };
        let origin_b = DependencyCallOrigin {
            package: pkg_b,
            alias: "beta".into(),
        };
        let origins = DependencyCallOrigins::from_entries(vec![
            (second_call_site, origin_b.clone()),
            (first_call_site, origin_b.clone()),
            (first_call_site, origin_a.clone()),
            (first_call_site, origin_a.clone()),
        ]);

        assert!(!origins.is_empty());
        assert_eq!(origins.len(), 2);
        assert!(origins.get(&site_missing).is_none());

        let first_site_origins = origins.get(&first_call_site).unwrap();
        assert_eq!(first_site_origins.len(), 2);
        assert!(first_site_origins.contains(&origin_a));
        assert!(first_site_origins.contains(&origin_b));
        assert_eq!(
            first_site_origins.into_iter().collect::<Vec<_>>(),
            vec![&origin_a, &origin_b]
        );

        let second_site_origins = origins.get(&second_call_site).unwrap();
        assert_eq!(second_site_origins.len(), 1);
        assert!(second_site_origins.contains(&origin_b));
        assert!(!second_site_origins.contains(&origin_a));

        let group_sizes: Vec<usize> = origins.values().map(|list| list.len()).collect();
        assert_eq!(group_sizes, vec![2, 1]);
    }

    #[test]
    fn execution_reach_policy_extends_unsorted_and_duplicate_pairs_last_wins() {
        use super::{ExecutionReachPolicy, UnsafeAtom, UnsafeAtomSet};
        let pkg_a = crate::PackageKeyIdentity::from_digest([0x01; 32]).unwrap();
        let pkg_b = crate::PackageKeyIdentity::from_digest([0x02; 32]).unwrap();
        let pkg_c = crate::PackageKeyIdentity::from_digest([0x03; 32]).unwrap();

        let mut policy = ExecutionReachPolicy::default();
        policy.extend_package_names([
            (pkg_c, "c_old".to_owned()),
            (pkg_a, "a_old".to_owned()),
            (pkg_b, "b_only".to_owned()),
            (pkg_a, "a_new".to_owned()),
            (pkg_c, "c_new".to_owned()),
        ]);
        assert_eq!(policy.package_names.len(), 3);
        assert_eq!(policy.package_name(pkg_a), Some("a_new"));
        assert_eq!(policy.package_name(pkg_b), Some("b_only"));
        assert_eq!(policy.package_name(pkg_c), Some("c_new"));

        let atom_a = UnsafeAtomSet::from_iter([UnsafeAtom::RawMemoryRead]);
        let atom_b = UnsafeAtomSet::from_iter([UnsafeAtom::RawMemoryWrite]);
        policy.extend_enabled_unsafe([
            (Some(pkg_b), atom_a),
            (None, atom_a),
            (Some(pkg_a), atom_b),
            (Some(pkg_b), atom_b),
            (None, UnsafeAtomSet::new()),
        ]);
        assert_eq!(policy.enabled_unsafe.len(), 3);
        assert_eq!(policy.enabled_unsafe_for(None), UnsafeAtomSet::new());
        assert_eq!(policy.enabled_unsafe_for(Some(pkg_a)), atom_b);
        assert_eq!(policy.enabled_unsafe_for(Some(pkg_b)), atom_b);
    }
}
