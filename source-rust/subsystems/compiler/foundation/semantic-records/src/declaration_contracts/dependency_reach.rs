//! Portable, normalized service identities admitted on one dependency use.

const DEFERRED_SERVICE_PREFIX: &str = "deferred-product-service(";

fn deferred_service_path(service: &str) -> Option<&str> {
    service
        .strip_prefix(DEFERRED_SERVICE_PREFIX)
        .and_then(|path| path.strip_suffix(')'))
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Default, record_storage::Record)]
pub struct DependencyReach {
    services: Vec<String>,
}

impl DependencyReach {
    /// Callers supply the full canonical application identities and their normalized parents.
    pub fn from_checked_services(services: impl IntoIterator<Item = String>) -> Self {
        let mut services: Vec<_> = services.into_iter().collect();
        if services.len() > 1 {
            services.sort_unstable();
            services.dedup();
        }
        Self { services }
    }

    /// A Build that was not supplied a dependency's file names that file's
    /// service by its authored Product path. The Product replaces the entry
    /// with the service's application identity once its dependencies are admitted.
    pub fn deferred_service(path: &str) -> String {
        format!("{DEFERRED_SERVICE_PREFIX}{path})")
    }

    pub fn deferred_service_paths(&self) -> impl Iterator<Item = &str> {
        self.services
            .iter()
            .filter_map(|service| deferred_service_path(service))
    }

    /// Replace each deferred entry by the identities the Product resolved for it.
    pub fn resolve_deferred(
        &self,
        mut resolve: impl FnMut(&str) -> Result<Vec<String>, String>,
    ) -> Result<Self, String> {
        if !self
            .services
            .iter()
            .any(|service| deferred_service_path(service).is_some())
        {
            return Ok(self.clone());
        }
        let mut services = Vec::with_capacity(self.services.len());
        for service in &self.services {
            match deferred_service_path(service) {
                Some(path) => services.extend(resolve(path)?),
                None => services.push(service.clone()),
            }
        }
        Ok(Self::from_checked_services(services))
    }

    pub fn admits(&self, service: &str) -> bool {
        self.services
            .binary_search_by(|candidate| candidate.as_str().cmp(service))
            .is_ok()
    }

    pub fn is_subset_of(&self, limit: &Self) -> bool {
        if self.services.len() > limit.services.len() {
            return false;
        }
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
        self.services.iter().map(String::as_str)
    }
}

/// One checked incoming edge in a particular activation. Anonymous Build roots have no package key.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DependencyServiceEdge {
    pub requester: Option<crate::PackageKeyIdentity>,
    pub package: crate::PackageKeyIdentity,
    pub alias: String,
    pub max_reach: DependencyReach,
}

pub use language_core::core_vocabulary::{UnsafeAtom, UnsafeAtomSet};

/// Execution policy of the actual Product or Build being admitted. Each package
/// supplies its own opt-ins, independently of its requester's edge ceiling.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ExecutionReachPolicy {
    pub root: Option<crate::PackageKeyIdentity>,
    /// Authored Product names used to display a witnessed call path (sorted by key).
    pub package_names: Vec<(crate::PackageKeyIdentity, String)>,
    pub edges: Vec<DependencyServiceEdge>,
    /// Per-package enabled unsafe opt-ins (sorted by owner key).
    pub enabled_unsafe: Vec<(Option<crate::PackageKeyIdentity>, UnsafeAtomSet)>,
}

impl ExecutionReachPolicy {
    pub fn package_name(&self, package: crate::PackageKeyIdentity) -> Option<&str> {
        self.package_names
            .binary_search_by_key(&package, |(key, _)| *key)
            .ok()
            .map(|index| self.package_names[index].1.as_str())
    }

    pub fn enabled_unsafe_for(&self, owner: Option<crate::PackageKeyIdentity>) -> UnsafeAtomSet {
        self.enabled_unsafe
            .binary_search_by_key(&owner, |(key, _)| *key)
            .ok()
            .map_or(UnsafeAtomSet::new(), |index| self.enabled_unsafe[index].1)
    }

    pub fn insert_enabled_unsafe(
        &mut self,
        owner: Option<crate::PackageKeyIdentity>,
        atoms: UnsafeAtomSet,
    ) {
        if self
            .enabled_unsafe
            .last()
            .is_none_or(|(last, _)| *last < owner)
        {
            self.enabled_unsafe.push((owner, atoms));
        } else {
            match self
                .enabled_unsafe
                .binary_search_by_key(&owner, |(key, _)| *key)
            {
                Ok(index) => self.enabled_unsafe[index].1 = atoms,
                Err(index) => self.enabled_unsafe.insert(index, (owner, atoms)),
            }
        }
    }

    pub fn extend_package_names(
        &mut self,
        entries: impl IntoIterator<Item = (crate::PackageKeyIdentity, String)>,
    ) {
        for (package, name) in entries {
            if self
                .package_names
                .last()
                .is_none_or(|(last, _)| *last < package)
            {
                self.package_names.push((package, name));
            } else {
                match self
                    .package_names
                    .binary_search_by_key(&package, |(key, _)| *key)
                {
                    Ok(index) => self.package_names[index].1 = name,
                    Err(index) => self.package_names.insert(index, (package, name)),
                }
            }
        }
    }

    pub fn extend_enabled_unsafe(
        &mut self,
        entries: impl IntoIterator<Item = (Option<crate::PackageKeyIdentity>, UnsafeAtomSet)>,
    ) {
        for (owner, atoms) in entries {
            self.insert_enabled_unsafe(owner, atoms);
        }
    }
}

pub type UnsafeServices = arena::IdTable<crate::ServiceId, Option<UnsafeAtom>>;

/// The dependency selected at an emitted direct-call site. Package imports are
/// requester-local; the callable's canonical declaration alone cannot name this edge.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct DependencyCallOrigin {
    pub package: crate::PackageKeyIdentity,
    pub alias: String,
}

pub type DependencyCallOrigins = std::collections::BTreeMap<
    (crate::MachineId, crate::CallableInvocationSite),
    std::collections::BTreeSet<DependencyCallOrigin>,
>;

#[cfg(test)]
mod tests {
    use super::DependencyReach;

    #[test]
    fn a_deferred_service_is_replaced_by_its_resolved_identities() {
        let reach = DependencyReach::from_checked_services([
            "ordinary".to_owned(),
            DependencyReach::deferred_service("|producer|::AddressParts"),
        ]);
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
}
