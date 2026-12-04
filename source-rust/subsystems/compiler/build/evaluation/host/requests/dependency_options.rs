//! Issue and resolve this activation’s options for each dependency registration.
use build_model::accounting::{EvaluationInvocationAccount, EvaluationStorageLease};
use semantic_vocabulary::{StructuralTypeId, dependency_reach::DependencyReach};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, Mutex};
use terminal_interpreter::{TerminalEffectRejection, TerminalStructuralValue};
use terminal_psi::{TerminalIdentityIndex, TerminalModule};

const SERVICE_BASE: u64 = 1 << 60;
// Above every issued application index, below the first option set.
const DEFERRED_SERVICE_BASE: u64 = SERVICE_BASE + (1 << 40);
const SET_BASE: u64 = 1 << 61;

/// Only performed, source-designated reflection calls issue references in this activation.
#[derive(Default)]
pub(crate) struct ReflectedServices {
    issued: Mutex<
        BTreeMap<TerminalIdentityIndex, (TerminalStructuralValue, Option<EvaluationStorageLease>)>,
    >,
    /// Product declarations named by a Build that was not supplied their file.
    deferred: Mutex<
        Vec<(
            String,
            TerminalStructuralValue,
            Option<EvaluationStorageLease>,
        )>,
    >,
}
impl ReflectedServices {
    /// Issue one reference for each authored Product declaration path. The
    /// Product resolves it once its dependencies are admitted.
    pub(crate) fn issue_deferred(
        &self,
        path: &str,
        ty: StructuralTypeId,
        account: Option<&EvaluationInvocationAccount>,
    ) -> Result<TerminalStructuralValue, TerminalEffectRejection> {
        let refuse = TerminalEffectRejection::new;
        let mut deferred = self
            .deferred
            .lock()
            .map_err(|_| refuse("Build service reflection lock poisoned"))?;
        if let Some((_, marker, _)) = deferred.iter().find(|(issued, ..)| issued == path) {
            return Ok(marker.clone());
        }
        let index = u64::try_from(deferred.len())
            .ok()
            .filter(|&index| DEFERRED_SERVICE_BASE + index < SET_BASE)
            .ok_or_else(|| refuse("Build service reflection markers exhausted"))?;
        let marker = TerminalStructuralValue::minted(DEFERRED_SERVICE_BASE + index, ty, Vec::new());
        let lease = account
            .map(|account| account.reserve_site(0, 1, 0))
            .transpose()
            .map_err(|error| {
                TerminalEffectRejection::new(format!("Build service reflection storage: {error:?}"))
            })?;
        deferred
            .try_reserve(1)
            .map_err(|_| refuse("cannot retain Build service reflection"))?;
        deferred.push((path.to_owned(), marker.clone(), lease));
        Ok(marker)
    }

    fn deferred_path(
        &self,
        marker: &TerminalStructuralValue,
    ) -> Result<Option<String>, TerminalEffectRejection> {
        let Some(index) = marker
            .opaque_identity
            .checked_sub(DEFERRED_SERVICE_BASE)
            .filter(|_| marker.opaque_identity < SET_BASE)
            .and_then(|index| usize::try_from(index).ok())
        else {
            return Ok(None);
        };
        let deferred = self
            .deferred
            .lock()
            .map_err(|_| TerminalEffectRejection::new("Build service reflection lock poisoned"))?;
        Ok(deferred
            .get(index)
            .filter(|(_, issued, _)| issued == marker)
            .map(|(path, ..)| path.clone()))
    }

    pub(crate) fn issue(
        &self,
        application: TerminalIdentityIndex,
        ty: StructuralTypeId,
        account: Option<&EvaluationInvocationAccount>,
    ) -> Result<TerminalStructuralValue, TerminalEffectRejection> {
        let mut issued = self
            .issued
            .lock()
            .map_err(|_| TerminalEffectRejection::new("Build service reflection lock poisoned"))?;
        let marker = TerminalStructuralValue::minted(
            SERVICE_BASE + u64::from(application.0),
            ty,
            Vec::new(),
        );
        if let std::collections::btree_map::Entry::Vacant(entry) = issued.entry(application) {
            let lease = account
                .map(|account| account.reserve_site(0, 1, 0))
                .transpose()
                .map_err(|error| {
                    TerminalEffectRejection::new(format!(
                        "Build service reflection storage: {error:?}"
                    ))
                })?;
            entry.insert((marker.clone(), lease));
        }
        Ok(marker)
    }
}
struct Service {
    identity: String,
    parents: Vec<TerminalIdentityIndex>,
}
enum EdgeOption {
    Service(TerminalIdentityIndex),
    DeferredService(String),
    Program(String),
    DirectoryRemap { from: String, to: String },
    Network,
}
struct IssuedSet {
    marker: TerminalStructuralValue,
    prior: Option<usize>,
    option: EdgeOption,
    _storage: Option<EvaluationStorageLease>,
}

#[derive(Default)]
pub(super) struct RegistrationOptions {
    pub reach: DependencyReach,
    pub programs: Vec<String>,
    pub directory_remaps: Vec<(String, String)>,
    pub inherit_network: bool,
}

#[derive(Default)]
pub(super) struct IssuedDependencyOptions {
    pub(super) reflections: Arc<ReflectedServices>,
    services: BTreeMap<TerminalIdentityIndex, Service>,
    sets: Mutex<Vec<IssuedSet>>,
}

impl IssuedDependencyOptions {
    pub fn from_module(module: &TerminalModule, reflects: bool) -> Result<Self, String> {
        let mut sets = Self::default();
        if reflects {
            let applications: BTreeMap<_, _> = module
                .interfaces
                .services
                .iter()
                .map(|row| (row.id, row.identity))
                .collect();
            for row in &module.interfaces.services {
                let name = module
                    .identities
                    .text(row.identity)
                    .ok_or("reflected service has no application identity")?;
                let parents = row
                    .parents
                    .iter()
                    .map(|id| {
                        applications
                            .get(id)
                            .copied()
                            .ok_or("reflected service has an unknown parent")
                    })
                    .collect::<Result<_, _>>()?;
                sets.services.insert(
                    row.identity,
                    Service {
                        identity: name.to_owned(),
                        parents,
                    },
                );
            }
        }
        Ok(sets)
    }

    pub fn extend(
        &self,
        prior: &TerminalStructuralValue,
        marker: &TerminalStructuralValue,
        ty: StructuralTypeId,
        account: Option<&EvaluationInvocationAccount>,
    ) -> Result<TerminalStructuralValue, TerminalEffectRejection> {
        let refuse = TerminalEffectRejection::new;
        if let Some(path) = self.reflections.deferred_path(marker)? {
            return self.issue(Some(prior), EdgeOption::DeferredService(path), ty, account);
        }
        let service = marker
            .opaque_identity
            .checked_sub(SERVICE_BASE)
            .and_then(|offset| u32::try_from(offset).ok())
            .map(TerminalIdentityIndex)
            .ok_or_else(|| refuse("max_reach requires a service reference this Build issued"))?;
        let issued = self
            .reflections
            .issued
            .lock()
            .map_err(|_| refuse("Build service reflection lock poisoned"))?
            .get(&service)
            .is_some_and(|(issued, _)| issued == marker);
        if !issued || !self.services.contains_key(&service) {
            return Err(refuse(
                "reflected boundary service is absent from this Build",
            ));
        }
        self.issue(Some(prior), EdgeOption::Service(service), ty, account)
    }

    pub fn inherit_network(
        &self,
        ty: StructuralTypeId,
        account: Option<&EvaluationInvocationAccount>,
    ) -> Result<TerminalStructuralValue, TerminalEffectRejection> {
        self.issue(None, EdgeOption::Network, ty, account)
    }

    pub fn delegate_program(
        &self,
        prior: &TerminalStructuralValue,
        path: &str,
        ty: StructuralTypeId,
        account: Option<&EvaluationInvocationAccount>,
    ) -> Result<TerminalStructuralValue, TerminalEffectRejection> {
        package_compilation::build_execution::validate_logical_program_path(path)
            .map_err(TerminalEffectRejection::new)?;
        self.issue(
            Some(prior),
            EdgeOption::Program(path.to_owned()),
            ty,
            account,
        )
    }

    pub fn remap_directory(
        &self,
        prior: &TerminalStructuralValue,
        from: &str,
        to: &str,
        ty: StructuralTypeId,
        account: Option<&EvaluationInvocationAccount>,
    ) -> Result<TerminalStructuralValue, TerminalEffectRejection> {
        package_compilation::build_execution::validate_logical_directory_path(from)
            .map_err(TerminalEffectRejection::new)?;
        package_compilation::build_execution::validate_logical_directory_path(to)
            .map_err(TerminalEffectRejection::new)?;
        self.issue(
            Some(prior),
            EdgeOption::DirectoryRemap {
                from: from.to_owned(),
                to: to.to_owned(),
            },
            ty,
            account,
        )
    }

    fn issue(
        &self,
        prior: Option<&TerminalStructuralValue>,
        option: EdgeOption,
        ty: StructuralTypeId,
        account: Option<&EvaluationInvocationAccount>,
    ) -> Result<TerminalStructuralValue, TerminalEffectRejection> {
        let refuse = TerminalEffectRejection::new;
        let mut sets = self
            .sets
            .lock()
            .map_err(|_| refuse("Build dependency options lock poisoned"))?;
        let previous = prior.and_then(|prior| Self::issued(&sets, prior));
        let identity = u64::try_from(sets.len())
            .ok()
            .filter(|&index| index < SET_BASE)
            .ok_or_else(|| refuse("Build dependency option markers exhausted"))?;
        let lease = account
            .map(|account| account.reserve_site(0, 1, 0))
            .transpose()
            .map_err(|error| {
                TerminalEffectRejection::new(format!("Build dependency option storage: {error:?}"))
            })?;
        let marker = TerminalStructuralValue::minted(SET_BASE + identity, ty, Vec::new());
        sets.try_reserve(1)
            .map_err(|_| refuse("cannot retain Build dependency options"))?;
        sets.push(IssuedSet {
            marker: marker.clone(),
            prior: previous,
            option,
            _storage: lease,
        });
        Ok(marker)
    }

    /// The authored empty record denotes the empty set. Only a row this activation
    /// issued can contribute authority, and each row points strictly backwards.
    fn issued(sets: &[IssuedSet], marker: &TerminalStructuralValue) -> Option<usize> {
        let index = usize::try_from(marker.opaque_identity.checked_sub(SET_BASE)?).ok()?;
        sets.get(index)
            .filter(|node| &node.marker == marker)
            .map(|_| index)
    }

    pub fn get(
        &self,
        marker: &TerminalStructuralValue,
    ) -> Result<RegistrationOptions, TerminalEffectRejection> {
        let refuse = TerminalEffectRejection::new;
        let sets = self
            .sets
            .lock()
            .map_err(|_| refuse("Build dependency options lock poisoned"))?;
        let mut node = Self::issued(&sets, marker);
        let mut applications = BTreeSet::new();
        let mut deferred = BTreeSet::new();
        let mut options = RegistrationOptions::default();
        while let Some(index) = node {
            let row = &sets[index];
            match &row.option {
                EdgeOption::Service(service) => {
                    applications.insert(*service);
                }
                EdgeOption::DeferredService(path) => {
                    deferred.insert(
                        semantic_vocabulary::dependency_reach::DependencyReach::deferred_service(
                            path,
                        ),
                    );
                }
                EdgeOption::Program(path) => {
                    if options.programs.contains(path) {
                        return Err(TerminalEffectRejection::new(format!(
                            "duplicate delegated program path `{path}`"
                        )));
                    }
                    options.programs.push(path.clone());
                }
                EdgeOption::DirectoryRemap { from, to } => {
                    if options
                        .directory_remaps
                        .iter()
                        .any(|(existing_from, _)| existing_from == from)
                    {
                        return Err(TerminalEffectRejection::new(format!(
                            "duplicate child directory remap for `{from}`"
                        )));
                    }
                    options.directory_remaps.push((from.clone(), to.clone()));
                }
                EdgeOption::Network => options.inherit_network = true,
            }
            node = row.prior;
        }
        options.programs.reverse();
        options.directory_remaps.reverse();
        let mut work: Vec<_> = applications.into_iter().collect();
        let mut services = BTreeSet::new();
        while let Some(id) = work.pop() {
            let row = self
                .services
                .get(&id)
                .ok_or_else(|| refuse("reflected service has an unknown application"))?;
            if services.insert(row.identity.as_str()) {
                work.extend(row.parents.iter().copied());
            }
        }
        options.reach = DependencyReach::from_checked_services(
            services.into_iter().map(str::to_owned).chain(deferred),
        );
        Ok(options)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_an_issued_network_selection_delegates() {
        let options = IssuedDependencyOptions::default();
        let ty = StructuralTypeId::new(1).unwrap();
        let empty = TerminalStructuralValue::minted(0, ty, Vec::new());
        let inherited = options.inherit_network(ty, None).unwrap();

        assert!(options.get(&inherited).unwrap().inherit_network);
        assert!(!options.get(&empty).unwrap().inherit_network);
        assert!(
            !IssuedDependencyOptions::default()
                .get(&inherited)
                .unwrap()
                .inherit_network
        );
    }
}
