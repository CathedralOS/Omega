// Support module for `host::requests` that mints and resolves activation-scoped
// reflected service markers and chained dependency registration options.

use build_model::accounting::{EvaluationInvocationAccount, EvaluationStorageLease};
use semantic_vocabulary::{StructuralTypeId, dependency_reach::DependencyReach};
use std::sync::{Arc, Mutex};
use terminal_interpreter::{TerminalEffectRejection, TerminalStructuralValue};
use terminal_psi::{TerminalIdentityIndex, TerminalModule};

// Opaque-identity bands owned by this module (disjoint from other host adapters;
// see `evaluation/host.rs`):
// - `[HOST_MARKER_BAND_START, ..)`: all host-minted marker bands (guest records sit strictly below)
// - `[SERVICE_BASE, DEFERRED_SERVICE_BASE)`: reflected services resolved in this Build
// - `[DEFERRED_SERVICE_BASE, SET_BASE)`: deferred Product service paths
// - `[SET_BASE, 1 << 62)`: chained `IssuedSet` dependency option markers
const HOST_MARKER_BAND_START: u64 = 1 << 59;
const SERVICE_BASE: u64 = 1 << 60;
const DEFERRED_SERVICE_BASE: u64 = SERVICE_BASE + (1 << 40);
const SET_BASE: u64 = 1 << 61;

/// Only performed, source-designated reflection calls issue references in this activation.
#[derive(Default)]
pub(crate) struct ReflectedServices {
    issued: Mutex<
        Vec<(
            TerminalIdentityIndex,
            TerminalStructuralValue,
            Option<EvaluationStorageLease>,
        )>,
    >,
    /// Product declarations named by a Build that was not supplied their file.
    deferred: Mutex<
        Vec<(
            Arc<str>,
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
        type_id: StructuralTypeId,
        account: Option<&EvaluationInvocationAccount>,
    ) -> Result<TerminalStructuralValue, TerminalEffectRejection> {
        let refuse = TerminalEffectRejection::new;
        let mut deferred = self
            .deferred
            .lock()
            .map_err(|_| refuse("Build service reflection lock poisoned"))?;
        if let Some((_, marker, _)) = deferred.iter().find(|(issued, ..)| &**issued == path) {
            return Ok(marker.clone());
        }
        let index = u64::try_from(deferred.len())
            .ok()
            .filter(|&index| DEFERRED_SERVICE_BASE + index < SET_BASE)
            .ok_or_else(|| refuse("Build service reflection markers exhausted"))?;
        let marker =
            TerminalStructuralValue::minted(DEFERRED_SERVICE_BASE + index, type_id, Vec::new());
        let lease = account
            .map(|account| account.reserve_site(0, 1, 0))
            .transpose()
            .map_err(|error| {
                TerminalEffectRejection::new(format!("Build service reflection storage: {error:?}"))
            })?;
        deferred
            .try_reserve(1)
            .map_err(|_| refuse("cannot retain Build service reflection"))?;
        deferred.push((Arc::from(path), marker.clone(), lease));
        Ok(marker)
    }

    fn deferred_path(
        &self,
        marker: &TerminalStructuralValue,
    ) -> Result<Option<Arc<str>>, TerminalEffectRejection> {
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
            .map(|(path, ..)| Arc::clone(path)))
    }

    pub(crate) fn issue(
        &self,
        application: TerminalIdentityIndex,
        type_id: StructuralTypeId,
        account: Option<&EvaluationInvocationAccount>,
    ) -> Result<TerminalStructuralValue, TerminalEffectRejection> {
        let refuse = TerminalEffectRejection::new;
        let mut issued = self
            .issued
            .lock()
            .map_err(|_| refuse("Build service reflection lock poisoned"))?;
        let marker = TerminalStructuralValue::minted(
            SERVICE_BASE + u64::from(application.0),
            type_id,
            Vec::new(),
        );
        let insert_at =
            lookup_sorted_tail_first_by_key(&issued, &application, |(id, ..)| *id).err();
        if let Some(position) = insert_at {
            let lease = account
                .map(|account| account.reserve_site(0, 1, 0))
                .transpose()
                .map_err(|error| {
                    TerminalEffectRejection::new(format!(
                        "Build service reflection storage: {error:?}"
                    ))
                })?;
            issued
                .try_reserve(1)
                .map_err(|_| refuse("cannot retain Build service reflection"))?;
            if position == issued.len() {
                issued.push((application, marker.clone(), lease));
            } else {
                issued.insert(position, (application, marker.clone(), lease));
            }
        }
        Ok(marker)
    }
}
struct Service {
    identity_index: TerminalIdentityIndex,
    identity: Arc<str>,
    parents: Vec<usize>,
}
enum EdgeOption {
    Service(usize),
    DeferredService(Arc<str>),
    Program(Arc<str>),
    DirectoryRemap { from: Arc<str>, to: Arc<str> },
    Network,
}
struct IssuedSet {
    marker: TerminalStructuralValue,
    prior: Option<usize>, // Strictly smaller slot index in `sets`, forming an acyclic persistent chain.
    option: EdgeOption,
    _storage: Option<EvaluationStorageLease>,
}

#[derive(Default)]
pub(super) struct RegistrationOptions {
    pub reach: DependencyReach,
    pub programs: Vec<Arc<str>>,
    pub directory_remaps: Vec<(Arc<str>, Arc<str>)>,
    pub inherit_network: bool,
}

#[derive(Default)]
pub(super) struct IssuedDependencyOptions {
    pub(super) reflections: Arc<ReflectedServices>,
    services: Vec<Service>, // Sorted ascending by `identity_index`; `parents` holds dense indices into this vec.
    sets: Mutex<Vec<IssuedSet>>,
}

impl IssuedDependencyOptions {
    pub fn from_module(module: &TerminalModule, reflects: bool) -> Result<Self, String> {
        let mut sets = Self::default();
        if reflects && !module.interfaces.services.is_empty() {
            let mut applications: Vec<_> = module
                .interfaces
                .services
                .iter()
                .map(|row| (row.id, row.identity))
                .collect();
            if applications.windows(2).any(|pair| pair[0].0 >= pair[1].0) {
                if !applications.is_sorted_by_key(|(id, _)| *id) {
                    applications.sort_by_key(|(id, _)| *id);
                }
                // Match BTreeMap::from_iter last-wins semantics on duplicate service IDs.
                let mut write = 0;
                for read in 0..applications.len() {
                    if write > 0 && applications[write - 1].0 == applications[read].0 {
                        applications[write - 1] = applications[read];
                    } else {
                        applications[write] = applications[read];
                        write += 1;
                    }
                }
                applications.truncate(write);
            }

            let mut entries: Vec<(TerminalIdentityIndex, Arc<str>, Vec<TerminalIdentityIndex>)> =
                Vec::with_capacity(module.interfaces.services.len());
            for row in &module.interfaces.services {
                let name = module
                    .identities
                    .text(row.identity)
                    .ok_or("reflected service has no application identity")?;
                let mut parent_identities = Vec::with_capacity(row.parents.len());
                for id in &row.parents {
                    let position = lookup_sorted_by_key(&applications, id, |(app_id, _)| *app_id)
                        .map_err(|_| "reflected service has an unknown parent")?;
                    parent_identities.push(applications[position].1);
                }
                entries.push((row.identity, Arc::from(name), parent_identities));
            }
            if entries.windows(2).any(|pair| pair[0].0 >= pair[1].0) {
                if !entries.is_sorted_by_key(|(identity_index, ..)| *identity_index) {
                    entries.sort_by_key(|(identity_index, ..)| *identity_index);
                }
                // Match BTreeMap::insert last-wins semantics on duplicate identity indices in place.
                let mut write = 0;
                for read in 0..entries.len() {
                    if write > 0 && entries[write - 1].0 == entries[read].0 {
                        entries.swap(write - 1, read);
                    } else {
                        if write != read {
                            entries.swap(write, read);
                        }
                        write += 1;
                    }
                }
                entries.truncate(write);
            }

            let mut services = Vec::with_capacity(entries.len());
            for (_, _, parent_identities) in &entries {
                let mut parents = Vec::with_capacity(parent_identities.len());
                for parent_identity in parent_identities {
                    let slot = lookup_sorted_by_key(&entries, parent_identity, |(id, ..)| *id)
                        .map_err(|_| "reflected service has an unknown parent")?;
                    parents.push(slot);
                }
                services.push(Service {
                    identity_index: TerminalIdentityIndex(0),
                    identity: Arc::from(""),
                    parents,
                });
            }
            for (service, (identity_index, identity, _)) in services.iter_mut().zip(entries) {
                service.identity_index = identity_index;
                service.identity = identity;
            }
            sets.services = services;
        }
        Ok(sets)
    }

    pub fn extend(
        &self,
        prior: &TerminalStructuralValue,
        marker: &TerminalStructuralValue,
        type_id: StructuralTypeId,
        account: Option<&EvaluationInvocationAccount>,
    ) -> Result<TerminalStructuralValue, TerminalEffectRejection> {
        let refuse = TerminalEffectRejection::new;
        if let Some(path) = self.reflections.deferred_path(marker)? {
            return self.issue(
                Some(prior),
                EdgeOption::DeferredService(path),
                type_id,
                account,
            );
        }
        let service = marker
            .opaque_identity
            .checked_sub(SERVICE_BASE)
            .and_then(|offset| u32::try_from(offset).ok())
            .map(TerminalIdentityIndex)
            .ok_or_else(|| refuse("max_reach requires a service reference this Build issued"))?;
        let issued = {
            let rows = self
                .reflections
                .issued
                .lock()
                .map_err(|_| refuse("Build service reflection lock poisoned"))?;
            lookup_sorted_by_key(&rows, &service, |(id, ..)| *id)
                .ok()
                .is_some_and(|position| &rows[position].1 == marker)
        };
        let slot = lookup_sorted_by_key(&self.services, &service, |row| row.identity_index).ok();
        let Some(slot) = slot.filter(|_| issued) else {
            return Err(refuse(
                "reflected boundary service is absent from this Build",
            ));
        };
        self.issue(Some(prior), EdgeOption::Service(slot), type_id, account)
    }

    pub fn inherit_network(
        &self,
        type_id: StructuralTypeId,
        account: Option<&EvaluationInvocationAccount>,
    ) -> Result<TerminalStructuralValue, TerminalEffectRejection> {
        self.issue(None, EdgeOption::Network, type_id, account)
    }

    pub fn delegate_program(
        &self,
        prior: &TerminalStructuralValue,
        path: &str,
        type_id: StructuralTypeId,
        account: Option<&EvaluationInvocationAccount>,
    ) -> Result<TerminalStructuralValue, TerminalEffectRejection> {
        package_compilation::build_execution::validate_logical_program_path(path)
            .map_err(TerminalEffectRejection::new)?;
        self.issue(
            Some(prior),
            EdgeOption::Program(Arc::from(path)),
            type_id,
            account,
        )
    }

    pub fn remap_directory(
        &self,
        prior: &TerminalStructuralValue,
        from: &str,
        to: &str,
        type_id: StructuralTypeId,
        account: Option<&EvaluationInvocationAccount>,
    ) -> Result<TerminalStructuralValue, TerminalEffectRejection> {
        package_compilation::build_execution::validate_logical_directory_path(from)
            .map_err(TerminalEffectRejection::new)?;
        package_compilation::build_execution::validate_logical_directory_path(to)
            .map_err(TerminalEffectRejection::new)?;
        self.issue(
            Some(prior),
            EdgeOption::DirectoryRemap {
                from: Arc::from(from),
                to: Arc::from(to),
            },
            type_id,
            account,
        )
    }

    fn issue(
        &self,
        prior: Option<&TerminalStructuralValue>,
        option: EdgeOption,
        type_id: StructuralTypeId,
        account: Option<&EvaluationInvocationAccount>,
    ) -> Result<TerminalStructuralValue, TerminalEffectRejection> {
        let refuse = TerminalEffectRejection::new;
        let mut sets = self
            .sets
            .lock()
            .map_err(|_| refuse("Build dependency options lock poisoned"))?;
        let previous = prior
            .map(|prior| Self::resolve_issued(&sets, prior))
            .transpose()?
            .flatten();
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
        let marker = TerminalStructuralValue::minted(SET_BASE + identity, type_id, Vec::new());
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

    /// The authored empty record (below `HOST_MARKER_BAND_START`) denotes the
    /// empty set. Only a row this activation issued can contribute authority,
    /// and any unrecognized marker in the host marker bands is rejected.
    fn issued(sets: &[IssuedSet], marker: &TerminalStructuralValue) -> Option<usize> {
        let index = usize::try_from(marker.opaque_identity.checked_sub(SET_BASE)?).ok()?;
        sets.get(index)
            .filter(|node| &node.marker == marker)
            .map(|_| index)
    }

    fn resolve_issued(
        sets: &[IssuedSet],
        marker: &TerminalStructuralValue,
    ) -> Result<Option<usize>, TerminalEffectRejection> {
        if let Some(index) = Self::issued(sets, marker) {
            return Ok(Some(index));
        }
        if marker.opaque_identity < HOST_MARKER_BAND_START {
            return Ok(None);
        }
        Err(TerminalEffectRejection::new(
            "Build dependency options were not issued by this activation",
        ))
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
        let mut node = Self::resolve_issued(&sets, marker)?;
        let mut visited = Vec::new();
        let mut work = Vec::new();
        let mut reach_services = Vec::new();
        let mut pending = Vec::new();
        let mut options = RegistrationOptions::default();
        while let Some(index) = node {
            let row = &sets[index];
            match &row.option {
                EdgeOption::Service(slot) => {
                    if visited.is_empty() {
                        visited.resize(self.services.len(), false);
                    }
                    if !visited[*slot] {
                        visited[*slot] = true;
                        work.push(*slot);
                    }
                }
                EdgeOption::DeferredService(path) => {
                    pending.push(path.clone());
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
        // Walking `prior` visits options newest-first; reverse to preserve authored order.
        if options.programs.len() > 1 {
            options.programs.reverse();
        }
        if options.directory_remaps.len() > 1 {
            options.directory_remaps.reverse();
        }
        // Close over transitive parent services so granting a child service includes its ancestors.
        while let Some(slot) = work.pop() {
            let row = &self.services[slot];
            reach_services.push(row.identity.clone());
            for &parent_slot in &row.parents {
                if !visited[parent_slot] {
                    visited[parent_slot] = true;
                    work.push(parent_slot);
                }
            }
        }
        options.reach =
            DependencyReach::from_checked_services(reach_services).with_deferred(pending);
        Ok(options)
    }
}

fn lookup_sorted_by_key<T, K: Ord>(
    slice: &[T],
    target: &K,
    mut key: impl FnMut(&T) -> K,
) -> Result<usize, usize> {
    let Some(first) = slice.first() else {
        return Err(0);
    };
    match key(first).cmp(target) {
        std::cmp::Ordering::Equal => return Ok(0),
        std::cmp::Ordering::Greater => return Err(0),
        std::cmp::Ordering::Less => {}
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return Err(1);
    }
    match key(&slice[last_index]).cmp(target) {
        std::cmp::Ordering::Equal => Ok(last_index),
        std::cmp::Ordering::Less => Err(slice.len()),
        std::cmp::Ordering::Greater => {
            if last_index == 1 {
                Err(1)
            } else {
                match slice[1..last_index].binary_search_by_key(target, key) {
                    Ok(offset) => Ok(1 + offset),
                    Err(offset) => Err(1 + offset),
                }
            }
        }
    }
}

fn lookup_sorted_tail_first_by_key<T, K: Ord>(
    slice: &[T],
    target: &K,
    mut key: impl FnMut(&T) -> K,
) -> Result<usize, usize> {
    let Some(last) = slice.last() else {
        return Err(0);
    };
    let last_index = slice.len() - 1;
    match key(last).cmp(target) {
        std::cmp::Ordering::Less => return Err(slice.len()),
        std::cmp::Ordering::Equal => return Ok(last_index),
        std::cmp::Ordering::Greater => {}
    }
    if last_index == 0 {
        return Err(0);
    }
    match key(&slice[0]).cmp(target) {
        std::cmp::Ordering::Greater => Err(0),
        std::cmp::Ordering::Equal => Ok(0),
        std::cmp::Ordering::Less => {
            if last_index == 1 {
                Err(1)
            } else {
                match slice[1..last_index].binary_search_by_key(target, key) {
                    Ok(offset) => Ok(1 + offset),
                    Err(offset) => Err(1 + offset),
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_an_issued_network_selection_delegates() {
        let options = IssuedDependencyOptions::default();
        let structural_type_id = StructuralTypeId::new(1).unwrap();
        let empty = TerminalStructuralValue::minted(0, structural_type_id, Vec::new());
        let inherited = options.inherit_network(structural_type_id, None).unwrap();

        assert!(options.get(&inherited).unwrap().inherit_network);
        assert!(!options.get(&empty).unwrap().inherit_network);
        assert!(IssuedDependencyOptions::default().get(&inherited).is_err());

        for foreign_identity in [
            HOST_MARKER_BAND_START,
            SERVICE_BASE,
            SET_BASE + 99,
            1 << 62,
            u64::MAX - 1,
        ] {
            let foreign =
                TerminalStructuralValue::minted(foreign_identity, structural_type_id, Vec::new());
            assert!(options.get(&foreign).is_err());
            assert!(
                options
                    .delegate_program(&foreign, "/tool", structural_type_id, None)
                    .is_err()
            );
            assert!(
                options
                    .remap_directory(&foreign, "/from", "/to", structural_type_id, None)
                    .is_err()
            );
        }
    }

    #[test]
    fn reflected_services_issue_maintains_sorted_order_across_fast_and_binary_paths() {
        let structural_type_id = StructuralTypeId::new(4).unwrap();
        let reflected = ReflectedServices::default();
        let m10 = reflected
            .issue(TerminalIdentityIndex(10), structural_type_id, None)
            .unwrap();
        let m20 = reflected
            .issue(TerminalIdentityIndex(20), structural_type_id, None)
            .unwrap();
        let m20_dup = reflected
            .issue(TerminalIdentityIndex(20), structural_type_id, None)
            .unwrap();
        let m5 = reflected
            .issue(TerminalIdentityIndex(5), structural_type_id, None)
            .unwrap();
        let m15 = reflected
            .issue(TerminalIdentityIndex(15), structural_type_id, None)
            .unwrap();
        let m10_dup = reflected
            .issue(TerminalIdentityIndex(10), structural_type_id, None)
            .unwrap();

        assert_eq!(m20, m20_dup);
        assert_eq!(m10, m10_dup);
        assert_ne!(m5, m15);

        let issued = reflected.issued.lock().unwrap();
        let ids: Vec<TerminalIdentityIndex> = issued.iter().map(|(id, ..)| *id).collect();
        assert_eq!(
            ids,
            vec![
                TerminalIdentityIndex(5),
                TerminalIdentityIndex(10),
                TerminalIdentityIndex(15),
                TerminalIdentityIndex(20),
            ]
        );
    }

    #[test]
    fn dense_service_closure_and_order_preservation_agree_with_chain() {
        let structural_type_id = StructuralTypeId::new(2).unwrap();
        let svc_type = StructuralTypeId::new(3).unwrap();
        let options = IssuedDependencyOptions {
            reflections: Arc::default(),
            services: vec![
                Service {
                    identity_index: TerminalIdentityIndex(10),
                    identity: "svc.root".into(),
                    parents: vec![],
                },
                Service {
                    identity_index: TerminalIdentityIndex(20),
                    identity: "svc.mid".into(),
                    parents: vec![0],
                },
                Service {
                    identity_index: TerminalIdentityIndex(30),
                    identity: "svc.leaf".into(),
                    parents: vec![1, 0],
                },
            ],
            sets: Mutex::default(),
        };
        let leaf_marker = options
            .reflections
            .issue(TerminalIdentityIndex(30), svc_type, None)
            .unwrap();
        let deferred_marker = options
            .reflections
            .issue_deferred("dep::Service", svc_type, None)
            .unwrap();

        let net = options.inherit_network(structural_type_id, None).unwrap();
        let p1 = options
            .delegate_program(&net, "/tools/first", structural_type_id, None)
            .unwrap();
        let p2 = options
            .delegate_program(&p1, "/tools/second", structural_type_id, None)
            .unwrap();
        let rm = options
            .remap_directory(&p2, "/child/in", "/parent/in", structural_type_id, None)
            .unwrap();
        let s1 = options
            .extend(&rm, &leaf_marker, structural_type_id, None)
            .unwrap();
        let s2 = options
            .extend(&s1, &deferred_marker, structural_type_id, None)
            .unwrap();

        let resolved = options.get(&s2).unwrap();
        assert!(resolved.inherit_network);
        assert_eq!(
            resolved.programs,
            vec![Arc::<str>::from("/tools/first"), Arc::from("/tools/second")]
        );
        assert_eq!(
            resolved.directory_remaps,
            vec![(Arc::<str>::from("/child/in"), Arc::from("/parent/in"))]
        );
        assert_eq!(
            resolved.reach,
            DependencyReach::from_checked_services([
                "svc.root".to_owned(),
                "svc.mid".to_owned(),
                "svc.leaf".to_owned(),
            ])
            .with_deferred(["dep::Service".to_owned()])
        );

        let dup = options
            .delegate_program(&p2, "/tools/first", structural_type_id, None)
            .unwrap();
        assert!(options.get(&dup).is_err());
    }
}
