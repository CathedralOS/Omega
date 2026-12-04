//! Issue and resolve this activation’s options for each dependency registration.
use build_model::accounting::{EvaluationInvocationAccount, EvaluationStorageLease};
use semantic_vocabulary::StructuralTypeId;
use source_compiler::representations::declaration_selection::ExecutedProductSelection;
use std::sync::{Arc, Mutex};
use terminal_interpreter::{TerminalEffectRejection, TerminalStructuralValue};

const SERVICE_BASE: u64 = 1 << 60;
const SET_BASE: u64 = 1 << 61;

struct IssuedService {
    marker: TerminalStructuralValue,
    selection: ExecutedProductSelection,
    _storage: Option<EvaluationStorageLease>,
}

/// Only performed, source-designated reflection calls issue references in this activation.
#[derive(Default)]
pub(crate) struct ReflectedServices {
    issued: Mutex<Vec<IssuedService>>,
}
impl ReflectedServices {
    pub(crate) fn issue(
        &self,
        selection: ExecutedProductSelection,
        ty: StructuralTypeId,
        account: Option<&EvaluationInvocationAccount>,
    ) -> Result<TerminalStructuralValue, TerminalEffectRejection> {
        let mut issued = self
            .issued
            .lock()
            .map_err(|_| TerminalEffectRejection::new("Build service reflection lock poisoned"))?;
        if let Some(existing) = issued.iter().find(|entry| entry.selection == selection) {
            return Ok(existing.marker.clone());
        }
        let index = u64::try_from(issued.len())
            .ok()
            .filter(|&index| index < SERVICE_BASE)
            .ok_or_else(|| {
                TerminalEffectRejection::new("Build service reflection markers exhausted")
            })?;
        let lease = account
            .map(|account| account.reserve_site(0, 1, 0))
            .transpose()
            .map_err(|error| {
                TerminalEffectRejection::new(format!("Build service reflection storage: {error:?}"))
            })?;
        let marker = TerminalStructuralValue::minted(SERVICE_BASE + index, ty, Vec::new());
        issued
            .try_reserve(1)
            .map_err(|_| TerminalEffectRejection::new("cannot retain Build service reflection"))?;
        issued.push(IssuedService {
            marker: marker.clone(),
            selection,
            _storage: lease,
        });
        Ok(marker)
    }
}
enum EdgeOption {
    Service(usize),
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
    pub pending_reach: Vec<ExecutedProductSelection>,
    pub programs: Vec<String>,
    pub directory_remaps: Vec<(String, String)>,
    pub inherit_network: bool,
}

#[derive(Default)]
pub(super) struct IssuedDependencyOptions {
    pub(super) reflections: Arc<ReflectedServices>,
    sets: Mutex<Vec<IssuedSet>>,
}

impl IssuedDependencyOptions {
    pub fn extend(
        &self,
        prior: &TerminalStructuralValue,
        marker: &TerminalStructuralValue,
        ty: StructuralTypeId,
        account: Option<&EvaluationInvocationAccount>,
    ) -> Result<TerminalStructuralValue, TerminalEffectRejection> {
        let refuse = TerminalEffectRejection::new;
        let index = marker
            .opaque_identity
            .checked_sub(SERVICE_BASE)
            .and_then(|offset| usize::try_from(offset).ok())
            .ok_or_else(|| refuse("max_reach requires a service reference this Build issued"))?;
        let issued = self
            .reflections
            .issued
            .lock()
            .map_err(|_| refuse("Build service reflection lock poisoned"))?
            .get(index)
            .is_some_and(|entry| &entry.marker == marker);
        if !issued {
            return Err(refuse(
                "reflected boundary service is absent from this Build",
            ));
        }
        self.issue(Some(prior), EdgeOption::Service(index), ty, account)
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
        let mut service_indices = Vec::new();
        let mut options = RegistrationOptions::default();
        while let Some(index) = node {
            let row = &sets[index];
            match &row.option {
                EdgeOption::Service(service) => {
                    if !service_indices.contains(service) {
                        service_indices.push(*service);
                    }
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
        service_indices.reverse();
        if !service_indices.is_empty() {
            let issued = self
                .reflections
                .issued
                .lock()
                .map_err(|_| refuse("Build service reflection lock poisoned"))?;
            for index in service_indices {
                let entry = issued
                    .get(index)
                    .ok_or_else(|| refuse("reflected service has an unknown application"))?;
                options.pending_reach.push(entry.selection.clone());
            }
        }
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
