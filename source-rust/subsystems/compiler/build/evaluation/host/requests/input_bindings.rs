// Support module for `host::requests` that mints and authenticates
// `PackageBinding` handles against an activation's immutable incoming libraries.

use build_model::accounting::{EvaluationInvocationAccount, EvaluationStorageLease};
use package_compilation::source_imports::SuppliedBuildLibrary;
use semantic_vocabulary::StructuralTypeId;
use std::sync::{Arc, Mutex};
use terminal_interpreter::{TerminalEffectRejection, TerminalStructuralValue};

/// Selects this exact admitted library, including its frozen source and Product dependencies.
#[derive(Clone)]
pub struct FrozenBuildBinding {
    libraries: Arc<[SuppliedBuildLibrary]>, // Shared immutable incoming library list for the activation.
    ordinal: usize,                         // Index into `libraries`.
}

impl FrozenBuildBinding {
    pub(crate) fn new(libraries: Arc<[SuppliedBuildLibrary]>, ordinal: usize) -> Self {
        Self { libraries, ordinal }
    }

    pub fn library(&self) -> &SuppliedBuildLibrary {
        &self.libraries[self.ordinal]
    }
}

// Two bindings are equal only if they refer to the same slot in the exact same
// frozen incoming library slice (pointer equality on `Arc`).
impl PartialEq for FrozenBuildBinding {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.libraries, &other.libraries) && self.ordinal == other.ordinal
    }
}

impl Eq for FrozenBuildBinding {}

struct IssuedBinding {
    marker: TerminalStructuralValue,
    binding: FrozenBuildBinding,
    _storage: Option<EvaluationStorageLease>,
}

pub(super) struct InputBindings {
    handles: super::ActivationHandles,
    libraries: Arc<[SuppliedBuildLibrary]>,
    issued: Mutex<Vec<IssuedBinding>>,
}

impl InputBindings {
    pub fn new(handles: super::ActivationHandles, libraries: Arc<[SuppliedBuildLibrary]>) -> Self {
        Self {
            handles,
            libraries,
            issued: Mutex::default(),
        }
    }

    pub fn select(
        &self,
        alias: &str,
        result: StructuralTypeId,
        account: Option<&EvaluationInvocationAccount>,
    ) -> Result<TerminalStructuralValue, TerminalEffectRejection> {
        let ordinal = self
            .libraries
            .iter()
            .position(|library| library.dependency().alias.as_ref() == alias)
            .ok_or_else(|| {
                TerminalEffectRejection::new(format!(
                    "Build has no incoming package binding `{alias}`"
                ))
            })?;
        let mut issued = self
            .issued
            .lock()
            .map_err(|_| TerminalEffectRejection::new("Build input bindings lock was poisoned"))?;
        if let Some(row) = issued.iter().find(|row| row.binding.ordinal == ordinal) {
            return Ok(row.marker.clone());
        }
        let marker = self.handles.mint(
            super::ActivationHandleKind::InputBinding,
            issued.len(),
            result,
        )?;
        let storage = account
            .map(|account| account.reserve_site(0, 1, 0))
            .transpose()
            .map_err(|error| {
                TerminalEffectRejection::new(format!("Build input binding storage: {error:?}"))
            })?;
        issued
            .try_reserve(1)
            .map_err(|_| TerminalEffectRejection::new("cannot retain Build input binding"))?;
        issued.push(IssuedBinding {
            marker: marker.clone(),
            binding: FrozenBuildBinding::new(Arc::clone(&self.libraries), ordinal),
            _storage: storage,
        });
        Ok(marker)
    }

    pub fn require(
        &self,
        marker: &TerminalStructuralValue,
    ) -> Result<FrozenBuildBinding, TerminalEffectRejection> {
        let issued = self
            .issued
            .lock()
            .map_err(|_| TerminalEffectRejection::new("Build input bindings lock was poisoned"))?;
        self.handles
            .slot(super::ActivationHandleKind::InputBinding, marker)
            .and_then(|index| issued.get(index))
            .filter(|row| &row.marker == marker)
            .map(|row| row.binding.clone())
            .ok_or_else(|| {
                TerminalEffectRejection::new(
                    "Build requires a PackageBinding this activation issued",
                )
            })
    }
}

#[cfg(test)]
mod tests {
    use super::{FrozenBuildBinding, InputBindings, IssuedBinding};
    use crate::build_execution::host::requests::{ActivationHandleKind, ActivationHandles};
    use semantic_vocabulary::StructuralTypeId;
    use std::sync::{Arc, Mutex};

    #[test]
    fn input_bindings_reject_a_package_binding_from_another_activation() {
        let structural_type_id = StructuralTypeId::new(13).unwrap();
        let first = ActivationHandles::allocate().unwrap();
        let second = ActivationHandles::allocate().unwrap();

        let first_marker = first
            .mint(ActivationHandleKind::InputBinding, 0, structural_type_id)
            .unwrap();
        let second_marker = second
            .mint(ActivationHandleKind::InputBinding, 0, structural_type_id)
            .unwrap();
        let wrong_kind = second
            .mint(ActivationHandleKind::Registration, 0, structural_type_id)
            .unwrap();

        let libraries: Arc<[_]> = Arc::from([]);
        let inputs = InputBindings {
            handles: second,
            libraries: Arc::clone(&libraries),
            issued: Mutex::new(vec![IssuedBinding {
                marker: second_marker.clone(),
                binding: FrozenBuildBinding::new(libraries, 0),
                _storage: None,
            }]),
        };

        assert!(inputs.require(&second_marker).is_ok());
        assert!(inputs.require(&first_marker).err().is_some_and(|error| {
            error
                .reason
                .contains("requires a PackageBinding this activation issued")
        }));
        assert!(inputs.require(&wrong_kind).err().is_some_and(|error| {
            error
                .reason
                .contains("requires a PackageBinding this activation issued")
        }));
    }
}
