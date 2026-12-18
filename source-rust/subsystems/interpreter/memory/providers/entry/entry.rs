// Admits host-supplied provider storage at invocation entry, verifies live ownership and extent geometry, and hands back vacant allocations on return.

use super::{ProviderByteAllocation, ProviderStorageBinding, ProviderStorageSlot};
use crate::boundary::errors::TerminalInterpretError;
use crate::boundary::structural_inputs::case_membership::{
    CaseSelections, case_projection_in_value_is_active,
};
use crate::boundary::values::{
    StructuralRuntimePlace, StructuralScalarRuntimeField, TerminalScalarValue,
};
use crate::engine::custody::project_structural_value;
use crate::engine::execution::TerminalExecution;
use crate::extents::Extent;
use crate::storage_access::AdmittedResourceProfile;
use std::iter::once;
use terminal_psi::{StructuralAccess, StructuralArgument, StructuralPathSegment};

#[derive(Debug)]
pub struct TerminalProviderStorageInput {
    pub argument_index: u32,
    pub path: Vec<StructuralPathSegment>,
    pub extent: Extent,
    pub profile: AdmittedResourceProfile,
    pub bytes: Vec<u8>,
}

#[derive(Debug)]
pub struct TerminalProviderStorageRejection {
    pub input: TerminalProviderStorageInput,
    pub reason: String,
}

#[derive(Debug)]
pub struct TerminalReturnedProviderStorage {
    pub extent: Extent,
    pub profile: AdmittedResourceProfile,
    pub bytes: Vec<u8>,
}

impl TerminalExecution<'_> {
    pub fn take_returned_provider_storage(
        &mut self,
        path: &[StructuralPathSegment],
    ) -> Result<TerminalReturnedProviderStorage, String> {
        let Some(crate::boundary::results::TerminalExecutionResult::Structural(result)) =
            &self.result
        else {
            return Err("provider storage handback requires a normal structural return".into());
        };
        if !self.call_stack.is_empty() || result.claims.is_empty() {
            return Err("provider storage handback requires returned ownership custody".into());
        }
        if !case_projection_in_value_is_active(
            &self.structural_types(),
            &result.value,
            &self.array_initialization.cases(&self.structural_cases),
            path,
        )
        .map_err(|reason| format!("provider storage result case: {reason:?}"))?
        {
            return Err("provider storage result path is inactive".into());
        }
        let value = project_structural_value(&self.structural_types(), &result.value, path)
            .map_err(|reason| format!("provider storage result path: {reason:?}"))?;
        let storage = self
            .program
            .access_lifecycle_plans()
            .iter()
            .find(|plan| {
                plan.storage.carrier == value.structural_type
                    && value.qualifications.contains(&plan.storage.granted)
                    && plan
                        .storage
                        .vacant
                        .is_some_and(|vacant| value.qualifications.contains(&vacant))
            })
            .map(|plan| &plan.storage)
            .ok_or("provider storage handback requires the returned Granted/Vacant extent")?;
        if crate::engine::custody::has_live_loan(self.reference_referents.as_map(), &value) {
            return Err("provider storage handback retains a live loan".into());
        }
        let home = StructuralRuntimePlace::from(&value);
        let returned_claim = returned_storage_claim(
            &self.structural_types(),
            &self.array_initialization.cases(&self.structural_cases),
            result,
            &self.returned_claims,
            &home,
        )
        .ok_or("provider storage handback has no exact returned ownership claim")?;
        let binding = self
            .provider_storage
            .descriptors
            .get(&home)
            .ok_or("provider storage result has no original allocation")?;
        let ProviderStorageSlot::Live { allocation, .. } =
            self.provider_storage.allocations.get(binding.allocation)
        else {
            return Err("provider storage result allocation has already retired".into());
        };
        if binding.resident != arena::Handle::default() {
            return Err("provider storage handback cannot discard resident custody".into());
        }
        if binding.offset != 0 || binding.length != allocation.extent().length() {
            return Err("provider storage handback does not own its complete allocation".into());
        }
        if !self
            .provider_storage_geometry_matches(
                &home,
                storage,
                allocation.extent().base(),
                allocation.extent().length(),
            )
            .map_err(|error| error.to_string())?
        {
            return Err("provider storage handback changed the bound extent geometry".into());
        }
        let handle = binding.allocation;
        let ProviderStorageSlot::Live { allocation, .. } =
            self.provider_storage.allocations.get_mut(handle)
        else {
            return Err("provider storage result allocation retired during handback".into());
        };
        let bytes = allocation.bytes.take().map_err(|reason| reason.reason)?;
        let ProviderStorageSlot::Live {
            allocation,
            profile,
            ..
        } = std::mem::take(self.provider_storage.allocations.get_mut(handle))
        else {
            return Err("provider storage result allocation retired during handback".into());
        };
        self.provider_storage.allocations.free(handle);
        self.provider_storage
            .descriptors
            .retain(|_, binding| binding.allocation != handle);
        self.returned_claims.remove(returned_claim);
        Ok(TerminalReturnedProviderStorage {
            extent: allocation.extent,
            profile,
            bytes,
        })
    }

    pub(crate) fn is_live_provider_descriptor(
        &self,
        home: &StructuralRuntimePlace,
        binding: &ProviderStorageBinding,
    ) -> bool {
        if !self.provider_storage.binding_is_live(*binding) {
            return false;
        }
        self.is_live_provider_owner(home)
    }

    pub(crate) fn is_live_provider_owner(&self, home: &StructuralRuntimePlace) -> bool {
        self.call_stack
            .values()
            .map(|frame| (&frame.live_claims, &frame.structural_values))
            .chain(once((&self.live_claims, &self.structural_values)))
            .any(|(claims, values)| {
                claims.values().any(|claim| {
                    let Some(value) = claim.place.and_then(|place| values.get(&place)) else {
                        return false;
                    };
                    case_projection_in_value_is_active(
                        &self.structural_types(),
                        value,
                        &self.array_initialization.cases(&self.structural_cases),
                        &claim.path,
                    )
                    .is_ok_and(|active| active)
                        && project_structural_value(&self.structural_types(), value, &claim.path)
                            .is_ok_and(|selected| {
                                if selected.opaque_identity != home.opaque_identity {
                                    return false;
                                }
                                let Some(relative) =
                                    home.path.strip_prefix(selected.path.as_slice())
                                else {
                                    return false;
                                };
                                terminal_semantics::projection_stays_in_inline_storage(
                                    self.structural_types(),
                                    selected.structural_type,
                                    relative,
                                ) && case_projection_in_value_is_active(
                                    &self.structural_types(),
                                    &selected,
                                    &self.array_initialization.cases(&self.structural_cases),
                                    relative,
                                )
                                .is_ok_and(|active| active)
                                    && project_structural_value(
                                        &self.structural_types(),
                                        &selected,
                                        relative,
                                    )
                                    .is_ok_and(|backing| {
                                        StructuralRuntimePlace::from(&backing) == *home
                                    })
                            })
                })
            })
    }

    pub(crate) fn provider_storage_geometry_matches(
        &self,
        home: &StructuralRuntimePlace,
        storage: &terminal_psi::TerminalAccessStorage,
        base: u64,
        length: u64,
    ) -> Result<bool, TerminalInterpretError> {
        Ok(self.provider_storage_geometry(home, storage)? == Some((base, length)))
    }

    pub(crate) fn provider_storage_geometry(
        &self,
        home: &StructuralRuntimePlace,
        storage: &terminal_psi::TerminalAccessStorage,
    ) -> Result<Option<(u64, u64)>, TerminalInterpretError> {
        let integer = |field| -> Result<Option<u64>, TerminalInterpretError> {
            let value = self.scalar_field_contents(&StructuralScalarRuntimeField::member(
                home.clone(),
                field,
            ))?;
            Ok(match value {
                Some(TerminalScalarValue::Integer {
                    value: semantic_vocabulary::IntegerValue::Unsigned(value),
                    ..
                }) => u64::try_from(value).ok(),
                _ => None,
            })
        };
        Ok(integer(storage.base)?.zip(integer(storage.length)?))
    }

    pub fn bind_provider_storage(
        &mut self,
        input: TerminalProviderStorageInput,
    ) -> Result<(), TerminalProviderStorageRejection> {
        let home = match self.provider_storage_entry_home(&input) {
            Ok(home) => home,
            Err(reason) => return Err(TerminalProviderStorageRejection { input, reason }),
        };
        let length = input.extent.length();
        let lease = self
            .account
            .as_ref()
            .map(|account| account.reserve_storage(1, 0))
            .transpose()
            .map_err(crate::boundary::errors::TerminalInterpretError::Storage);
        let receiving = lease.and_then(|lease| {
            self.provider_storage
                .descriptors
                .insert_vacant(
                    home,
                    ProviderStorageBinding {
                        allocation: arena::Handle::default(),
                        offset: 0,
                        length,
                        resident: arena::Handle::default(),
                    },
                )
                .map(|descriptor| (lease, descriptor))
        });
        let (lease, descriptor) = match receiving {
            Ok(receiving) => receiving,
            Err(reason) => {
                return Err(TerminalProviderStorageRejection {
                    input,
                    reason: format!("provider storage admission: {reason:?}"),
                });
            }
        };
        descriptor.allocation =
            self.provider_storage
                .allocations
                .insert(ProviderStorageSlot::Live {
                    allocation: ProviderByteAllocation {
                        extent: input.extent,
                        bytes: super::backing::ProviderBytes::Owned(input.bytes),
                    },
                    profile: input.profile,
                    _lease: lease,
                });
        Ok(())
    }

    fn provider_storage_entry_home(
        &self,
        input: &TerminalProviderStorageInput,
    ) -> Result<StructuralRuntimePlace, String> {
        if !self.entry_storage_open {
            return Err("provider entry storage must be bound before the first resume".into());
        }
        if input.extent.provider_issuance().is_none() {
            return Err("provider byte storage requires a valid provider-allocated extent".into());
        }
        if usize::try_from(input.extent.length()).ok() != Some(input.bytes.len()) {
            return Err("provider byte storage must cover the exact complete extent".into());
        }
        let machine = self
            .program
            .machines()
            .get(&self.current_machine)
            .ok_or("provider storage has no selected entry")?;
        let parameter = machine
            .structural_parameters
            .get(input.argument_index as usize)
            .ok_or("provider storage entry argument is absent")?;
        if parameter.access != StructuralAccess::Owned {
            return Err("provider storage requires an owned entry argument".into());
        }
        let argument = StructuralArgument {
            place: parameter.place,
            path: input.path.clone(),
            access: StructuralAccess::Owned,
        };
        let root = self
            .structural_values
            .get(&parameter.place)
            .ok_or("provider storage entry has no actual argument")?;
        if !case_projection_in_value_is_active(
            &self.structural_types(),
            root,
            &self.array_initialization.cases(&self.structural_cases),
            &input.path,
        )
        .map_err(|reason| format!("provider storage entry case: {reason:?}"))?
        {
            return Err("provider storage entry path is inactive".into());
        }
        let value = crate::engine::custody::resolve_single_structural_argument(
            &self.structural_types(),
            &self.structural_values,
            &argument,
        )
        .map_err(|reason| format!("provider storage lost its entry projection: {reason:?}"))?;
        let home = StructuralRuntimePlace::from(&value);
        if self.provider_storage.descriptors.contains_key(&home) {
            return Err("provider storage entry occurrence is already bound".into());
        }
        let mut roles = self
            .program
            .access_lifecycle_plans()
            .iter()
            .map(|plan| &plan.storage)
            .filter(|storage| storage.carrier == value.structural_type);
        let storage = roles
            .next()
            .ok_or("provider storage has no retained extent roles")?;
        if roles.any(|other| {
        other.base != storage.base
            || other.length != storage.length
            || other.granted != storage.granted
            || matches!((other.vacant, storage.vacant), (Some(left), Some(right)) if left != right)
    }) {
        return Err("internal compiler error: provider storage has conflicting size roles".into());
    }
        let (declared, _) = terminal_psi::StructuralPathQualification::select(
            &parameter.qualifications,
            &parameter.projected_qualifications,
            &input.path,
        );
        if !declared.contains(&storage.granted)
            || !declared
                .iter()
                .all(|domain| value.qualifications.contains(domain))
        {
            return Err("provider storage entry lacks its declared granted extent premises".into());
        }
        if !self
            .live_claims
            .values()
            .any(|claim| claim.place == Some(parameter.place) && claim.path == input.path)
        {
            return Err("provider storage entry has no exact live ownership claim".into());
        }
        if !self
            .provider_storage_geometry_matches(
                &home,
                storage,
                input.extent.base(),
                input.extent.length(),
            )
            .map_err(|error| error.to_string())?
        {
            return Err("provider storage differs from the actual entry geometry".into());
        }
        let loan = input
            .extent
            .loan(0, input.extent.length())
            .map_err(|reason| format!("provider storage range: {reason}"))?;
        input
            .profile
            .restrict_to_loan(&loan)
            .map_err(|reason| format!("provider storage profile: {reason}"))?;
        // Reject any overlap with an already bound live issuance in the same
        // `(origin, address_space, era)` before allocating a descriptor slot.
        for (_, existing) in self.provider_storage.allocations.iter() {
            if let ProviderStorageSlot::Live { allocation, .. } = existing {
                let existing = allocation.extent();
                if existing.origin() == input.extent.origin()
                    && existing.address_space() == input.extent.address_space()
                    && existing.era() == input.extent.era()
                    && existing.base() < input.extent.end()
                    && input.extent.base() < existing.end()
                {
                    return Err("provider storage overlaps an already bound issuance".into());
                }
            }
        }
        Ok(home)
    }
}

fn returned_storage_claim(
    types: &crate::embedding::program::ProgramDeclarations<
        '_,
        terminal_psi::StructuralTypeDeclaration,
    >,
    cases: &impl CaseSelections,
    result: &crate::boundary::results::TerminalStructuralResult,
    returned_claims: &[terminal_psi::StructuralResultClaimBinding],
    home: &StructuralRuntimePlace,
) -> Option<usize> {
    returned_claims.iter().position(|binding| {
        result.claims.contains(&binding.claim)
            && case_projection_in_value_is_active(types, &result.value, cases, &binding.path)
                .is_ok_and(|active| active)
            && project_structural_value(types, &result.value, &binding.path)
                .is_ok_and(|selected| StructuralRuntimePlace::from(&selected) == *home)
    })
}
