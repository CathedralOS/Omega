// Captures and records resource-profile provider calls and verifies that lifecycle operations present an unmodified profile for the exact live extent binding.

use super::ProviderStorageBinding;
use crate::boundary::effects::AdmittedBoundarySupply;
use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::{StructuralRuntimePlace, TerminalStructuralValue};
use crate::engine::execution::TerminalExecution;
use access_admission::ValidatedResourceProfile;
use semantic_vocabulary::{BoundaryMachineId, MachineId, StructuralTypeId};
use terminal_psi::{StructuralAccess, StructuralArgument, TerminalAccessLifecycleExecution};

pub(crate) struct PendingResourceProfile {
    boundary: BoundaryMachineId,
    provider: MachineId,
    backing: Option<ProviderStorageBinding>, // Snapshot of the extent's binding at call entry; must still match when consumed.
    result_type: StructuralTypeId,
}

#[derive(Clone)]
pub(crate) struct CompletedResourceProfile {
    pub(crate) boundary: BoundaryMachineId,
    pub(crate) provider: MachineId,
    pub(crate) backing: Option<ProviderStorageBinding>, // Ties this profile result to the exact binding it was queried for.
    pub(crate) result_type: StructuralTypeId,
}

impl TerminalExecution<'_> {
    pub(crate) fn lifecycle_profile(
        &self,
        plan: &terminal_psi::TerminalAccessLifecyclePlan,
        role_position: usize,
        storage: &TerminalStructuralValue,
        profile: &TerminalStructuralValue,
    ) -> Result<(ProviderStorageBinding, ValidatedResourceProfile), TerminalInterpretError> {
        let TerminalAccessLifecycleExecution::CompilerPrimitive {
            profile_type: Some(profile_type),
            profile_requirements,
        } = &plan.execution
        else {
            return Err(malformed());
        };
        let operands = plan.operation.profile_operands();
        if profile_requirements.len() != operands.len() {
            return Err(malformed());
        }
        let requirement = profile_requirements.get(role_position).ok_or(malformed())?;
        let operand = operands.get(role_position).ok_or(malformed())?;
        let completion = self
            .provider_storage
            .completed_profiles
            .get(&StructuralRuntimePlace::from(profile))
            .ok_or(TerminalInterpretError::ContentTransformationMismatch(
                "placement profile is not an unchanged selected-provider result",
            ))?;
        let content = match plan.operation {
            terminal_psi::TerminalAccessLifecycleOperation::Initialize => Some(
                plan.storage
                    .owned_content()
                    .map_err(TerminalInterpretError::ContentTransformationMismatch)?
                    .0,
            ),
            terminal_psi::TerminalAccessLifecycleOperation::MoveOut => match plan.storage.owner {
                terminal_psi::TerminalAccessOwner::Extent => Some(
                    plan.storage
                        .owned_content()
                        .map_err(TerminalInterpretError::ContentTransformationMismatch)?
                        .1,
                ),
                terminal_psi::TerminalAccessOwner::Run { .. } => None,
            },
            terminal_psi::TerminalAccessLifecycleOperation::View => None,
            terminal_psi::TerminalAccessLifecycleOperation::Relocate => {
                if operand.occupied {
                    None
                } else {
                    Some(
                        plan.storage
                            .owned_content()
                            .map_err(TerminalInterpretError::ContentTransformationMismatch)?
                            .0,
                    )
                }
            }
        };
        if profile.structural_type != *profile_type
            || completion.result_type != *profile_type
            || completion.boundary != requirement.boundary
            || self.boundary_supplies.get(&requirement.boundary).copied()
                != Some(AdmittedBoundarySupply::CheckedProvider(completion.provider))
            || storage.structural_type != plan.storage.carrier
            || !terminal_semantics::backing_has_granted_domain(
                &self.program.catalogs,
                plan.storage.carrier,
                plan.storage.granted,
                &storage.qualifications,
                &storage.projected_qualifications,
            )
            || content.is_some_and(|content| !storage.qualifications.contains(&content))
        {
            return Err(TerminalInterpretError::ContentTransformationMismatch(
                "placement lost its exact profile provider, result, or required grant",
            ));
        }
        let home = StructuralRuntimePlace::from(storage);
        let binding = self
            .provider_storage
            .descriptors
            .get(&home)
            .copied()
            .ok_or(TerminalInterpretError::ContentTransformationMismatch(
                "placement extent has no actual provider backing",
            ))?;
        if completion.backing != Some(binding)
            || match plan.operation {
                terminal_psi::TerminalAccessLifecycleOperation::Initialize => {
                    binding.resident != arena::Handle::default()
                }
                terminal_psi::TerminalAccessLifecycleOperation::MoveOut => {
                    binding.resident == arena::Handle::default()
                }
                terminal_psi::TerminalAccessLifecycleOperation::View => false,
                terminal_psi::TerminalAccessLifecycleOperation::Relocate => {
                    !operand.occupied && binding.resident != arena::Handle::default()
                }
            }
            || !self.is_live_provider_descriptor(&home, &binding)
        {
            return Err(TerminalInterpretError::ContentTransformationMismatch(
                "placement profile belongs to a different or retired allocation window",
            ));
        }
        let (_, _, base) = self.provider_storage.live_provider_allocation(&binding)?;
        if !self.provider_storage_geometry_matches(&home, &plan.storage, base, binding.length)? {
            return Err(TerminalInterpretError::ContentTransformationMismatch(
                "placement descriptor changed its captured allocation geometry",
            ));
        }
        let supplied = super::profile_values::read(self, profile)?;
        let normalized = access_admission::validate_resource_profile(supplied, binding.length)
            .map_err(|diagnostic| TerminalInterpretError::ResourceProfile {
                boundary: requirement.boundary,
                diagnostic,
            })?;
        Ok((binding, normalized))
    }

    pub(crate) fn capture_resource_profile_call(
        &mut self,
        boundary: BoundaryMachineId,
        provider: MachineId,
        arguments: &[StructuralArgument],
        handler: &mut impl crate::TerminalEffectHandler,
    ) -> Result<Option<PendingResourceProfile>, TerminalInterpretError> {
        let Some((plan, result_type)) =
            self.program
                .access_lifecycle_plans()
                .iter()
                .find_map(|plan| match &plan.execution {
                    TerminalAccessLifecycleExecution::CompilerPrimitive {
                        profile_type: Some(result_type),
                        profile_requirements,
                    } if profile_requirements
                        .iter()
                        .any(|requirement| requirement.boundary == boundary) =>
                    {
                        Some((plan, *result_type))
                    }
                    TerminalAccessLifecycleExecution::SelectedProvider
                    | TerminalAccessLifecycleExecution::CompilerPrimitive { .. } => None,
                })
        else {
            return Ok(None);
        };
        let [argument] = arguments else {
            return Err(malformed());
        };
        if argument.access != StructuralAccess::SharedBorrow {
            return Err(malformed());
        }
        let value =
            self.resolve_live_projection(argument.place, &argument.path, argument.access)?;
        if value.structural_type != plan.storage.carrier
            || !terminal_semantics::backing_has_granted_domain(
                &self.program.catalogs,
                plan.storage.carrier,
                plan.storage.granted,
                &value.qualifications,
                &value.projected_qualifications,
            )
        {
            return Err(TerminalInterpretError::ContentTransformationMismatch(
                "profile supply did not borrow its exact granted extent",
            ));
        }
        let storage = StructuralRuntimePlace::from(&value);
        let mut backing = self.provider_storage.descriptors.get(&storage).copied();
        if backing.is_none() {
            if !self.is_live_provider_owner(&storage) {
                return Err(TerminalInterpretError::ContentTransformationMismatch(
                    "dynamic profile supply has no exact live extent owner",
                ));
            }
            let (base, length) = self
                .provider_storage_geometry(&storage, &plan.storage)?
                .ok_or(malformed())?;
            let request = super::TerminalProviderStorageRequest {
                base,
                length,
                boundary,
                provider,
            };
            if let Some(supply) = handler
                .resolve_provider_storage(&request)
                .map_err(TerminalInterpretError::ResidentStorage)?
            {
                backing = Some(self.bind_dynamic_provider_storage(storage, &request, supply)?);
            }
        }
        Ok(Some(PendingResourceProfile {
            boundary,
            provider,
            backing,
            result_type,
        }))
    }

    pub(crate) fn complete_resource_profile_call(
        &mut self,
        pending: &PendingResourceProfile,
        result: &TerminalStructuralValue,
    ) -> Result<(), TerminalInterpretError> {
        if result.structural_type != pending.result_type {
            return Err(TerminalInterpretError::ContentTransformationMismatch(
                "profile supply returned a different result carrier",
            ));
        }
        let home = StructuralRuntimePlace::from(result);
        if self.provider_storage.completed_profiles.contains_key(&home) {
            return Err(TerminalInterpretError::ContentTransformationMismatch(
                "profile completion would replace an existing result occurrence",
            ));
        }
        self.provider_storage.completed_profiles.insert(
            home,
            CompletedResourceProfile {
                boundary: pending.boundary,
                provider: pending.provider,
                backing: pending.backing,
                result_type: pending.result_type,
            },
        )?;
        Ok(())
    }
}
