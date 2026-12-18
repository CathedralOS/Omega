// Role: validates that a two-surface `ProgramEntry` pairs its semantic and physical calling applications with its target slot and storage contract.

use super::model::ValidatedNativeProgramEntryCallingPlans;
use build_providers::plans::{ServiceMethod, ServiceSchema};
use calling_conventions::ValidatedBoundaryEntryPlan;
use calling_conventions::{
    BoundaryCallingApplication, BoundarySignatureGeometry, BoundaryValueClass,
};
use program_entry_contracts::{SelectedProgramEntrySignature, SelectedProgramStorageEntryPlan};

pub(crate) fn validate_paired_calling_plans(
    source: &SelectedProgramEntrySignature,
    semantic: &BoundaryCallingApplication,
    physical: &BoundaryCallingApplication,
    storage: &SelectedProgramStorageEntryPlan,
) -> Result<ValidatedNativeProgramEntryCallingPlans, String> {
    let slot = source.target_slot();
    let (Some(expected_semantic), Some(expected_physical), Some(physical_requirement)) = (
        slot.semantic_calling_convention,
        slot.physical_calling_convention,
        slot.physical_arrival_requirement,
    ) else {
        return Err(
            "selected ProgramEntry has an incomplete two-surface calling declaration".into(),
        );
    };
    if storage.target_slot() != slot {
        return Err("selected ProgramEntry storage contract drifted from its target slot".into());
    }
    let methods = &storage.schema().declaration.methods;
    let semantic_method = selected_method(methods, slot.semantic_arrival_requirement)?;
    let physical_method = selected_method(methods, physical_requirement)?;
    let is_direct_physical = slot.schema == target::ProgramEntrySchema::UefiPhysicalImage;
    if Some(
        storage
            .schema()
            .identity_text(semantic_method.requirement_identity),
    ) != storage.identities().text(storage.requirement_identity())
        || (!is_direct_physical
            && semantic_method.requirement_identity == physical_method.requirement_identity)
        || (is_direct_physical
            && semantic_method.requirement_identity != physical_method.requirement_identity)
    {
        return Err("selected ProgramEntry lost its distinct exact arrival requirements".into());
    }
    let semantic_plan = join_application(
        storage.schema(),
        semantic,
        semantic_method,
        slot.owner.native_target(),
    )?;
    let physical_plan = join_application(
        storage.schema(),
        physical,
        physical_method,
        slot.owner.native_target(),
    )?;
    if !semantic_plan
        .plan()
        .call
        .policy
        .matches_program_entry_convention(expected_semantic)
        || !physical_plan
            .plan()
            .call
            .policy
            .matches_program_entry_convention(expected_physical)
    {
        return Err("selected ProgramEntry calling policies drifted from their target slot".into());
    }

    let semantic_shapes = || {
        semantic_plan
            .plan()
            .call
            .parameters
            .iter()
            .map(|placement| placement.shape)
    };
    let semantic_source_pairing = match slot.schema {
        target::ProgramEntrySchema::ProgramStorageApplication
        | target::ProgramEntrySchema::LinuxCliApplication => {
            source.declared_type_signature()? == semantic_method.declared_type_signature
                && semantic_shapes().eq(source
                    .visible_parameters()
                    .iter()
                    .map(|parameter| parameter.value_shape()))
                && !semantic_method.has_result
                && !semantic_method.result_type_identity.is_valid()
                && semantic_plan.plan().call.result.is_none()
        }
        target::ProgramEntrySchema::UefiPhysicalImage => {
            source.declared_type_signature()? == physical_method.declared_type_signature
                && semantic_shapes().eq(source
                    .visible_parameters()
                    .iter()
                    .map(|parameter| parameter.value_shape()))
                && physical_method.has_result
                && physical_method.result_type_identity.is_valid()
                && physical_plan.plan().call.result.is_some()
        }
        target::ProgramEntrySchema::HostedApplication => {
            // Hosted applications pass two `{ptr, len}` extents; Darwin AAPCS64
            // classifies the 16-byte pair as an integer aggregate whereas other
            // targets pass it as a 16-byte integer shape.
            let expected_extent_shape = if semantic_plan.plan().call.policy
                == calling_conventions::CallingPolicy::DarwinAapcs64
            {
                calling_conventions::ValueShape::integer_aggregate(16, 8)
            } else {
                calling_conventions::ValueShape::integer(16, 8)
            };
            source.visible_parameters().is_empty()
                && semantic_method.parameter_count == 2
                && semantic_method.parameter_type_identities.len() == 2
                && semantic_method
                    .parameter_type_identities
                    .iter()
                    .all(|identity| identity == &semantic_method.parameter_type_identities[0])
                && semantic_shapes().eq([expected_extent_shape; 2])
                && has_internal_storage_signature(
                    &semantic.signature,
                    slot.owner.native_target().pointer_size,
                )
                && !semantic_method.has_result
                && !semantic_method.result_type_identity.is_valid()
                && semantic_plan.plan().call.result.is_none()
        }
    };
    if !semantic_source_pairing {
        return Err(
            "selected ProgramEntry semantic plan is not paired with its source signature".into(),
        );
    }
    let contract = storage
        .physical_contract()
        .ok_or_else(|| "selected ProgramEntry lost its physical calling contract".to_owned())?;
    if contract.target_slot() != slot
        || contract.identities().text(contract.requirement_identity())
            != Some(
                storage
                    .schema()
                    .identity_text(physical_method.requirement_identity),
            )
        || !contract
            .parameter_type_identities()
            .iter()
            .zip(physical_method.parameter_type_identities.iter())
            .all(|(left, right)| {
                contract.identities().text(*left)
                    == Some(storage.schema().declaration.identities.text(*right))
            })
        || contract.parameter_type_identities().len()
            != physical_method.parameter_type_identities.len()
        || physical_method.has_result != contract.boundary_entry_plan().call.result.is_some()
        || Some(
            storage
                .schema()
                .declaration
                .identities
                .text(physical_method.result_type_identity),
        ) != contract.identities().text(contract.result_type_identity())
        || contract.boundary_entry_plan() != physical_plan.plan()
        || contract.calling_plan_report_fingerprint() != physical_plan.contract_report_fingerprint()
    {
        return Err("selected ProgramEntry physical plan drifted from its target contract".into());
    }
    Ok(ValidatedNativeProgramEntryCallingPlans {
        semantic: semantic_plan.clone(),
        physical: physical_plan.clone(),
    })
}

fn has_internal_storage_signature(
    signature: &BoundarySignatureGeometry,
    pointer_size: usize,
) -> bool {
    let Ok(pointer_bytes) = u16::try_from(pointer_size) else {
        return false;
    };
    signature.parameters.len() == 2
        && signature.result.is_none()
        && signature.parameters.iter().all(|root| {
            let Some(shape) = signature.shapes.get(usize::from(*root)) else {
                return false;
            };
            let BoundaryValueClass::Record {
                first_field,
                field_count: 2,
            } = shape.class()
            else {
                return false;
            };
            if shape.byte_size() != 16 || shape.alignment() != 8 {
                return false;
            }
            let Some(fields) = signature
                .fields
                .get(usize::from(first_field)..)
                .and_then(|fields| fields.get(..2))
            else {
                return false;
            };
            fields
                .iter()
                .zip([(0u16, pointer_bytes, pointer_bytes), (8u16, 8u16, 8u16)])
                .all(|(field, (offset, byte_size, alignment))| {
                    field.byte_offset() == offset
                        && signature
                            .shapes
                            .get(usize::from(field.shape()))
                            .is_some_and(|word| {
                                word.class() == BoundaryValueClass::Integer
                                    && word.byte_size() == byte_size
                                    && word.alignment() == alignment
                            })
                })
        })
}

fn selected_method<'schema>(
    methods: &'schema [ServiceMethod],
    spelling: &str,
) -> Result<&'schema ServiceMethod, String> {
    let semantic_vocabulary::RequirementName {
        owner,
        method: name,
    } = semantic_vocabulary::RequirementName::parse(spelling).ok_or_else(|| {
        "selected ProgramEntry has an invalid target requirement spelling".to_owned()
    })?;
    let mut methods = methods
        .iter()
        .filter(|method| method.requirement_owner == owner && method.name == name);
    let method = methods
        .next()
        .ok_or_else(|| format!("selected ProgramEntry schema lost requirement `{spelling}`"))?;
    if methods.next().is_some() {
        return Err(format!(
            "selected ProgramEntry schema repeats requirement `{spelling}`"
        ));
    }
    Ok(method)
}

#[test]
fn replay_selects_the_exact_hosted_arrival_owner_and_method() {
    let entry = target::TargetProfile::LinuxX64.program_entry_slot();
    let arrival = entry.physical_arrival_requirement.unwrap();
    let exact = ServiceMethod {
        requirement_owner: "targets::linux_x86_64::LinuxX86_64PhysicalEntry".into(),
        name: "enter".into(),
        ..ServiceMethod::default()
    };
    let wrong_owner = ServiceMethod {
        requirement_owner: "other::linux_x86_64::LinuxX86_64PhysicalEntry".into(),
        ..exact.clone()
    };
    let wrong_method = ServiceMethod {
        name: "leave".into(),
        ..exact.clone()
    };
    let mut methods = vec![wrong_owner, wrong_method];
    assert!(selected_method(&methods, arrival).is_err());
    methods.push(exact.clone());
    assert_eq!(selected_method(&methods, arrival), Ok(&exact));
    methods.push(exact);
    assert!(selected_method(&methods, arrival).is_err());
}

fn join_application<'application>(
    schema: &ServiceSchema,
    application: &'application BoundaryCallingApplication,
    method: &ServiceMethod,
    target: target::NativeTarget,
) -> Result<&'application ValidatedBoundaryEntryPlan, String> {
    if application.target != target
        || application.requirement_identity != schema.identity_text(method.requirement_identity)
        || schema
            .calling_application(&application.abi)
            .is_none_or(|plan| {
                plan.report_fingerprint != application.report_fingerprint
                    || plan.commitment.as_bytes() != application.commitment
            })
    {
        return Err(
            "selected ProgramEntry lost exact calling-application identity and custody".into(),
        );
    }
    Ok(&application.plan)
}
