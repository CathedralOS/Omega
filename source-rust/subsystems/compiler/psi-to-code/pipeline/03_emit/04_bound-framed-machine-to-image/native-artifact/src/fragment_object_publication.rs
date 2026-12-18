// Prepares issued function objects for image composition, attaches private callback objects and admitted entry bindings, and verifies runtime/receiver custody.

use diagnostics::Diagnostic;

use crate::native_artifact_error;
use target_bound_program::entry_settlement::ValidatedNativeProgramEntrySettlement;

pub struct FragmentObjectPublicationRequest<'request> {
    pub runtime: Option<
        published_runtime_input::runtime_provisions::NativeRuntimePlan<
            published_object::ForeignAdapterObject,
        >,
    >, // Optional runtime plan; must match `program_entry` when an entry settlement is present.
    pub program_entry: Option<&'request ValidatedNativeProgramEntrySettlement>, // Admitted entry settlement; `None` for free-Unit or cohort entries.
    pub private_functions: &'request [image_emission::PrivateFunctionObject],
    pub physical_entry: Option<image_emission::EncodedPhysicalEntry>, // Required when `program_entry` targets `UefiX64`.
    pub hosted_entry: Option<image_emission::EncodedHostedProgramEntry>,
    pub retain_composition_source: bool, // Keeps pre-composition object pieces when downstream physical evidence needs them.
}

pub struct CohortFragmentObject {
    pub(crate) base_object: image_emission::ObjectArtifact,
    pub(crate) runtime: Option<
        published_runtime_input::runtime_provisions::NativeRuntimePlan<
            published_object::ForeignAdapterObject,
        >,
    >,
}

pub fn publish_cohort_fragment_object(
    projection: FragmentObjectProjection,
    request: FragmentObjectPublicationRequest<'_>,
) -> Result<CohortFragmentObject, Vec<Diagnostic>> {
    if request.program_entry.is_some() || request.physical_entry.is_some() {
        return Err(native_artifact_error(
            "cohort object publication",
            "cohort compilation requires free-Unit hosted entries",
        ));
    }
    let FragmentObjectProjection { object, .. } = projection;
    let base_object = image_emission::compose_private_function_objects_with_retention(
        object,
        request.private_functions,
        request.retain_composition_source,
    )
    .map_err(|error| native_artifact_error("private object composition", error))?;
    image_emission::require_installed_root_provision(&base_object)
        .map_err(|error| native_artifact_error("installed physical stack", error))?;
    let runtime = request.runtime;
    if let Some(plan) = &runtime {
        plan.host_provisions()
            .require_borrowed_storage_layouts(base_object.borrowed_storage_layouts())
            .map_err(|error| native_artifact_error("runtime provisions", error))?;
    }
    Ok(CohortFragmentObject {
        base_object,
        runtime,
    })
}

pub struct FragmentObjectProjection {
    object: image_emission::ObjectArtifact,
}

impl FragmentObjectProjection {
    pub fn object(&self) -> &image_emission::ObjectArtifact {
        &self.object
    }

    pub fn entry_call_plan(&self) -> Result<&calling_conventions::CallPlan, Vec<Diagnostic>> {
        self.object.entry_call_plan().ok_or_else(|| {
            native_artifact_error(
                "entry transport",
                "emitted entry has no current calling contract",
            )
        })
    }

    pub fn into_object(self) -> image_emission::ObjectArtifact {
        self.object
    }
}

/// The root's runtime adapter objects remain attached when the driver settles the image request.
/// ```compile_fail,E0616
/// fn drop_runtime(mut object: native_artifact::PublishedFragmentObject) {
///     object.runtime = None;
/// }
/// ```
pub struct PublishedFragmentObject {
    pub(crate) object: image_emission::ObjectArtifact,
    pub(crate) runtime: Option<
        published_runtime_input::runtime_provisions::NativeRuntimePlan<
            published_object::ForeignAdapterObject,
        >,
    >,
}

impl PublishedFragmentObject {
    pub fn object(&self) -> &image_emission::ObjectArtifact {
        &self.object
    }
}

pub fn publish_fragment_object(
    projection: FragmentObjectProjection,
    request: FragmentObjectPublicationRequest<'_>,
) -> Result<PublishedFragmentObject, Vec<Diagnostic>> {
    let FragmentObjectProjection { object, .. } = projection;
    let mut object = image_emission::compose_private_function_objects_with_retention(
        object,
        request.private_functions,
        request.retain_composition_source,
    )
    .map_err(|error| native_artifact_error("private object composition", error))?;
    if let Some(hosted_entry) = request.hosted_entry {
        image_emission::bind_hosted_program_entry(&mut object, hosted_entry)
            .map_err(|error| vec![error])?;
    }
    if let Some(entry) = request.program_entry {
        // Every bound access-view loan must map 1:1 to a top-level, unqualified private-entry RAM
        // recipe on a target that supports hosted receiver provisioning; otherwise we fail closed
        // because the entry bridge cannot yet carry nested or qualified referent loans.
        if entry.access_view_establishments().len() != entry.private_entry_ram().len()
            || (!entry.private_entry_ram().is_empty()
                && !(program_entry_contracts::hosted_receiver::supports_hosted_receiver_profile(
                    entry.source().target_slot().owner,
                ) && entry.source().target_slot().owner.native_realization()
                    == Some(object.target())))
            || entry
                .access_view_establishments()
                .iter()
                .zip(entry.private_entry_ram())
                .any(|(loan, recipe)| {
                    loan.input != *recipe.input()
                        || loan.referent.structural_type != recipe.schema()
                        || !loan.referent.path.is_empty()
                        || !loan.referent.qualifications.is_empty()
                })
        {
            return Err(native_artifact_error(
                "ProgramEntry access-view custody",
                "bound access-view establishments require the hosted entry boundary to lend each referent; this bridge does not carry them yet",
            ));
        }
        if entry.source().target_slot().owner == target::TargetProfile::UefiX64 {
            let physical_machine = entry.physical_entry_machine().ok_or_else(|| {
                native_artifact_error(
                    "physical program entry",
                    "semantic entry requires an explicitly selected checked physical adapter",
                )
            })?;
            if object.entry() != physical_machine {
                return Err(native_artifact_error(
                    "physical program entry",
                    "emitted root is not the selected physical entry",
                ));
            }
            let planned = request.physical_entry.ok_or_else(|| {
                native_artifact_error(
                    "physical program entry",
                    "physical entry was not planned and encoded with its bodies",
                )
            })?;
            image_emission::bind_encoded_physical_entry(&mut object, planned)
                .map_err(|diagnostic| vec![diagnostic])?;
        } else if object.hosted_receiver_binding().is_none() {
            return Err(native_artifact_error(
                "ProgramEntry receiver provisioning",
                "hosted entry was not planned and encoded with its bodies",
            ));
        }
    }
    image_emission::require_installed_root_provision(&object)
        .map_err(|error| native_artifact_error("installed physical stack", error))?;
    validate_emitted_receiver_binding(&object, request.program_entry)?;
    if let Some(entry) = request.program_entry
        && request.runtime.as_ref().is_none_or(|runtime| {
            runtime.entry() != entry.checked_entry().terminal_entry()
                || runtime.source_signature_identity()
                    != entry.checked_entry().source_signature_identity()
                || runtime.target_slot() != entry.source().target_slot()
                || runtime.private_entry_ram() != entry.private_entry_ram()
        })
    {
        return Err(native_artifact_error(
            "runtime provisions",
            "runtime entry or private RAM differs from the checked object entry",
        ));
    }
    let runtime = request.runtime;
    if let Some(plan) = &runtime {
        plan.host_provisions()
            .require_borrowed_storage_layouts(object.borrowed_storage_layouts())
            .map_err(|error| native_artifact_error("runtime provisions", error))?;
    }
    Ok(PublishedFragmentObject { object, runtime })
}

/// Prepare the independently issued body for image composition.
///
/// ```compile_fail,E0308
/// fn substitute_view(view: published_object::ObjectPublication) {
///     let _ = native_artifact::emit_fragment_object(view);
/// }
/// ```
pub fn emit_fragment_object(
    issued: published_object::PublishedFunctionObject,
) -> Result<FragmentObjectProjection, Vec<Diagnostic>> {
    let object = image_emission::prepare_object_for_image(issued)
        .map_err(|error| native_artifact_error("fragment object publication", error))?;
    Ok(FragmentObjectProjection { object })
}

fn validate_emitted_receiver_binding(
    object: &image_emission::ObjectArtifact,
    admitted: Option<&ValidatedNativeProgramEntrySettlement>,
) -> Result<(), Vec<Diagnostic>> {
    let binding = object.hosted_receiver_binding();
    let Some(settlement) = admitted else {
        return if binding.is_none() && object.physical_entry_binding().is_none() {
            Ok(())
        } else {
            Err(native_artifact_error(
                "ProgramEntry receiver provisioning",
                "emitted object carries a hosted receiver binding that admission never granted",
            ))
        };
    };
    if settlement.source().target_slot().owner == target::TargetProfile::UefiX64 {
        let admitted_contract = settlement
            .storage_entry()
            .and_then(|storage| storage.physical_contract());
        return if binding.is_none()
            && object.physical_entry_binding().is_some_and(|binding| {
                binding.semantic_entry() == settlement.checked_entry().terminal_entry()
                    && admitted_contract == Some(binding.requirements().contract())
                    && settlement.physical_calling_plan().map(|plan| plan.plan())
                        == Some(binding.plan())
                    && admitted_contract.and_then(|contract| contract.guaranteed_entry_stack())
                        == Some(binding.arrival_stack())
            })
            && settlement.physical_entry_machine() == Some(object.entry())
        {
            Ok(())
        } else {
            Err(native_artifact_error(
                "ProgramEntry receiver provisioning",
                "admitted UEFI physical entry did not reach the emitted entry",
            ))
        };
    }
    let Some(binding) = binding else {
        return Err(native_artifact_error(
            "ProgramEntry receiver provisioning",
            "admitted receiver provisioning did not reach the emitted object",
        ));
    };
    let admitted_contract = settlement
        .storage_entry()
        .and_then(|storage| storage.physical_contract());
    if binding.source() != settlement.source()
        || admitted_contract != Some(binding.physical_contract())
    {
        return Err(native_artifact_error(
            "ProgramEntry receiver provisioning",
            "emitted hosted receiver binding does not carry the admitted source signature and physical contract",
        ));
    }
    Ok(())
}
