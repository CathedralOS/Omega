use super::UnitEntryForm;
use diagnostics::Diagnostic;

fn invalid(reason: &str) -> Diagnostic {
    Diagnostic::error(format!("hosted loader-stack entry: {reason}"))
        .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed)
}

fn require_hosted_entry(artifact: &crate::ObjectArtifact) -> Result<(), Diagnostic> {
    if artifact.profile().is_none_or(|profile| {
        profile.program_entry_slot().schema != target::ProgramEntrySchema::HostedApplication
    }) || artifact.physical_entry_binding().is_some()
        || artifact.hosted_receiver_binding().is_some()
        || !artifact.has_free_unit_entry()?
    {
        return Err(invalid("requires the exact free Unit hosted program entry"));
    }
    let demand = crate::derive_stack_demand(artifact, artifact.entry)
        .map_err(|error| invalid(&error.to_string()))?;
    if !demand.requires_host_stack() || demand.ceiling_bytes().is_some() {
        return Err(invalid("closure has no hosted foreign-stack demand"));
    }
    Ok(())
}

pub(super) fn validate(
    form: &UnitEntryForm,
    artifact: &crate::ObjectArtifact,
    object: &native_object::ObjectPlan,
    text: &[u8],
    relocations: &native_object::RelocationPlan,
    shim: &super::EntryShim,
    output: &image::EmittedImageOutput,
) -> Result<(), Diagnostic> {
    require_hosted_entry(artifact)?;
    let start = artifact.text_bytes.len();
    let bytes = text
        .get(start..)
        .ok_or_else(|| invalid("entry span is outside its text"))?;
    if text.get(..start) != Some(artifact.text_bytes.as_slice())
        || *relocations != artifact.relocations
        || !crate::hosted_loader::matches_entry(
            artifact.target,
            start,
            artifact.entry_function().text_offset,
            bytes,
        )
    {
        return Err(invalid("loader stack, call, return or image entry changed"));
    }
    let mut expected_object = artifact.object.clone();
    let (symbol, offset) = super::install_entry_shim_metadata(
        &mut expected_object,
        start,
        bytes.len(),
        form.name,
        &|| invalid("entry text section is missing"),
    )?;
    if *shim != form.surface.shim(symbol, offset)
        || output.final_text_bytes.get(offset..text.len()) != Some(bytes)
        || *object != expected_object
        || !super::unique_region(object, symbol, offset, bytes.len(), output)
        || !(form.header_check)(output, offset, bytes)
    {
        return Err(invalid("loader stack, call, return or image entry changed"));
    }
    Ok(())
}
