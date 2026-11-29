//! Encode the entry and its import stubs from the same selected physical plan.
use diagnostics::Diagnostic;
pub use encoded_body::entries::EncodedHostedProgramEntry;
use physical_recipes::hosted_program::HostedProgramParts;

pub fn encode_hosted_program_entry<Origin, Context>(
    plan: bound_framed_machine::entries::BoundHostedEntry<Origin, Context>,
) -> Result<EncodedHostedProgramEntry<Context>, Diagnostic> {
    let HostedProgramParts {
        context,
        entry,
        imports,
    } = plan.into_parts();
    Ok(EncodedHostedProgramEntry::from_encoding(
        encoded_body_issuer::ENCODER,
        context,
        crate::hosted_entry::encode_hosted_entry(entry).map_err(Diagnostic::error)?,
        crate::imports::encode_import_program(imports),
    ))
}
