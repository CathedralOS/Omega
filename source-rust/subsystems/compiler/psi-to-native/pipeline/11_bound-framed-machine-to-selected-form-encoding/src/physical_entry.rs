//! Encode the checked switch to the physical entry stack.
use crate::physical_stack_switch::encode;
use diagnostics::Diagnostic;
pub use encoded_body::entries::EncodedPhysicalEntry;
use physical_recipes::physical_entry::PhysicalEntryParts;

pub fn encode_physical_entry<Origin, Context>(
    plan: bound_framed_machine::entries::BoundPhysicalEntry<Origin, Context>,
) -> Result<EncodedPhysicalEntry<Context>, Diagnostic> {
    let PhysicalEntryParts { context, switch } = plan.into_parts();
    let (bridge, switch) = encode(switch)?;
    Ok(EncodedPhysicalEntry::from_encoding(
        encoded_body_issuer::ENCODER,
        context,
        bridge.into_code(),
        switch,
    ))
}
