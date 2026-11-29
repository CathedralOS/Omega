//! Encode an already selected callable bridge and preserve its exact entry contract.
use crate::native_entry_bridge::encode_native_entry_bridge;
pub use encoded_body::entries::{CallableEntryTransport, EncodedPrivateEntry};
use physical_recipes::native_entry_bridge::NativeEntryBridgeError;

pub fn encode_callable_entry_transport<Origin>(
    plan: bound_framed_machine::entries::BoundCallableEntry<Origin>,
) -> Result<CallableEntryTransport, NativeEntryBridgeError> {
    let (context, bridge) = plan.into_parts();
    let bridge = bridge
        .map(|plan| encode_native_entry_bridge(plan).map(|bridge| bridge.into_code()))
        .transpose()?;
    Ok(CallableEntryTransport::from_encoding(
        encoded_body_issuer::ENCODER,
        context,
        bridge,
    ))
}

pub fn encode_private_function_entry<Origin>(
    plan: bound_framed_machine::entries::BoundPrivateEntry<Origin>,
) -> Result<EncodedPrivateEntry, NativeEntryBridgeError> {
    let (identity, transport) = plan.into_parts();
    Ok(EncodedPrivateEntry::from_encoding(
        encoded_body_issuer::ENCODER,
        identity,
        encode_callable_entry_transport(transport)?,
    ))
}
