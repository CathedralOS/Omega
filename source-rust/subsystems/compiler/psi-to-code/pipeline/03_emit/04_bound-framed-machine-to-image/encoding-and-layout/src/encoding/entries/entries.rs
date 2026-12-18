// We implement stage 11 encoding for every bound entry and adapter recipe
// issued by stage 09 installation binding (`BoundForeignAdapter`,
// `BoundCallableEntry`, `BoundPrivateEntry`, `BoundHostedEntry`, and
// `BoundPhysicalEntry`), along with the shared low-level encoders for adapters,
// imports, bridges, stack switches, fixed activations, and Windows internet
// exports. Each `BoundFormSealed` impl unpacks the bound recipe, emits raw
// machine bytes plus symbolic relocation offsets, and seals the output with
// `encoded_body::issuer::ENCODER`.
//
// We never select registers, stack sizes, or calling conventions here; those
// decisions are already settled in physical planning, and we fail closed if any
// operation or register falls outside the target architecture's encodable set.

pub(crate) mod adapters;
pub(crate) mod callable_entry;
#[path = "fixed_activation/fixed_activation.rs"]
pub(crate) mod fixed_activation;
pub(crate) mod hosted_entry;
pub(crate) mod hosted_program;
pub(crate) mod imports;
pub(crate) mod native_entry_bridge;
pub(crate) mod native_foreign_bridge;
pub(crate) mod physical_entry;
pub(crate) mod physical_stack_switch;
pub(crate) mod windows_internet;

use crate::encoding::{BoundForm, sealed::BoundFormSealed};
use bound_framed_machine::entries::{
    BoundCallableEntry, BoundForeignAdapter, BoundHostedEntry, BoundPhysicalEntry,
    BoundPrivateEntry,
};
use diagnostics::Diagnostic;
use encoded_body::entries::{
    CallableEntryTransport, EncodedForeignAdapter, EncodedHostedProgramEntry, EncodedPhysicalEntry,
    EncodedPrivateEntry,
};
use physical_recipes::native_entry_bridge::NativeEntryBridgeError;
use physical_recipes::native_foreign_bridge::NativeForeignBridgeError;

impl<Origin> BoundFormSealed for BoundForeignAdapter<Origin> {
    type Encoded = EncodedForeignAdapter;
    type Error = NativeForeignBridgeError;

    fn encode_bound(self) -> Result<Self::Encoded, Self::Error> {
        native_foreign_bridge::encode_foreign_adapter(self)
    }
}
impl<Origin> BoundForm for BoundForeignAdapter<Origin> {}

impl<Origin> BoundFormSealed for BoundCallableEntry<Origin> {
    type Encoded = CallableEntryTransport;
    type Error = NativeEntryBridgeError;

    fn encode_bound(self) -> Result<Self::Encoded, Self::Error> {
        callable_entry::encode_callable_entry_transport(self)
    }
}
impl<Origin> BoundForm for BoundCallableEntry<Origin> {}

impl<Origin> BoundFormSealed for BoundPrivateEntry<Origin> {
    type Encoded = EncodedPrivateEntry;
    type Error = NativeEntryBridgeError;

    fn encode_bound(self) -> Result<Self::Encoded, Self::Error> {
        callable_entry::encode_private_function_entry(self)
    }
}
impl<Origin> BoundForm for BoundPrivateEntry<Origin> {}

impl<Origin, Context> BoundFormSealed for BoundHostedEntry<Origin, Context> {
    type Encoded = EncodedHostedProgramEntry<Context>;
    type Error = Diagnostic;

    fn encode_bound(self) -> Result<Self::Encoded, Self::Error> {
        hosted_program::encode_hosted_program_entry(self)
    }
}
impl<Origin, Context> BoundForm for BoundHostedEntry<Origin, Context> {}

impl<Origin, Context> BoundFormSealed for BoundPhysicalEntry<Origin, Context> {
    type Encoded = EncodedPhysicalEntry<Context>;
    type Error = Diagnostic;

    fn encode_bound(self) -> Result<Self::Encoded, Self::Error> {
        physical_entry::encode_physical_entry(self)
    }
}
impl<Origin, Context> BoundForm for BoundPhysicalEntry<Origin, Context> {}
