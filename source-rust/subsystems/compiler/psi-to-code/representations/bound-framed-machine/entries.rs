// Support module defining the capability-gated `BoundEntry` wrapper and entry aliases for bound adapters, hosted/physical/callable/private entries, and fixed-activation calls.
use crate::issuer::BindingIssuer;
use function_identity::MachineFunctionIdentity;
use physical_recipes::{
    callable_entry::CallableContext,
    hosted_program::HostedProgramParts,
    imports::PhysicalImportProgram,
    native_entry_bridge::NativeEntryBridgePlan,
    native_foreign_bridge::{ForeignAdapterParts, NativeForeignBridgePlan},
    physical_entry::PhysicalEntryParts,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundEntry<Parts>(Parts);

impl<Parts> BoundEntry<Parts> {
    pub const fn from_binding(_issuer: BindingIssuer, parts: Parts) -> Self {
        Self(parts)
    }

    pub const fn parts(&self) -> &Parts {
        &self.0
    }

    pub fn into_parts(self) -> Parts {
        self.0
    }
}

pub type BoundForeignAdapter<Origin> =
    BoundEntry<ForeignAdapterParts<NativeForeignBridgePlan<Origin>, PhysicalImportProgram<Origin>>>;
pub type BoundHostedEntry<Origin, Context> = BoundEntry<HostedProgramParts<Origin, Context>>;
pub type BoundPhysicalEntry<Origin, Context> = BoundEntry<PhysicalEntryParts<Origin, Context>>;
pub type BoundCallableEntry<Origin> =
    BoundEntry<(CallableContext, Option<NativeEntryBridgePlan<Origin>>)>;
pub type BoundPrivateEntry<Origin> =
    BoundEntry<(MachineFunctionIdentity, BoundCallableEntry<Origin>)>;

pub type BoundFixedActivationCall<Origin> =
    BoundEntry<physical_recipes::fixed_activation::FixedCallPlan<Origin>>;
