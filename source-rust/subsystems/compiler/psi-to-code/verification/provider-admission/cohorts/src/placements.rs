// Defines pure callback placement and private-materialization records carried
// from provider correspondence into provider admission and installation records.

use calling_conventions::{
    BoundaryEntryPlan, CallbackMaterializationContext, CallbackRequirementId,
    NativeParameterApplication, NativePlace, StaticMachineBinderId,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NativeCallbackPlacement {
    pub application_index: u32,
    pub static_machine_ordinal: u32,
    pub canonical_requirement_overload: std::sync::Arc<str>,
    pub contract_commitment: [u8; 32],
    pub boundary_entry_plan: BoundaryEntryPlan,
    pub entry_parameters: Vec<NativeCallbackEntryParameter>, // Ordered nominal native rows of the callback's inbound requirement.
    pub private_materialization: Option<BoundCallbackPrivateMaterialization>, // `Some` when a registrar materializes a private callback binding at this call site.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NativeCallbackEntryParameter {
    pub application: NativeParameterApplication,
    pub origin: calling_conventions::BoundaryNativeParameterOrigin,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PrivateCallbackDestinationApplication {
    Direct {
        application: NativeParameterApplication,
    },
    Field {
        root: NativeParameterApplication,
        placements: calling_conventions::PrivateCallbackPlacements,
    },
}

impl PrivateCallbackDestinationApplication {
    pub fn application(&self) -> &NativeParameterApplication {
        match self {
            Self::Direct { application } => application,
            Self::Field { root, .. } => root,
        }
    }

    pub fn placements(&self) -> Option<&calling_conventions::PrivateCallbackPlacements> {
        match self {
            Self::Direct { .. } => None,
            Self::Field { placements, .. } => Some(placements),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundCallbackPrivateMaterialization {
    pub registrar_invokes_callback: bool, // False denotes no same-stack edge during registration.
    pub binder: StaticMachineBinderId,
    pub destination: NativePlace,
    pub requirement: CallbackRequirementId,
    pub registrar_boundary_entry_plan: BoundaryEntryPlan,
    pub registrar_calling_plan_report_fingerprint: u64,
    pub registrar_application_report_fingerprint: u64,
    pub registrar_application_commitment: [u8; 32],
    pub registrar_application: calling_conventions::BoundaryCallingApplication,
    pub destination_application: PrivateCallbackDestinationApplication,
    pub context: CallbackMaterializationContext,
}
