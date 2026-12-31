// Access view inputs, validated placement plans, lifecycle storage custody, and RAM field correspondence types.

use crate::StructuralAccess;
use crate::TerminalIdentityIndex;
use semantic_vocabulary::MachineId;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AccessViewInputError {
    MachineMissing,
    DeclarationMissing,
    MachineIdentityMismatch,
    StateIdentityMismatch,
    CarrierIdentityMissing,
    ParameterMissing,
    CarrierMismatch,
    AccessMismatch,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TerminalAccessViewInput {
    pub machine: MachineId,
    pub position: u32,
    pub runtime_position: u32,
    pub carrier_identity: TerminalIdentityIndex,
    pub source_machine_identity: TerminalIdentityIndex,
    pub source_state_identity: TerminalIdentityIndex,
    pub source_parameter_identity: TerminalIdentityIndex,
    pub access: StructuralAccess,
    pub binding_is_const: bool,
    pub binding_is_mutable: bool,
    pub view_identity: TerminalIdentityIndex,
    pub policy_identity: TerminalIdentityIndex,
    pub policy_plan_machine_identity: TerminalIdentityIndex,
    pub schema_identity: TerminalIdentityIndex,
    pub placement_report_fingerprint: u64,
    pub placement_commitment: [u8; 32],
}

// Length-prefixing both segments prevents collisions when either name contains `:`.
pub fn canonical_access_view_identity(policy: &str, schema: &str) -> String {
    format!(
        "access-view:{}:{policy}:{}:{schema}",
        policy.len(),
        schema.len()
    )
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AccessViewPlanError {
    DuplicateCarrier,
    DuplicateAccessor,
    CarrierMissing,
    SchemaMissing,
    CarrierNotRecord,
    SchemaNotRecord,
    IdentityMissing,
    ViewIdentityMismatch,
    InputPlanMismatch,
    InputMissing {
        machine: semantic_vocabulary::MachineId,
        runtime_position: usize,
    },
    /// Inputs must be strictly ordered by `(machine, runtime_position)`;
    /// this names the first row that repeats or precedes its predecessor.
    InputOutOfOrder {
        machine: semantic_vocabulary::MachineId,
        runtime_position: u32,
    },
    FieldSlotMismatch,
    ViewFieldMismatch,
    SchemaFieldMismatch,
    AccessorMissing,
    DuplicateBoundary,
    BoundaryMissing,
    BoundaryCarrierMismatch,
    OperationNotAdmitted,
    OperationSignatureMismatch,
    CarrierStorageMismatch,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalAccessViewPlan {
    pub carrier: semantic_vocabulary::StructuralTypeId,
    pub schema: semantic_vocabulary::StructuralTypeId,
    pub view_identity: TerminalIdentityIndex,
    pub policy_identity: TerminalIdentityIndex,
    pub policy_plan_machine_identity: TerminalIdentityIndex,
    pub schema_identity: TerminalIdentityIndex,
    pub placement: access_admission::ValidatedPlacement,
    pub fields: Vec<TerminalAccessFieldPlan>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalAccessLifecyclePlan {
    pub boundary: semantic_vocabulary::BoundaryMachineId,
    pub target: Option<crate::TargetLayoutInput>,
    pub operation: TerminalAccessLifecycleOperation,
    pub execution: TerminalAccessLifecycleExecution,
    pub storage: TerminalAccessStorage,
    pub schema: semantic_vocabulary::StructuralTypeId,
    pub image_fields: Vec<semantic_vocabulary::StructuralFieldId>,
    pub policy_identity: TerminalIdentityIndex,
    pub policy_plan_machine_identity: TerminalIdentityIndex,
    pub schema_identity: TerminalIdentityIndex,
    pub placement: access_admission::ValidatedPlacement,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TerminalAccessLifecycleExecution {
    SelectedProvider,
    CompilerPrimitive {
        profile_type: Option<semantic_vocabulary::StructuralTypeId>,
        profile_requirements: Vec<TerminalAccessProfileRequirement>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalAccessProfileRequirement {
    pub boundary: semantic_vocabulary::BoundaryMachineId,
    pub owner: crate::NominalDeclarationIdentity,
    pub callable: TerminalIdentityIndex,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalAccessStorage {
    pub carrier: semantic_vocabulary::StructuralTypeId,
    pub owner: TerminalAccessOwner,
    pub base: semantic_vocabulary::StructuralFieldId,
    pub length: semantic_vocabulary::StructuralFieldId,
    pub granted: semantic_vocabulary::StructuralDomainId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TerminalAccessOwner {
    Extent,
}

impl TerminalAccessStorage {
    pub fn same_custody(&self, other: &Self) -> bool {
        self.carrier == other.carrier
            && self.owner == other.owner
            && self.base == other.base
            && self.length == other.length
            && self.granted == other.granted
    }

    pub fn owner_storage_path(
        &self,
        _types: &[crate::StructuralTypeDeclaration],
    ) -> Option<Vec<crate::StructuralPathSegment>> {
        match self.owner {
            TerminalAccessOwner::Extent => Some(Vec::new()),
        }
    }

    pub fn owner_carrier(&self) -> semantic_vocabulary::StructuralTypeId {
        match self.owner {
            TerminalAccessOwner::Extent => self.carrier,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ResidentReferenceSource {
    pub base: semantic_vocabulary::StructuralFieldId,
    pub length: semantic_vocabulary::StructuralFieldId,
    pub granted: semantic_vocabulary::StructuralDomainId,
    pub resident: semantic_vocabulary::StructuralDomainId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TerminalAccessLifecycleOperation {
    View,
}

#[derive(Debug, Clone, Copy)]
pub struct TerminalAccessProfileOperand {
    pub storage: usize,
    pub profile: usize,
    pub occupied: bool,
}

impl TerminalAccessLifecycleOperation {
    // Maps each lifecycle operation to its fixed `(storage, profile)` argument positions and
    // whether that storage slot must already be occupied.
    pub const fn profile_operands(self) -> &'static [TerminalAccessProfileOperand] {
        match self {
            Self::View => &[TerminalAccessProfileOperand {
                storage: 0,
                profile: 1,
                occupied: false,
            }],
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalAccessFieldPlan {
    pub access_slot: u32,
    pub view_field: TerminalIdentityIndex,
    pub schema_field: TerminalIdentityIndex,
    pub accessor: semantic_vocabulary::StructuralTypeId,
    pub operations: Vec<TerminalAccessor>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TerminalAccessorKind {
    Read,
    Take,
    Write,
    Swap,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalAccessor {
    pub boundary: semantic_vocabulary::BoundaryMachineId,
    pub kind: TerminalAccessorKind,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AccessRamFieldCorrespondence {
    pub access_slot: u32,
    pub source_field: semantic_vocabulary::StructuralFieldId,
    pub byte_offset: u64,
    pub transfer_width_bits: u16,
    pub codec: AccessRamFieldCodec,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AccessRamFieldCodec {
    Scalar {
        logical: semantic_vocabulary::ScalarType,
        stored: semantic_vocabulary::ScalarType,
    },
    Structural(semantic_vocabulary::StructuralTypeId),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AccessRamCorrespondence {
    pub schema: semantic_vocabulary::StructuralTypeId,
    pub carrier: semantic_vocabulary::StructuralTypeId,
    pub source_byte_length: u64,
    pub required_base: access_admission::BaseCongruence,
    pub fields: Vec<AccessRamFieldCorrespondence>,
}

impl AccessRamCorrespondence {
    /// A checked representation view can present a scalar as an ordinary
    /// record. Only an identity codec covering the entire cell preserves
    /// the scalar's access width and encoding.
    pub fn whole_scalar(&self) -> Option<semantic_vocabulary::ScalarType> {
        let [field] = self.fields.as_slice() else {
            return None;
        };
        let AccessRamFieldCodec::Scalar { logical, stored } = field.codec else {
            return None;
        };
        (field.byte_offset == 0
            && logical == stored
            && self.source_byte_length != 0
            && self.source_byte_length.checked_mul(8)? == u64::from(field.transfer_width_bits))
        .then_some(stored)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AccessorValue {
    Scalar(semantic_vocabulary::ScalarType),
    Structural(semantic_vocabulary::StructuralTypeId),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AccessorScalarBoundaryDemand {
    pub boundary: semantic_vocabulary::BoundaryMachineId,
    pub carrier: semantic_vocabulary::StructuralTypeId,
    pub schema: semantic_vocabulary::StructuralTypeId,
    pub accessor: semantic_vocabulary::StructuralTypeId,
    pub view_field: crate::TerminalIdentityIndex,
    pub access_slot: u32,
    pub placement_commitment: [u8; 32],
    pub operation: TerminalAccessorKind,
    pub access: crate::StructuralAccess,
    pub value: AccessorValue,
    pub byte_offset: u64,
    pub transfer_width_bits: u16,
    pub placement_byte_extent: u64,
    pub observation: access_vocabulary::ObservationModel,
}

impl AccessorScalarBoundaryDemand {
    pub fn uses_stable_observation(&self) -> bool {
        self.observation == access_vocabulary::ObservationModel::Stable
    }
}
