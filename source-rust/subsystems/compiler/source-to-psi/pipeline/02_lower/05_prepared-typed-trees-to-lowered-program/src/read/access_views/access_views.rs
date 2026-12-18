//! Placed access views: joins an evaluated `LayoutStorage<Schema, Layout>` with an
//! evaluated `AccessPolicy` domain into an `AccessView` record, its per-field
//! `Accessor` leaf types and boundary operations, and publishes `TerminalAccessViewPlan`
//! and `TerminalAccessViewInput` onto `TerminalModule`.

use access_admission::{AccessFields, ValidatedPlacement, validate_placement};
use access_vocabulary::{
    AccessExposure, AccessPermissions, ExternalRead, FieldAccess, ObservationDemand,
    ObservationModel, StablePermissions,
};
use language_core::ReferenceAccess;
use semantic_vocabulary::{
    AuthoredFieldStorage, AuthoredRecordStorage, BoundaryCompletion, BoundaryMachineId,
    BoundaryRequirementKind, MachineId, StructuralFieldId, StructuralTypeId,
};
use symbols::SymbolHandle;
use terminal_check_tables::{Checked, Construct};
use terminal_psi::{
    ArrayExtent, StructuralAccess, StructuralMultiplicity, StructuralRecordStorage,
    StructuralTypeShape, TerminalAccessFieldPlan, TerminalAccessViewInput, TerminalAccessViewPlan,
    TerminalAccessor, TerminalAccessorKind, TerminalCallableTermination, TerminalModule,
};

use super::Program;
use crate::body::{
    Borrowed, BorrowedReferent, CallTarget, Ceiling, CrashCeiling, DomainInstance, Expression,
    ExpressionKind, OperationalCeilings, Qualification, RecordField, RecordType, Regions,
    Signature, StorageShape, Termination, ValueType,
};
use crate::declare::boundaries::{BoundarySource, GeneratedAccessorBoundary};
use crate::publication::identity as foreign;
use crate::{SourceOrigin, Unserved, refuse};

#[derive(Debug, Clone)]
pub(crate) struct ReadAccessViewField {
    pub access_slot: u32,
    pub schema_field_symbol: SymbolHandle,
    pub schema_field_identity: String,
    pub view_field_id: StructuralFieldId,
    pub view_field_identity: String,
    pub accessor: StructuralTypeId,
    pub accessor_leaf: StructuralTypeId,
    pub byte_offset: u64,
    pub leaf_byte_size: u64,
    pub operations: Vec<TerminalAccessor>,
}

#[derive(Debug, Clone)]
pub(crate) struct ReadAccessView {
    pub carrier: StructuralTypeId,
    pub schema: StructuralTypeId,
    pub layout_record: StructuralTypeId,
    pub domain: DomainInstance,
    pub policy_identity: String,
    pub policy_plan_machine_identity: String,
    pub schema_identity: String,
    pub view_identity: String,
    pub placement: ValidatedPlacement,
    pub image_fields: Vec<StructuralFieldId>,
    pub fields: Vec<ReadAccessViewField>,
}

#[derive(Debug, Clone)]
pub(crate) enum ReadAccessLifecycleTarget {
    Resident {
        view_index: usize,
        extent_carrier: StructuralTypeId,
    },
    Run {
        schema: StructuralTypeId,
        schema_identity: String,
        policy_identity: String,
        policy_plan_machine_identity: String,
    },
}

#[derive(Debug, Clone)]
pub(crate) struct ReadAccessLifecycle {
    pub boundary: BoundaryMachineId,
    pub operation: terminal_psi::TerminalAccessLifecycleOperation,
    pub target: ReadAccessLifecycleTarget,
    pub profile_carrier: StructuralTypeId,
}

#[derive(Debug, Clone)]
pub(crate) struct ReadAccessAccessor {
    pub accessor_leaf: StructuralTypeId,
    pub view_index: usize,
    pub field_index: usize,
    pub value: ValueType,
}

pub(crate) fn register_accessor_boundary(
    boundaries: &mut crate::declare::boundaries::BoundaryNamespace,
    view_identity: &str,
    canonical_member: &str,
    accessor_leaf: StructuralTypeId,
    leaf_value: ValueType,
    kind: TerminalAccessorKind,
) -> BoundaryMachineId {
    let op_name = match kind {
        TerminalAccessorKind::Read => "read",
        TerminalAccessorKind::Take => "take",
        TerminalAccessorKind::Write => "write",
        TerminalAccessorKind::Swap => "swap",
    };
    let access = match kind {
        TerminalAccessorKind::Read => ReferenceAccess::Shared,
        TerminalAccessorKind::Take | TerminalAccessorKind::Write | TerminalAccessorKind::Swap => {
            ReferenceAccess::Mutable
        }
    };
    let has_value_arg = matches!(
        kind,
        TerminalAccessorKind::Write | TerminalAccessorKind::Swap
    );
    let mut parameters = Vec::with_capacity(if has_value_arg { 2 } else { 1 });
    parameters.push(ValueType::record(accessor_leaf));
    if has_value_arg {
        parameters.push(leaf_value);
    }
    let result = (kind != TerminalAccessorKind::Write).then_some(leaf_value);
    let signature = Signature {
        operational: OperationalCeilings {
            suspension: Some(false),
            blocking: Some(false),
            must_suspend: false,
            must_block: false,
            must_crash: false,
        },
        parameters,
        erased: Vec::new(),
        borrowed: vec![Borrowed {
            proof_fields: Vec::new(),
            position: 0,
            access,
            referent: BorrowedReferent::Value,
            regions: Regions::NONE,
            home: None,
        }],
        result,
        membership_requires: Vec::new(),
        membership_ensures: Vec::new(),
        termination_premises: Vec::new(),
        content_ensures: Vec::new(),
        requires: Vec::new(),
        ensures: Vec::new(),
        crashes: CrashCeiling::DeclaredNone,
        reaches: Ceiling::Authored(Vec::new()),
        invokes: Ceiling::Authored(Vec::new()),
        termination: Termination::Promised,
        ranking: None,
    };
    let owner_identity = format!("{view_identity}::{canonical_member}");
    let identity = format!("{owner_identity}::{op_name}");
    boundaries.rows.push(BoundarySource {
        source: SymbolHandle::invalid(),
        kind: BoundaryRequirementKind::Machine,
        owner: SymbolHandle::invalid(),
        signature,
        envelope: crate::publication::reach::SourceEnvelope {
            service_reach: Vec::new(),
            invocations: Vec::new(),
            suspends: false,
            blocks: false,
            termination: TerminalCallableTermination::Terminates {
                premises: Vec::new(),
            },
        },
        completion: BoundaryCompletion::NormalReturn,
        owning_service: None,
        declaration: crate::declare::BoundaryDeclarationSource::empty(),
        accessor: Some(GeneratedAccessorBoundary {
            identity,
            owner_identity,
        }),
        names: crate::MachineNames::default(),
        result_lifetime_inputs: None,
    })
}

pub(crate) mod publication;
use publication::{NativeRunError, build_native_run_placements};
