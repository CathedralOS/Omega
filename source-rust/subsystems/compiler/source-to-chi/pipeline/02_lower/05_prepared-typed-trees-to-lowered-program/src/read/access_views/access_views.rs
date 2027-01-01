// Placed access views anchor: joins an evaluated `LayoutStorage<Schema, Layout>`
// placement with an evaluated `AccessPolicy` domain into a `ReadAccessView`
// record, registers per-field `Accessor` leaf boundary operations (`read`,
// `take`, `write`, `swap`) via `register_accessor_boundary`, and delegates
// patching `StructuralRecordStorage`, `TerminalAccessViewPlan`, and
// `TerminalAccessViewInput` onto `TerminalModule` to `publication`. Each
// generated accessor boundary takes a borrowed `accessor_leaf` at parameter 0
// (shared for `read`, mutable for `take`/`write`/`swap`), an optional
// replacement value for `write`/`swap`, and returns `leaf_value` except on
// `write`.

// Scope boundary: this module does not validate layout geometry or access
// policy rules itself. It consumes an already-`ValidatedPlacement` from
// `access_admission` and publishes the lowered plans and boundary stubs for
// lowering and Stage 06 checking.

use access_admission::ValidatedPlacement;
use language_core::ReferenceAccess;
use semantic_vocabulary::{
    AuthoredFieldStorage, AuthoredRecordStorage, BoundaryCompletion, BoundaryMachineId,
    BoundaryRequirementKind, MachineId, StructuralFieldId, StructuralTypeId,
};
use symbols::SymbolHandle;
use terminal_check_tables::Checked;
use terminal_psi::{
    StructuralAccess, StructuralRecordStorage, StructuralTypeShape, TerminalAccessFieldPlan,
    TerminalAccessViewInput, TerminalAccessViewPlan, TerminalAccessor, TerminalAccessorKind,
    TerminalCallableTermination, TerminalModule,
};

use crate::body::{
    Borrowed, BorrowedReferent, Ceiling, CrashCeiling, DomainInstance, OperationalCeilings,
    Regions, Signature, Termination, ValueType,
};
use crate::declare::boundaries::{BoundarySource, GeneratedAccessorBoundary};
use crate::publication::identity as foreign;

#[derive(Debug, Clone)]
pub(crate) struct ReadAccessViewField {
    pub access_slot: u32,
    pub schema_field_identity: std::sync::Arc<str>,
    pub view_field_id: StructuralFieldId,
    pub view_field_identity: std::sync::Arc<str>,
    pub accessor: StructuralTypeId, // Outer accessor type exposed on the AccessView field.
    pub accessor_leaf: StructuralTypeId, // Inner leaf carrier patched with StructuralRecordStorage::Accessor.
    pub byte_offset: u64,                // Direct byte offset from the AccessView base address.
    pub leaf_byte_size: u64,
    pub operations: Vec<TerminalAccessor>,
}

#[derive(Debug, Clone)]
pub(crate) struct ReadAccessView {
    pub carrier: StructuralTypeId,
    pub schema: StructuralTypeId,
    pub domain: DomainInstance,
    pub policy_identity: std::sync::Arc<str>,
    pub policy_plan_machine_identity: std::sync::Arc<str>,
    pub schema_identity: std::sync::Arc<str>,
    pub view_identity: std::sync::Arc<str>,
    pub placement: ValidatedPlacement,
    pub image_fields: Vec<StructuralFieldId>,
    pub fields: Vec<ReadAccessViewField>,
}

#[derive(Debug, Clone)]
pub(crate) enum ReadAccessLifecycleTarget {
    Resident {
        extent_carrier: StructuralTypeId,
        schema: StructuralTypeId,
    },
}

#[derive(Debug, Clone)]
pub(crate) struct ReadAccessLifecycle {
    pub boundary: BoundaryMachineId,
    pub operation: terminal_psi::TerminalAccessLifecycleOperation,
    pub target: ReadAccessLifecycleTarget,
    pub profile_carrier: StructuralTypeId,
    pub role_types: Vec<u32>,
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
    let has_value_argument = matches!(
        kind,
        TerminalAccessorKind::Write | TerminalAccessorKind::Swap
    );
    let mut parameters = Vec::with_capacity(if has_value_argument { 2 } else { 1 });
    parameters.push(ValueType::record(accessor_leaf));
    if has_value_argument {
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
        parameters: std::sync::Arc::from(parameters),
        erased: std::sync::Arc::from([]),
        borrowed: std::sync::Arc::from([Borrowed {
            proof_fields: std::sync::Arc::from([]),
            position: 0,
            access,
            referent: BorrowedReferent::Value,
            regions: Regions::NONE,
            home: None,
        }]),
        result,
        membership_requires: std::sync::Arc::from([]),
        membership_ensures: std::sync::Arc::from([]),
        termination_premises: std::sync::Arc::from([]),
        content_ensures: std::sync::Arc::from([]),
        requires: std::sync::Arc::from([]),
        ensures: std::sync::Arc::from([]),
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
        service_reach_is_installation_bound: false,
        declaration: crate::declare::BoundaryDeclarationSource::empty(),
        accessor: Some(GeneratedAccessorBoundary {
            identity: std::sync::Arc::from(identity),
            owner_identity: std::sync::Arc::from(owner_identity),
        }),
        result_lifetime_inputs: None,
        returns_stored_element: false,
        execution: None,
    })
}

pub(crate) mod publication;
