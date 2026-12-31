// Token, task, and core synchronization operation classification helpers for linear token flow.

use super::super::*;
use semantic_vocabulary::StructuralTypeId;
use terminal_psi::{StructuralTypeShape, TerminalMachine};

#[inline]
pub(super) fn type_position(
    types: &[terminal_psi::StructuralTypeDeclaration],
    id: StructuralTypeId,
) -> Option<usize> {
    if let Some(slot) = usize::try_from(id.get())
        .ok()
        .and_then(|value| value.checked_sub(1))
        && let Some(declaration) = types.get(slot)
        && declaration.id == id
        && (slot == 0 || types[slot - 1].id < id)
    {
        return Some(slot);
    }
    types
        .binary_search_by_key(&id, |declaration| declaration.id)
        .ok()
}

pub(super) fn location_body(
    body: crate::module_analyses::body_cursor::MachineBodyRef<'_>,
) -> OperationId {
    for block_slot in 0..body.len() {
        if body.block_op_count(block_slot) > 0 {
            return body.op_id_at(block_slot, 0);
        }
    }
    OperationId::new(1).expect("nonzero")
}

pub(super) fn owner(module: &TerminalModule, identity: StructuralTypeId) -> Option<&str> {
    module
        .identities
        .text(module.structural_type(identity)?.declaration_identity)
}

// These identities are issued by collect_toolchain_record_identities for
// admitted bundled Core declarations, independent of the local type spelling.
pub(super) fn token_kinds(module: &TerminalModule, identity: StructuralTypeId) -> &'static [Kind] {
    match owner(module, identity) {
        Some("toolchain::Guard" | "toolchain::ReleaseSeal") => &[Kind::Guard],
        Some("toolchain::Obligation" | "toolchain::Completion" | "toolchain::FulfillmentSeal") => {
            &[Kind::Obligation]
        }
        Some("toolchain::ChannelSender" | "toolchain::CloseSeal") => &[Kind::ChannelSender],
        Some("toolchain::ChannelReceiver" | "toolchain::ReceiverCloseSeal") => {
            &[Kind::ChannelReceiver]
        }
        Some("toolchain::Channel") => &[Kind::ChannelSender, Kind::ChannelReceiver],
        Some("toolchain::Permit" | "toolchain::CapacitySeal") => &[Kind::Permit],
        Some("toolchain::InterruptMaskGuard") => &[Kind::InterruptMaskGuard],
        _ => &[],
    }
}

pub(super) fn kind(module: &TerminalModule, identity: StructuralTypeId) -> Option<Kind> {
    token_kinds(module, identity).first().copied()
}

// A token inside an aggregate still crosses the boundary. Follow borrowed
// descriptors as well as owned fields when deciding whether a call leaks one.
pub(super) fn carries_token(module: &TerminalModule, identity: StructuralTypeId) -> bool {
    let catalog = &module.types.structural_types;
    let mut pending = crate::slot_worklist::SlotWorklist::default();
    if !pending.enqueue_type(catalog, identity) {
        return true;
    }
    while let Some(slot) = pending.pop() {
        let row = &catalog[slot];
        if !token_kinds(module, row.id).is_empty() {
            return true;
        }
        if let StructuralTypeShape::FixedArray { element, .. }
        | StructuralTypeShape::ElementView { element, .. }
        | StructuralTypeShape::Reference {
            referent: element, ..
        } = row.shape
            && !pending.enqueue_type(catalog, element)
        {
            return true;
        }
        for field in row.shape.fields() {
            if let Some(child) = field.field_type.as_structural().or(field.inline_carrier)
                && !pending.enqueue_type(catalog, child)
            {
                return true;
            }
        }
    }
    false
}

// Only the exact bundled implementation can hide its internal park/retry
// loop behind a primitive wait. Wrappers always contribute their own effects.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum CoreOperation {
    Acquire,
    AcquirePermit,
    Wait,
    Receive,
    TryReceive,
    Release,
    ReleasePermit,
    Fulfill,
    Close,
    CloseReceiver,
    Oneshot,
    Channel,
    Send,
    TrySend,
}

pub(super) fn core_operation(
    module: &TerminalModule,
    machine: &TerminalMachine,
) -> Option<CoreOperation> {
    use application_identity::type_identity::{
        encoding::{atom, byte_atom, compound},
        vocabulary::{Label, NameForm, OwnerForm},
    };
    let identity = module
        .identities
        .text(machine.declaration.as_ref()?.machine.identity())?;
    static OPERATIONS: std::sync::LazyLock<Vec<(CoreOperation, String)>> =
        std::sync::LazyLock::new(|| {
            [
                (CoreOperation::Acquire, "acquire"),
                (CoreOperation::AcquirePermit, "acquire_permit"),
                (CoreOperation::Wait, "wait"),
                (CoreOperation::Receive, "receive"),
                (CoreOperation::TryReceive, "try_receive"),
                (CoreOperation::Release, "release"),
                (CoreOperation::ReleasePermit, "release_permit"),
                (CoreOperation::Fulfill, "fulfill"),
                (CoreOperation::Close, "close"),
                (CoreOperation::CloseReceiver, "close_receiver"),
                (CoreOperation::Oneshot, "oneshot"),
                (CoreOperation::Channel, "channel"),
                (CoreOperation::Send, "send"),
                (CoreOperation::TrySend, "try_send"),
            ]
            .into_iter()
            .map(|(operation, name)| {
                let path = format!("concurrency/synchronization.omg::{name}");
                (
                    operation,
                    compound(
                        NameForm::Nominal,
                        [
                            byte_atom(
                                OwnerForm::ToolchainSource,
                                &language_core::bundled_files::core_revision::SYNCHRONIZATION,
                            ),
                            atom(Label::Path, &path),
                        ],
                    ),
                )
            })
            .collect()
        });
    OPERATIONS
        .iter()
        .find_map(|(operation, owner)| (owner == identity).then_some(*operation))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum TaskBoundary {
    Start,
    TryStart,
    Finish,
    RequestCancel,
}

pub(super) fn task_core_nominal(path: &str) -> String {
    use application_identity::type_identity::{
        encoding::{atom, byte_atom, compound},
        vocabulary::{Label, NameForm, OwnerForm},
    };
    compound(
        NameForm::Nominal,
        [
            byte_atom(
                OwnerForm::ToolchainSource,
                &language_core::bundled_files::core_revision::TASK,
            ),
            atom(Label::Path, path),
        ],
    )
}

pub(super) fn is_task_type(module: &TerminalModule, identity: StructuralTypeId) -> bool {
    static TASK_TYPE: std::sync::LazyLock<String> =
        std::sync::LazyLock::new(|| task_core_nominal("concurrency/task.omg::Task"));
    owner(module, identity) == Some(TASK_TYPE.as_str())
}

pub(super) fn task_boundary(
    module: &TerminalModule,
    boundary: &terminal_psi::BoundaryMachineDeclaration,
) -> Option<TaskBoundary> {
    static OWNERS: std::sync::LazyLock<(String, String)> = std::sync::LazyLock::new(|| {
        (
            task_core_nominal("TaskRuntime"),
            task_core_nominal("TaskLifecycle"),
        )
    });
    let service_id = boundary.owning_service?;
    let service = module.service(service_id)?;
    let schema = module
        .interfaces
        .service_schemas
        .iter()
        .find(|schema| schema.application == service.identity)?;
    let declaration = module.identities.text(schema.declaration)?;
    let identity = module.identities.text(boundary.identity)?;
    if declaration == OWNERS.0 {
        if identity == "TaskRuntime::start" || identity.starts_with("TaskRuntime::start#") {
            Some(TaskBoundary::Start)
        } else if identity == "TaskRuntime::try_start"
            || identity.starts_with("TaskRuntime::try_start#")
        {
            Some(TaskBoundary::TryStart)
        } else {
            None
        }
    } else if declaration == OWNERS.1 {
        if identity == "TaskLifecycle::finish" || identity.starts_with("TaskLifecycle::finish#") {
            Some(TaskBoundary::Finish)
        } else if identity == "TaskLifecycle::request_cancel"
            || identity.starts_with("TaskLifecycle::request_cancel#")
        {
            Some(TaskBoundary::RequestCancel)
        } else {
            None
        }
    } else {
        None
    }
}

pub(super) fn task_worker(
    module: &TerminalModule,
    boundary: &terminal_psi::BoundaryMachineDeclaration,
) -> Option<MachineId> {
    let declaration = boundary.declaration.as_ref()?;
    declaration.method_arguments.iter().find_map(|argument| {
        if !matches!(argument, terminal_psi::ClosedReachArgument::Machine { .. }) {
            return None;
        }
        module
            .machines
            .iter()
            .find(|body| argument.checked_body(module, body.id).is_some())
            .map(|body| body.id)
    })
}

pub(super) fn start_outcome_task_path(
    module: &TerminalModule,
    type_id: StructuralTypeId,
) -> Option<(
    semantic_vocabulary::StructuralCaseId,
    semantic_vocabulary::StructuralFieldId,
)> {
    let StructuralTypeShape::Sum { cases } = &module.structural_type(type_id)?.shape else {
        return None;
    };
    cases.iter().find_map(|case| {
        let name = module.identities.text(case.identity)?;
        if name != "Started" && !name.ends_with("::Started") {
            return None;
        }
        let [field] = case.fields.as_slice() else {
            return None;
        };
        Some((case.id, field.id))
    })
}

pub(super) fn root(index: usize) -> PlacePath {
    PlacePath {
        root: Some(index),
        path: Vec::new(),
    }
}

pub(super) fn kind_rank(kind: Kind) -> u8 {
    match kind {
        Kind::Guard => 0,
        Kind::Obligation => 1,
        Kind::ChannelSender => 2,
        Kind::ChannelReceiver => 3,
        Kind::Permit => 4,
        Kind::InterruptMaskGuard => 5,
        Kind::TaskCompletion => 6,
        Kind::WorkerCapacity => 7,
    }
}
