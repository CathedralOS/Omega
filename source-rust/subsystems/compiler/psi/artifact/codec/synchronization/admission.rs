// Publication, cohort, preparation, policy, inventory, and registration admission over synchronization rows.

use super::interrupts;
use super::transfers;
use super::visit::{operation, visit_inventory};
use super::{
    SynchronizationRow, local_provider_choice, open_service_contract, reviewed, reviewed_boundary,
    reviewed_for_publication,
};
use semantic_vocabulary::BoundaryMachineId;
use terminal_psi::{OperationKind, TargetMachineCallable, TerminalModule, Terminator};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Admission {
    Native,
    Publication,
    Cohort,
    Preparation,
}

pub(super) fn first_unreviewed_hardware_row(
    module: &TerminalModule,
    root: Option<TargetMachineCallable>,
    admission: Admission,
) -> Option<(u64, u8)> {
    let inventory = HardwareInventory::inspect(module, admission);
    let review = inventory.review(module, root, admission);
    first_rejection(module, root, false, move |machine, row| {
        if row == SynchronizationRow::Other(0) {
            return None;
        }
        review(machine, row)
    })
}

pub(super) struct HardwareInventory {
    pub(super) interrupts: bool,
    pub(super) callbacks: bool,
}

impl HardwareInventory {
    pub(super) fn inspect(module: &TerminalModule, admission: Admission) -> Self {
        let interrupts = interrupts::reviewed(module);
        let callbacks = admission != Admission::Publication
            && module
                .interfaces
                .installed_interrupt_registrations
                .is_empty()
            && (!module.interfaces.callback_applications.is_empty() || has_registrar(module))
            && review_registrations(module).is_ok();
        Self {
            interrupts,
            callbacks,
        }
    }

    fn review(
        &self,
        module: &TerminalModule,
        root: Option<TargetMachineCallable>,
        admission: Admission,
    ) -> impl Fn(Option<&terminal_psi::TerminalMachine>, SynchronizationRow) -> Option<(u64, u8)>
    {
        let Self {
            interrupts,
            callbacks,
        } = *self;
        let portable = std::cell::LazyCell::new(move || {
            admission != Admission::Native && transfers::portable_provider_calls(module)
        });
        let dormant_crossings = std::cell::LazyCell::new(move || {
            admission == Admission::Native
                && transfers::dormant_portable_provider_calls(module, root)
        });
        review_rows(
            module,
            root,
            move |row| {
                if let SynchronizationRow::BoundaryCall(id) = row {
                    local_provider_choice(module, id, admission, interrupts)
                        || (admission != Admission::Native && open_service_contract(module, id))
                        || (module.activation_operation(id).is_some() && *portable)
                } else {
                    reviewed_for_publication(row)
                        || (matches!(row, SynchronizationRow::Other(121 | 122)) && *portable)
                        || (row == SynchronizationRow::Other(121) && *dormant_crossings)
                }
            },
            interrupts,
            CallbackReview::Inventory(callbacks),
            matches!(admission, Admission::Native | Admission::Preparation),
        )
    }
}

pub(super) enum CallbackReview {
    Inventory(bool),
    SerialEntry,
}

pub(super) fn first_unreviewed_with(
    module: &TerminalModule,
    root: Option<TargetMachineCallable>,
    admit_row: impl Fn(SynchronizationRow) -> bool,
    pending_provider: impl Fn(BoundaryMachineId) -> bool,
    interrupts: bool,
    callbacks: CallbackReview,
    checked_fences: bool,
) -> Option<(u64, u8)> {
    let serial = matches!(callbacks, CallbackReview::SerialEntry);
    let review = review_rows(
        module,
        root,
        move |row| {
            if let SynchronizationRow::BoundaryCall(id) = row {
                pending_provider(id)
            } else {
                admit_row(row)
            }
        },
        interrupts,
        callbacks,
        checked_fences,
    );
    first_rejection(module, root, serial, review)
}

pub(super) fn first_rejection(
    module: &TerminalModule,
    root: Option<TargetMachineCallable>,
    serial: bool,
    review: impl Fn(Option<&terminal_psi::TerminalMachine>, SynchronizationRow) -> Option<(u64, u8)>,
) -> Option<(u64, u8)> {
    let mut rejected = None;
    visit_inventory(module, root, serial, |machine, row| {
        rejected = rejected.or_else(|| review(machine, row));
    });
    rejected
}

pub(super) fn review_rows(
    module: &TerminalModule,
    root: Option<TargetMachineCallable>,
    admit_row: impl Fn(SynchronizationRow) -> bool,
    interrupts: bool,
    callbacks: CallbackReview,
    checked_fences: bool,
) -> impl Fn(Option<&terminal_psi::TerminalMachine>, SynchronizationRow) -> Option<(u64, u8)> {
    let caller = std::cell::LazyCell::new(
        move || matches!(root, Some(TargetMachineCallable::Machine(id)) if module.caller_owned_transfers(id)),
    );
    move |machine, row| {
        let accepted = match row {
            SynchronizationRow::ProcessExit(id) => reviewed_boundary(module, id, false),
            SynchronizationRow::BoundaryCall(id) => {
                reviewed_boundary(module, id, interrupts)
                    || admit_row(row)
                    || (module.activation_operation(id).is_some() && *caller)
            }
            SynchronizationRow::Other(152)
                if interrupts || matches!(callbacks, CallbackReview::Inventory(true)) =>
            {
                true
            }
            SynchronizationRow::Other(153) if interrupts => true,
            // A fence has no resident access event. Require the enclosing
            // checked callable and its matching operational envelope. Raw
            // bodies with an inserted fence remain outside this profile.
            SynchronizationRow::Fence(_) => {
                checked_fences
                    && machine.is_some_and(|body| {
                        body.declaration.as_ref().is_some_and(|declaration| {
                            declaration.contract != [0; 32]
                                && module
                                    .identities
                                    .text(declaration.semantic_declaration)
                                    .is_some_and(|name| !name.is_empty())
                                && module
                                    .execution
                                    .callables
                                    .machine_envelope(body.id)
                                    .is_some_and(|envelope| {
                                        envelope.blocks == declaration.published_may_block
                                            && envelope.suspends
                                                == declaration.published_may_suspend
                                            && envelope.service_reach
                                                == body.published_service_ceiling
                                    })
                        })
                    })
            }
            SynchronizationRow::Other(_)
            | SynchronizationRow::AddressBorrow
            | SynchronizationRow::MutabilityUpgrade
            | SynchronizationRow::MayBlock
            | SynchronizationRow::CallerTransfer
            | SynchronizationRow::Atomic(_)
            | SynchronizationRow::CatalogCall => admit_row(row),
        };
        (!accepted).then(|| (machine.map_or(0, |body| body.id.get()), row.tag()))
    }
}

/// A reentrant service may execute in Psi only when the entire synchronous
/// surface closes over selected local bodies across every target in the module.
/// The installation must still match one of the returned target-selected
/// machines before it can issue a provider fact.
pub fn checked_synchronous_providers(
    module: &TerminalModule,
    boundary: BoundaryMachineId,
) -> Option<Vec<semantic_vocabulary::MachineId>> {
    let declaration = module.boundary_machine(boundary)?;
    if declaration.published_synchronous_entries.is_empty()
        || !local_provider_choice(module, boundary, Admission::Native, false)
    {
        return None;
    }
    let bodies = terminal_semantics::descriptor_results::selected_checked_provider_bodies(
        module,
        declaration,
    )?;
    (!bodies.is_empty()).then_some(bodies)
}

/// Single-target convenience wrapper around [`checked_synchronous_providers`].
pub fn checked_synchronous_provider(
    module: &TerminalModule,
    boundary: BoundaryMachineId,
) -> Option<semantic_vocabulary::MachineId> {
    let bodies = checked_synchronous_providers(module, boundary)?;
    (bodies.len() == 1).then(|| bodies[0])
}

/// Check every body before Psi execution. The caller selects the actual root.
/// Typed boundary calls and completion sites still require separate
/// installation and provider checks.
pub fn first_unreviewed_row(
    module: &TerminalModule,
    root: Option<TargetMachineCallable>,
) -> Option<(u64, u8)> {
    // A dormant address borrow is legal in a shared image. Capability
    // admission rejects any reached raw address operation before entry.
    let dormant_crossings =
        std::cell::LazyCell::new(|| transfers::dormant_portable_provider_calls(module, root));
    first_unreviewed_with(
        module,
        root,
        |row| {
            reviewed(row)
                || row == SynchronizationRow::AddressBorrow
                || (row == SynchronizationRow::Other(121) && *dormant_crossings)
        },
        |boundary| checked_synchronous_providers(module, boundary).is_some(),
        false,
        CallbackReview::SerialEntry,
        true,
    )
}

/// Check every body before native lowering. Checked hardware assembly,
/// asynchronous native callbacks, and static interrupt scopes still need
/// target and provider admission. The interpreter refuses all three through
/// [`first_unreviewed_row`].
pub fn first_unreviewed_publication_row(
    module: &TerminalModule,
    root: Option<TargetMachineCallable>,
) -> Option<(u64, u8)> {
    first_unreviewed_hardware_row(module, root, Admission::Native)
}

/// Reject unsupported executable content before writing any Psi bytes.
/// Cohorts and components may have no default entry. A representative
/// machine checks membership only. All bodies are scanned, and the host
/// must independently admit the actual root and its provider installation.
pub fn admit_psi_publication(module: &TerminalModule) -> Result<(), String> {
    admit_program(module, Admission::Publication)
}

/// A registered test cohort can contain checked registrars outside a test's
/// closure. Each installed root must independently prove them dormant.
pub fn admit_psi_cohort(module: &TerminalModule) -> Result<(), String> {
    admit_program(module, Admission::Cohort)
}

/// Check a compiler-produced in-memory program before host selection.
/// Checked local fences and asynchronous native callback registrations are
/// admitted for native preparation. Saving a portable image still requires
/// the stricter publication profile.
pub fn admit_psi_preparation(module: &TerminalModule) -> Result<(), String> {
    admit_program(module, Admission::Preparation)
}

fn admit_program(module: &TerminalModule, admission: Admission) -> Result<(), String> {
    let root = preparation_root(module);
    let rejection = first_unreviewed_hardware_row(module, root, admission);
    admission_result(rejection, registration_failure(module, rejection))
}

pub(super) fn preparation_root(module: &TerminalModule) -> Option<TargetMachineCallable> {
    module.entry.or_else(|| {
        module
            .machines
            .first()
            .map(|body| TargetMachineCallable::Machine(body.id))
    })
}

// Tag 152 also covers ordinary callback inventories. Attach a reason only
// when the installed-interrupt validator can identify a specific violation.
pub(super) fn registration_failure(
    module: &TerminalModule,
    rejection: Option<(u64, u8)>,
) -> Option<&'static str> {
    if matches!(rejection, Some((_, 152 | 153)))
        && let Err(crate::CodecError::MalformedStructuralFoundation(reason)) =
            terminal_wire::sealing::validate_installed_interrupts(module)
    {
        return Some(reason);
    }
    None
}

pub(super) fn admission_result(
    rejection: Option<(u64, u8)>,
    detail: Option<&str>,
) -> Result<(), String> {
    if let Some((machine, tag)) = rejection {
        let mut message =
            format!("Psi synchronization admission refused machine {machine}, tag {tag}");
        if matches!(tag, 152 | 153)
            && let Some(reason) = detail
        {
            message.push_str(": ");
            message.push_str(reason);
        }
        return Err(message);
    }
    Ok(())
}

/// A calling policy computes an ABI plan during package review. It is
/// separate from the callbacks described by the plan. Check the entire
/// inventory first, then close all policy entries under direct calls.
/// The only admissible transfers are internal block edges and direct calls.
pub(crate) fn package_policies(
    module: &TerminalModule,
) -> Result<Vec<semantic_vocabulary::MachineId>, String> {
    review_inventory(module)?;
    // An entryless inventory can contain pending provider or raw-access
    // declarations even without callback registrations. A policy needs
    // separate review exactly when ordinary publication cannot cover it.
    let root = module
        .machines
        .first()
        .map(|machine| TargetMachineCallable::Machine(machine.id));
    if module.interfaces.calling_policy_requests.is_empty()
        || first_unreviewed_hardware_row(module, root, Admission::Publication).is_none()
    {
        return Ok(Vec::new());
    }
    let mut roots: Vec<_> = declared_policies(module).collect();
    roots.sort_unstable();
    roots.dedup();
    review_policy_bodies(module, &roots)?;
    Ok(roots)
}

pub(super) fn declared_policies(
    module: &TerminalModule,
) -> impl Iterator<Item = semantic_vocabulary::MachineId> + '_ {
    module
        .interfaces
        .calling_policy_requests
        .iter()
        .flat_map(|request| request.instances.iter().flatten())
        .filter_map(|instance| match instance.policy {
            Ok(TargetMachineCallable::Machine(id)) if instance.policy_declaration.is_ok() => {
                Some(id)
            }
            _ => None,
        })
}

// A program may still have local provider choices when the compiler
// computes an ABI plan. No such choice is available to the policy itself.
pub(crate) fn admits_published_policy_entry(
    module: &TerminalModule,
    entry: semantic_vocabulary::MachineId,
) -> bool {
    module.entry.is_some()
        && declared_policies(module).any(|id| id == entry)
        && review_policy_bodies(module, &[entry]).is_ok()
}

fn review_policy_bodies(
    module: &TerminalModule,
    roots: &[semantic_vocabulary::MachineId],
) -> Result<(), String> {
    let mut seen = vec![false; module.machines.len()];
    let mut pending = roots.to_vec();
    while let Some(id) = pending.pop() {
        // Index the actual roster, even when machine IDs are sparse.
        let index = module
            .machines
            .binary_search_by_key(&id, |machine| machine.id)
            .map_err(|_| "missing policy callee")?;
        if std::mem::replace(&mut seen[index], true) {
            continue;
        }
        let machine = &module.machines[index];
        if machine.blocks.is_empty()
            || machine.published_may_block
            || machine.published_may_suspend
            || machine.declared_must_block
            || machine.declared_must_suspend
            || module
                .interfaces
                .callback_applications
                .iter()
                .any(|application| {
                    application.registrar_machine == id
                        || machine.declaration.as_ref() == Some(&application.body)
                })
        {
            return Err(format!("unsafe package policy machine {}", id.get()));
        }
        for block in &machine.blocks {
            if block.assembly_exit.is_some()
                || !matches!(
                    block.terminator,
                    Terminator::Jump { .. }
                        | Terminator::Conditional { .. }
                        | Terminator::StructuralCase { .. }
                        | Terminator::Return { .. }
                        | Terminator::ReturnUnit { .. }
                        | Terminator::ReturnStructural { .. }
                        | Terminator::Crash { .. }
                        | Terminator::EliminateEmpty { .. }
                )
                || block.terminator.cleanup_rosters().any(|(_, actions)| {
                    actions
                        .iter()
                        .any(|action| action.invoked_machine().is_some())
                })
            {
                return Err(format!(
                    "unsupported package policy exit in machine {}",
                    id.get()
                ));
            }
            for instruction in &block.operations {
                if instruction.suspension_crossing.is_some() || !policy_operation(&instruction.kind)
                {
                    return Err(format!(
                        "unsupported package policy operation in machine {}",
                        id.get()
                    ));
                }
                if let Some(callee) = instruction.kind.direct_callee() {
                    pending.push(callee);
                }
            }
        }
    }
    Ok(())
}

// A positive list keeps new opcodes out of the policy evaluator even
// when they have been reviewed for other kinds of Psi execution.
fn policy_operation(kind: &OperationKind) -> bool {
    use OperationKind::*;
    operation(kind) == SynchronizationRow::Other(0)
        && matches!(
            kind,
            BooleanConstant { .. }
                | BooleanEqual { .. }
                | BooleanNot { .. }
                | Call { .. }
                | CallUnit { .. }
                | CallStructuralScalar { .. }
                | CallStructural { .. }
                | CallStructuralWithScalarArguments { .. }
                | EstablishByteSequenceLiteral { .. }
                | EstablishPrimitiveLocal { .. }
                | EstablishRecord { .. }
                | EstablishReference { .. }
                | EstablishScalarCase { .. }
                | EstablishStructuralCase { .. }
                | EstablishStructuralLocal { .. }
                | EstablishZeroedStructural { .. }
                | ExactIntegerAdd { .. }
                | ExactIntegerDivide { .. }
                | ExactIntegerMultiply { .. }
                | ExactIntegerRemainder { .. }
                | ExactIntegerSubtract { .. }
                | IntegerConstant { .. }
                | IntegerEqual { .. }
                | IntegerLessOrEqual { .. }
                | IntegerLessThan { .. }
                | MoveStructuralValue { .. }
                | PrimitiveScalarRead { .. }
                | ReleaseReference { .. }
                | StoreStructuralField { .. }
                | StructuralCaseMembership { .. }
                | StructuralLeafCopy { .. }
                | StructuralScalarFieldStore { .. }
                | WriteOnlyPrimitiveStore { .. }
        )
}

pub(crate) fn review_inventory(module: &TerminalModule) -> Result<(), String> {
    if module.entry.is_some() {
        return Err("package review requires an entryless declaration inventory".into());
    }
    review_registrations(module)
        .map_err(|reason| format!("Psi package callback review refused tag 152: {reason}"))?;
    let root = module
        .machines
        .first()
        .map(|machine| TargetMachineCallable::Machine(machine.id));
    // Inventories cannot install a provider or supply an activation demand.
    // Check each fence against the same callable envelope as native preparation.
    // A suspending service additionally needs a nonempty, recomputed bijection
    // between the provider crossings, plans and sites.
    let has_fence = module.machines.iter().any(|body| {
        body.operations()
            .any(|instruction| matches!(instruction.kind, OperationKind::AtomicFence { .. }))
    });
    let prepared = std::cell::LazyCell::new(|| {
        !module.machines.is_empty()
            && module.execution.task_activation_demands.is_empty()
            && admit_psi_preparation(module).is_ok()
    });
    let provider_crossings = std::cell::LazyCell::new(|| {
        module.execution.suspension_call_plan_count > 0
            && *prepared
            && transfers::portable_provider_calls(module)
    });
    let inventory_row = |row| {
        // BorrowAt is a declaration of raw access here. Its body cannot
        // run under this decision. Only the global callback row above
        // has been accounted for by the registration check.
        // An entryless declaration-only package (for example only traits,
        // data declarations, or generic templates) has no concrete machines;
        // `visit_at` emits `Other(255)` only for the absent entry while still
        // checking every global obligation (121, 122, 152, 153).
        // Likewise, an entryless library package may invoke a caller-supplied
        // callable parameter (`CallMachine`) without constructing a local
        // descriptor itself; admit `Other(111)` only when `descriptors` is
        // empty (non-empty catalogs with foreign machine IDs still fail closed,
        // and executable publication still requires local descriptors).
        reviewed_for_publication(row)
            || (row == SynchronizationRow::Other(121) && *provider_crossings)
            || matches!(row, SynchronizationRow::Other(77 | 152))
            || (module.machines.is_empty() && row == SynchronizationRow::Other(255))
            || (module.execution.callables.descriptors.is_empty()
                && row == SynchronizationRow::Other(111))
    };
    let pending = |id| {
        // Inventory all declared synchronous service edges. No provider
        // has been chosen yet, so installation must settle them afresh.
        module.boundary_machine(id).is_some_and(|decl| {
            matches!(
                decl.declaration
                    .as_ref()
                    .map(|callable| &callable.execution),
                Some(terminal_psi::CheckedBoundaryExecution::Provider)
            ) && !decl.published_synchronous_entries.is_empty()
                && decl
                    .published_synchronous_entries
                    .iter()
                    .all(|&id| module.service(id).is_some())
        })
    };
    if let Some((machine, tag)) = first_unreviewed_with(
        module,
        root,
        inventory_row,
        pending,
        false,
        CallbackReview::Inventory(false),
        has_fence && *prepared,
    ) {
        return Err(format!(
            "Psi package review refused machine {machine}, tag {tag}"
        ));
    }
    Ok(())
}

pub(super) fn has_callbacks(abi: &terminal_psi::CallingAbiDeclaration) -> bool {
    abi.formals.iter().any(|formal| formal.callback.is_some())
        || abi
            .storage
            .as_ref()
            .is_ok_and(|storage| !storage.telescope.binders.is_empty())
}

// A caller cannot erase the global obligation by dropping application
// rows. Only an actual call to the declaration instantiates a registrar.
pub(super) fn has_registrar(module: &TerminalModule) -> bool {
    module
        .interfaces
        .calling_abi_signatures
        .iter()
        .any(has_callbacks)
        && module.machines.iter().any(|machine| {
            machine.operations().any(|instruction| {
                matches!(instruction.kind, OperationKind::BoundaryCall {boundary, ..}
                if module.boundary_calling_abi(boundary).is_ok_and(has_callbacks))
            })
        })
}

pub(super) fn review_registrations(module: &TerminalModule) -> Result<(), &'static str> {
    // Derive sites from the calls, independently of the application list.
    // Matching each binder against a sorted flat table checks both directions,
    // even for an empty list, without BTreeMap node allocations.
    let mut applications: Vec<_> = module
        .interfaces
        .callback_applications
        .iter()
        .map(|app| {
            (
                (
                    app.registrar_machine,
                    app.registrar,
                    app.static_machine_ordinal,
                ),
                app,
            )
        })
        .collect();
    applications.sort_unstable_by_key(|(slot, _)| *slot);
    if applications.windows(2).any(|pair| pair[0].0 == pair[1].0) {
        return Err("duplicate callback registration");
    }
    let mut matched = vec![false; applications.len()];
    let mut remaining = applications.len();
    for machine in &module.machines {
        for instruction in machine.operations() {
            let OperationKind::BoundaryCall { boundary, .. } = instruction.kind else {
                continue;
            };
            let Ok(abi) = module.boundary_calling_abi(boundary) else {
                continue;
            };
            let Ok(storage) = &abi.storage else {
                if abi.formals.iter().any(|formal| formal.callback.is_some()) {
                    return Err("unresolved callback storage");
                }
                continue;
            };
            for binder in &storage.telescope.binders {
                if binder.invokes_synchronously {
                    return Err("synchronous callback");
                }
                let slot = (machine.id, instruction.id, binder.static_machine_ordinal);
                let Ok(app_index) = applications.binary_search_by_key(&slot, |(key, _)| *key)
                else {
                    return Err("missing callback registration");
                };
                if matched[app_index] {
                    return Err("missing callback registration");
                }
                matched[app_index] = true;
                remaining -= 1;
                let app = applications[app_index].1;
                let inbound = app
                    .boundary
                    .and_then(|id| module.boundary_machine(id))
                    .ok_or("missing inbound boundary")?;
                let callable = inbound
                    .declaration
                    .as_ref()
                    .ok_or("missing inbound declaration")?;
                if !app.entry_admitted
                    || app.requirement.is_empty()
                    || module.identities.text(binder.requirement_identity)
                        != Some(app.requirement.as_ref())
                    || module.identities.text(inbound.identity) != Some(app.requirement.as_ref())
                    || callable.source.contract != app.published_contract
                    || app.published_contract == [0; 32]
                {
                    return Err("callback requirement or contract differs");
                }
                let inbound_abi = module
                    .boundary_calling_abi(inbound.id)
                    .map_err(|_| "missing inbound calling application")?;
                if app.calling_owner_application.is_empty()
                    || module.identities.text(inbound_abi.declaring_application)
                        != Some(app.calling_owner_application.as_ref())
                {
                    return Err("callback owner differs");
                }
                let mut bodies = module
                    .machines
                    .iter()
                    .filter(|candidate| candidate.declaration.as_ref() == Some(&app.body));
                let (Some(body), None) = (bodies.next(), bodies.next()) else {
                    return Err("missing or ambiguous checked callback body");
                };
                if app.body.contract == [0; 32]
                    || !module
                        .interfaces
                        .provider_candidates
                        .iter()
                        .any(|provider| {
                            provider.boundary == inbound.id && provider.candidate == body.id
                        })
                {
                    return Err("callback body lacks an exact provider candidate");
                }
            }
        }
    }
    if remaining != 0 {
        return Err("callback lacks a registrar binder");
    }
    Ok(())
}

/// Formation has no synchronization event. Require the exact unsafe reach
/// before separating a borrow from an unreviewed raw tag. Build grants and
/// host capability checks remain independent.
pub(super) fn borrow_reach_matches(
    module: &TerminalModule,
    machine: &terminal_psi::TerminalMachine,
    operation: &terminal_psi::Operation,
) -> bool {
    let Some(envelope) = module.execution.callables.machine_envelope(machine.id) else {
        return false;
    };
    envelope.service_reach == machine.published_service_ceiling
        && terminal_semantics::storage::native_borrows::required_services(module, operation)
            .is_ok_and(|services| {
                !services.is_empty()
                    && services
                        .iter()
                        .all(|service| envelope.service_reach.contains(service))
            })
}
