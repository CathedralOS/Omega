// Nominal cleanup validation and decomposition authority for owned structural
// carriers. We authenticate three properties:
// 1. Selection integrity (`validate_selections` / `validate_owned_cleanup_target`):
//    every `nominal_cleanup` hook belongs to a non-copyable, code-requiring
//    carrier with a valid package identity and targets a unit-returning machine
//    taking that exact carrier as its single owned parameter.
// 2. Finite normal completion (`validate_normal_returns`): DFS over the
//    reachable cleanup call graph verifies that no cleanup path blocks,
//    suspends, crashes, calls a boundary callable, enters an unranked control
//    cycle, or recurses without a finite termination proof.
// 3. Decomposition authority (`decomposition_authorized` / `decomposition`):
//    only the carrier's selected cleanup machine or a machine declared in the
//    carrier's own package (following the template package for generic
//    specializations) may take the wrapper apart.

// Scope boundary: this module proves static selection, termination, and
// package-ownership authority only. Callers must separately prove live
// whole-value custody, absence of active loans, and independent claims before
// committing a decomposition.

use terminal_psi::{StructuralTypeDeclaration, TerminalMachine, TerminalMachineResult};

enum MachineIndex<'a> {
    Sorted(&'a [TerminalMachine]),
    Indexed(Vec<(semantic_vocabulary::MachineId, usize)>),
}

impl<'a> MachineIndex<'a> {
    fn new(
        machines: &'a [TerminalMachine],
        duplicate_error: &'static str,
    ) -> Result<Self, &'static str> {
        if machines.windows(2).all(|pair| pair[0].id < pair[1].id) {
            return Ok(Self::Sorted(machines));
        }
        let mut positions: Vec<_> = machines
            .iter()
            .enumerate()
            .map(|(slot, machine)| (machine.id, slot))
            .collect();
        positions.sort_unstable_by_key(|&(id, _)| id);
        if positions.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err(duplicate_error);
        }
        Ok(Self::Indexed(positions))
    }

    fn slot(&self, id: semantic_vocabulary::MachineId) -> Option<usize> {
        match self {
            Self::Sorted(machines) => find_machine_by_id(machines, id, |machine| machine.id),
            Self::Indexed(positions) => {
                find_machine_by_id(positions, id, |&(machine_id, _)| machine_id)
                    .map(|idx| positions[idx].1)
            }
        }
    }
}

fn find_machine_by_id<T>(
    sorted: &[T],
    target: semantic_vocabulary::MachineId,
    key: impl Fn(&T) -> semantic_vocabulary::MachineId,
) -> Option<usize> {
    let first = key(sorted.first()?);
    if target <= first {
        return (target == first).then_some(0);
    }
    let last_index = sorted.len() - 1;
    let last = key(&sorted[last_index]);
    if target >= last {
        return (target == last).then_some(last_index);
    }
    if last_index <= 1 {
        return None;
    }
    // Probe dense 1-based (`target - 1`) and dense-offset (`target - first`)
    // positions in O(1) before falling back to binary search on sparse slices.
    if let Some(slot) = target
        .get()
        .checked_sub(1)
        .and_then(|slot| usize::try_from(slot).ok())
        && sorted
            .get(slot)
            .is_some_and(|candidate| key(candidate) == target)
    {
        return Some(slot);
    }
    if let Some(offset) = target
        .get()
        .checked_sub(first.get())
        .and_then(|slot| usize::try_from(slot).ok())
        && sorted
            .get(offset)
            .is_some_and(|candidate| key(candidate) == target)
    {
        return Some(offset);
    }
    sorted[1..last_index]
        .binary_search_by_key(&target, key)
        .ok()
        .map(|slot| 1 + slot)
}

/// Authenticate declaration selections once before replaying operations.
/// A claimed hook cannot make copyable or no-code storage acquire a new
/// disposition, and an absent identity supplies no declaration evidence.
pub fn validate_selections(module: &terminal_psi::TerminalModule) -> Result<(), &'static str> {
    let machines = MachineIndex::new(
        &module.machines,
        "nominal cleanup has duplicate machine identities",
    )?;
    for declaration in &module.types.structural_types {
        let Some(selection) = &declaration.nominal_cleanup else {
            continue;
        };
        if selection.declaration.identity() != declaration.identity
            || declaration.is_copyable()
            || declaration.no_code_affine_cleanup
            || module
                .identities
                .text(selection.declaration.identity())
                .is_none_or(str::is_empty)
        {
            return Err("nominal cleanup lost its exact carrier declaration or disposition");
        }
        crate::closed_conformances::identity_package(
            &module.identities,
            selection.declaration.identity(),
        )?;
        let target_slot = machines
            .slot(selection.cleanup_machine)
            .ok_or("selected owned cleanup target is absent")?;
        validate_owned_target(declaration, &module.machines[target_slot])?;
    }
    Ok(())
}

/// Automatic cleanup must finish normally on every path. Check the
/// actual closed bodies without publishing a stronger contract; calls
/// through a requirement still need its public termination promise.
pub fn validate_normal_returns(module: &terminal_psi::TerminalModule) -> Result<(), &'static str> {
    use terminal_psi::Terminator;
    let positions = MachineIndex::new(
        &module.machines,
        "cleanup completion has duplicate machine identities",
    )?;
    let mut selections = module
        .types
        .structural_types
        .iter()
        .filter_map(|ty| ty.nominal_cleanup.as_ref())
        .peekable();
    if selections.peek().is_none() {
        return Ok(());
    }
    let mut visited = vec![0u8; module.machines.len()];
    let mut pending = Vec::new();
    let mut callees = Vec::new();
    for selection in selections {
        let first = positions
            .slot(selection.cleanup_machine)
            .ok_or("cleanup completion target is absent")?;
        pending.clear();
        pending.push((first, false));
        while let Some((slot, returning)) = pending.pop() {
            if returning {
                visited[slot] = 2;
                continue;
            }
            match visited[slot] {
                2 => continue,
                1 => return Err("recursive generated cleanup has no finite completion proof"),
                _ => {}
            }
            let machine = &module.machines[slot];
            let safe_header = |header: &terminal_psi::MachineContract| {
                if header.published_may_block
                    || header.published_may_suspend
                    || !header.crash_routes.is_empty()
                {
                    return Err("automatic cleanup permits waiting or abnormal completion");
                }
                if !header.published_service_ceiling.is_empty()
                    || !header.published_synchronous_entries.is_empty()
                {
                    return Err(
                        "automatic cleanup with service or callback authority is not served",
                    );
                }
                Ok(())
            };
            safe_header(&machine.contract)?;
            if machine.blocks.is_empty() {
                return Err("automatic cleanup has no executable completion body");
            }
            let cycles = crate::control_graph::control_cycle_members(machine)
                .map_err(|_| "cleanup completion has an invalid control graph")?;
            if !cycles.is_empty() && machine.ranked_scc.is_none() {
                return Err("automatic cleanup has an unranked control cycle");
            }
            callees.clear();
            for block in &machine.blocks {
                if matches!(
                    block.terminator,
                    Terminator::Crash { .. }
                        | Terminator::ExternalCompletion { .. }
                        | Terminator::InvokeNoNormal { .. }
                        | Terminator::EliminateEmpty { .. }
                ) {
                    return Err("automatic cleanup has no proven normal completion on every path");
                }
                for invocation in block.module_invocations() {
                    let inputs = invocation.inputs;
                    let callee = inputs.callee;
                    if let Some(required) = inputs.required_contract {
                        let header = module
                            .declaration_contract(required)
                            .filter(|header| {
                                header
                                    .selected_application
                                    .as_ref()
                                    .is_some_and(|selected| selected.realization == callee)
                            })
                            .ok_or("cleanup call lost its required public contract")?;
                        safe_header(header)?;
                        if header.termination != semantic_vocabulary::Termination::Terminates {
                            return Err("cleanup call's required contract promises no termination");
                        }
                    }
                    callees.push(
                        positions
                            .slot(callee)
                            .ok_or("cleanup callee body is absent")?,
                    );
                }
                for operation in &block.operations {
                    match &operation.kind {
                        terminal_psi::OperationKind::BoundaryCall { .. } => {
                            return Err(
                                "automatic cleanup through a boundary callable is not served",
                            );
                        }
                        terminal_psi::OperationKind::CallMachine { contract, .. } => {
                            let callable = module
                                .execution
                                .callables
                                .contract(*contract)
                                .ok_or("cleanup callable contract is absent")?;
                            safe_header(&callable.proof)?;
                            if callable.envelope.blocks
                                || callable.envelope.suspends
                                || !callable.envelope.service_reach.is_empty()
                                || !callable.envelope.invocations.is_empty()
                            {
                                return Err(
                                    "automatic cleanup callable permits waiting or service authority",
                                );
                            }
                            if callable.proof.termination
                                != semantic_vocabulary::Termination::Terminates
                                || !matches!(
                                    &callable.envelope.termination,
                                    terminal_psi::TerminalCallableTermination::Terminates {
                                        premises
                                    } if premises.is_empty()
                                )
                            {
                                return Err(
                                    "automatic cleanup callable promises no unconditional termination",
                                );
                            }
                        }
                        _ => {}
                    }
                }
            }
            visited[slot] = 1;
            pending.push((slot, true));
            pending.extend(callees.iter().rev().copied().map(|callee| (callee, false)));
        }
    }
    Ok(())
}

/// Validate an already-resolved owned cleanup subject declaration and target
/// machine in O(1) lookup work.
pub fn validate_owned_cleanup_target(
    declaration: &StructuralTypeDeclaration,
    target: &TerminalMachine,
    cleanup: &terminal_psi::OwnedCleanupInvocation,
) -> Result<(), &'static str> {
    use terminal_psi::StructuralAccess;
    let selection = declaration
        .nominal_cleanup
        .as_ref()
        .ok_or("owned cleanup subject has no selected consumer")?;
    if selection.cleanup_machine != cleanup.cleanup_machine
        || selection.declaration.identity() != declaration.identity
        || cleanup.subject.access != StructuralAccess::Owned
    {
        return Err("owned cleanup does not match its retained carrier selection");
    }
    validate_owned_target(declaration, target)
}

/// An owned cleanup is selected by the exact carrier declaration, not by
/// an attached method name or by a special kind of value parameter.
pub fn owned_target<'t, 'm>(
    types: impl crate::StructuralDeclarations<'t>,
    machines: impl Iterator<Item = &'m TerminalMachine>,
    cleanup: &terminal_psi::OwnedCleanupInvocation,
) -> Result<&'m TerminalMachine, &'static str> {
    let declaration = types
        .find_declaration(cleanup.structural_type)
        .ok_or("owned cleanup subject declaration is absent")?;
    let target = machines
        .into_iter()
        .find(|machine| machine.id == cleanup.cleanup_machine)
        .ok_or("owned cleanup target is absent")?;
    validate_owned_cleanup_target(declaration, target, cleanup)?;
    Ok(target)
}

fn validate_owned_target(
    declaration: &StructuralTypeDeclaration,
    target: &TerminalMachine,
) -> Result<(), &'static str> {
    use terminal_psi::StructuralAccess;
    let [parameter] = target.structural_parameters.as_slice() else {
        return Err("owned cleanup needs its one actual value parameter");
    };
    if target.result != TerminalMachineResult::Unit
        || !target.parameters.is_empty()
        || parameter.position != 0
        || parameter.structural_type != declaration.id
        || parameter.access != StructuralAccess::Owned
        || parameter.multiplicity != declaration.multiplicity
    {
        return Err("owned cleanup target has an incompatible value parameter or result");
    }
    Ok(())
}

/// Only the actual selected consumer or the original declaration's package
/// may end the wrapper. Missing package identities never compare equal.
pub(crate) fn decomposition_authorized(
    identities: &terminal_psi::TerminalIdentityTable,
    selection: &terminal_psi::NominalCleanupSelection,
    current: semantic_vocabulary::MachineId,
    declaration: Option<&terminal_psi::CheckedMachineDeclaration>,
) -> Result<(), &'static str> {
    if current == selection.cleanup_machine {
        return Ok(());
    }
    let declaration = declaration.ok_or("decomposition lost its original machine declaration")?;
    let carrier_owner =
        crate::closed_conformances::identity_package(identities, selection.declaration.identity())?;
    // The machine's nominal identity names its owning package in the same
    // grammar as the carrier's. Its semantic declaration is the hermetic
    // `package:<digest>::declaration(...)` form, which that grammar refuses.
    // Authority follows where a generic helper was declared, never where it
    // was instantiated.
    let declaring_machine = declaration
        .specialization
        .as_ref()
        .map_or(declaration.machine.identity(), |specialization| {
            specialization.template.identity()
        });
    let machine_owner =
        crate::closed_conformances::identity_package(identities, declaring_machine)?;
    if carrier_owner.is_some() && carrier_owner == machine_owner {
        Ok(())
    } else {
        Err("only the carrier's declaring package or selected cleanup may decompose it")
    }
}

/// Reconstruct the declaration and complete component shape. A caller must
/// separately prove live whole custody, loans and independent claims before
/// committing the event; this static relationship supplies none of them.
pub fn decomposition(
    module: &terminal_psi::TerminalModule,
    current: semantic_vocabulary::MachineId,
    subject: &terminal_psi::StructuralArgument,
) -> Result<semantic_vocabulary::StructuralTypeId, &'static str> {
    use terminal_psi::{StructuralAccess, StructuralPathSegment, StructuralTypeShape};
    if subject.access != StructuralAccess::Owned
        || subject.path.contains(&StructuralPathSegment::Referent)
    {
        return Err("nominal decomposition requires owned storage without a borrow crossing");
    }
    if subject
        .path
        .iter()
        .any(|segment| matches!(segment, StructuralPathSegment::RuntimeIndex { .. }))
    {
        return Err("runtime-indexed nominal decomposition is not served");
    }
    let machine = module
        .machine(current)
        .ok_or("decomposition machine is absent")?;
    let root = machine
        .structural_place_type(subject.place)
        .ok_or("decomposition subject has no exact declared type")?;
    let declaration = crate::runtime_structural_path_tip(
        module.types.structural_types.iter(),
        root,
        &subject.path,
    )
    .ok_or("decomposition subject has no exact component shape")?;
    let StructuralTypeShape::Record { fields, .. } = &declaration.shape else {
        return Err("nominal decomposition of a non-record is not served");
    };
    if fields.iter().any(|field| {
        field.relevance.is_erased()
            && !matches!(
                field.field_type,
                terminal_psi::StructuralFieldType::Erased { .. }
            )
    }) {
        return Err("nominal decomposition of erased components is not served");
    }
    // Default predicates constrain the established input. Ending the whole
    // wrapper keeps each component's independent qualifications and custody.
    if let Some(selection) = &declaration.nominal_cleanup {
        if selection.declaration.identity() != declaration.identity {
            return Err("decomposition carrier declaration relation is not served");
        }
        decomposition_authorized(
            &module.identities,
            selection,
            current,
            machine.declaration.as_ref(),
        )?;
    }
    Ok(declaration.id)
}
