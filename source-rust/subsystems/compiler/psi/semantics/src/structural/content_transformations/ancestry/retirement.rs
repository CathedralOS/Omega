use super::{OriginTraversal, call_input_origins};
use semantic_vocabulary::{BlockId, ClaimId, ContentProjectionIdentity, PlaceId};
use terminal_psi::{
    ClaimTransfer, Operation, OperationKind, StructuralAccess, StructuralArgument,
    StructuralPathSegment, TerminalAffineCleanupAction, TerminalMachine, TerminalModule,
    Terminator,
};

#[derive(Clone, Debug, PartialEq, Eq)]
struct ClaimLocation {
    identity: ClaimId,
    place: PlaceId,
    path: Vec<StructuralPathSegment>,
}

fn owned_call<'a>(
    module: &'a TerminalModule,
    operation: &'a Operation,
) -> Result<(&'a TerminalMachine, &'a [ClaimTransfer]), &'static str> {
    let callee = operation
        .kind
        .direct_callee()
        .and_then(|identity| {
            module
                .machines
                .iter()
                .find(|machine| machine.id == identity)
        })
        .ok_or("nominal retirement requires an exact in-module callable")?;
    let transfers = operation.kind.claim_transfers();
    Ok((callee, transfers))
}

fn transferred_entry_claim(
    callee: &TerminalMachine,
    transfer: &ClaimTransfer,
) -> Result<ClaimId, &'static str> {
    let parameter = callee
        .structural_parameters
        .get(transfer.argument_index as usize)
        .ok_or("nominal retirement transfer has no structural formal")?;
    if parameter.access != StructuralAccess::Owned {
        return Err("nominal retirement transfer does not enter an owned formal");
    }
    let mut matching = callee
        .entry_claims
        .iter()
        .filter(|entry| entry.input == parameter.place && entry.path == transfer.path);
    let entry = matching
        .next()
        .ok_or("nominal retirement transfer has no exact entry claim")?;
    if matching.next().is_some() {
        return Err("nominal retirement transfer has ambiguous entry claims");
    }
    Ok(entry.claim)
}

pub(crate) fn call_input_is_retired(
    module: &TerminalModule,
    operation: &Operation,
    input: ClaimId,
    projection: ContentProjectionIdentity,
    traversal: &mut OriginTraversal,
) -> Result<bool, &'static str> {
    let (callee, transfers) = owned_call(module, operation)?;
    let mut matching = transfers.iter().filter(|transfer| transfer.claim == input);
    let transfer = matching
        .next()
        .ok_or("nominal retirement input has no exact call transfer")?;
    if matching.next().is_some() {
        return Err("nominal retirement input transfers more than once");
    }
    entry_claim_is_retired(
        module,
        callee,
        transferred_entry_claim(callee, transfer)?,
        projection,
        traversal,
    )
}

fn retain_claim(
    frontier: &mut Vec<ClaimLocation>,
    claim: ClaimLocation,
) -> Result<(), &'static str> {
    if let Some(last_claim) = frontier.last() {
        match last_claim.identity.cmp(&claim.identity) {
            std::cmp::Ordering::Less => {
                frontier.push(claim);
                return Ok(());
            }
            std::cmp::Ordering::Equal => {
                if *last_claim != claim {
                    return Err("nominal retirement claim has ambiguous current storage");
                }
                return Ok(());
            }
            std::cmp::Ordering::Greater => {}
        }
    } else {
        frontier.push(claim);
        return Ok(());
    }
    match frontier.binary_search_by_key(&claim.identity, |existing| existing.identity) {
        Ok(existing_index) => {
            if frontier[existing_index] != claim {
                return Err("nominal retirement claim has ambiguous current storage");
            }
        }
        Err(insert_index) => frontier.insert(insert_index, claim),
    }
    Ok(())
}

fn produced_claim(operation: &Operation, identity: ClaimId) -> Result<ClaimLocation, &'static str> {
    let result = operation
        .result
        .as_structural()
        .ok_or("nominal retirement result has no structural carrier")?;
    let mut matching = result.claims.iter().filter(|claim| claim.claim == identity);
    let claim = matching
        .next()
        .ok_or("nominal retirement result has no exact claim path")?;
    if matching.next().is_some() {
        return Err("nominal retirement result repeats a claim");
    }
    Ok(ClaimLocation {
        identity,
        place: result.place,
        path: claim.path.clone(),
    })
}

fn advance_owned_frontier(
    module: &TerminalModule,
    machine: &TerminalMachine,
    operation: &Operation,
    frontier: &mut Vec<ClaimLocation>,
    projection: ContentProjectionIdentity,
    traversal: &mut OriginTraversal,
) -> Result<bool, &'static str> {
    if frontier.is_empty() {
        return Ok(true);
    }
    if let OperationKind::TransformContent { derivations, .. } = &operation.kind {
        let mut consumed = Vec::new();
        let mut outputs = Vec::new();
        for derived in derivations {
            traversal.visit()?;
            if !derived
                .inputs
                .iter()
                .any(|input| frontier.iter().any(|claim| claim.identity == input.claim))
            {
                continue;
            }
            for input in &derived.inputs {
                traversal.visit()?;
                if let Some(claim) = frontier.iter().find(|claim| claim.identity == input.claim) {
                    let root = super::super::place_type(machine, input.subject.root)
                        .ok_or("nominal retirement transformation lacks its current carrier")?;
                    let path = super::super::structural_path(
                        traversal.types(module),
                        &module.identities,
                        root,
                        &input.subject.segments,
                    )
                    .ok_or("nominal retirement transformation lacks its exact typed path")?;
                    if claim.place != input.subject.root || claim.path != path {
                        return Err(
                            "nominal retirement transformation names another current subject",
                        );
                    }
                }
            }
            for input in &derived.inputs {
                traversal.visit()?;
                if !consumed.contains(&input.claim) {
                    consumed.push(input.claim);
                }
            }
            for output in &derived.outputs {
                traversal.visit()?;
                if !outputs.contains(&output.claim) {
                    outputs.push(output.claim);
                }
            }
        }
        frontier.retain(|claim| !consumed.contains(&claim.identity));
        for output in outputs {
            retain_claim(frontier, produced_claim(operation, output)?)?;
        }
    } else if operation.kind.direct_callee().is_some() {
        let (callee, transfers) = owned_call(module, operation)?;
        let moving = frontier
            .iter()
            .filter(|claim| {
                transfers
                    .iter()
                    .any(|transfer| transfer.claim == claim.identity)
            })
            .cloned()
            .collect::<Vec<_>>();
        if !moving.is_empty() {
            let mut returned = Vec::new();
            if let Some(result) = operation.result.as_structural() {
                for output in &result.claims {
                    let inputs =
                        call_input_origins(module, operation, output.claim, projection, traversal)?;
                    returned.push((output.claim, inputs));
                }
            }
            for claim in moving {
                traversal.visit()?;
                let mut matching = transfers
                    .iter()
                    .filter(|transfer| transfer.claim == claim.identity);
                let transfer = matching
                    .next()
                    .ok_or("nominal retirement lost a selected call transfer")?;
                if matching.next().is_some() {
                    return Err("nominal retirement call duplicates an owned input");
                }
                let argument = operation
                    .kind
                    .structural_arguments()
                    .get(transfer.argument_index as usize)
                    .ok_or("nominal retirement transfer has no actual structural operand")?;
                let path_matches = claim.path.len() == argument.path.len() + transfer.path.len()
                    && claim.path.starts_with(&argument.path)
                    && claim.path[argument.path.len()..] == transfer.path;
                if argument.access != StructuralAccess::Owned
                    || argument.place != claim.place
                    || !path_matches
                {
                    return Err(
                        "nominal retirement call transfers a different current claim subject",
                    );
                }
                let outputs = returned
                    .iter()
                    .filter(|(_, inputs)| inputs.contains(&claim.identity))
                    .map(|(output, _)| *output)
                    .collect::<Vec<_>>();
                if outputs.is_empty()
                    && !entry_claim_is_retired(
                        module,
                        callee,
                        transferred_entry_claim(callee, transfer)?,
                        projection,
                        traversal,
                    )?
                {
                    return Ok(false);
                }
                frontier.retain(|current| current.identity != claim.identity);
                for output in outputs {
                    retain_claim(frontier, produced_claim(operation, output)?)?;
                }
            }
        }
    } else {
        if operation.kind.claim_transfers().iter().any(|transfer| {
            frontier
                .iter()
                .any(|claim| claim.identity == transfer.claim)
        }) {
            return Err(
                "opaque or dynamic custody transfer is not an authenticated nominal retirement",
            );
        }
        if let OperationKind::StoreStructuralField { value, .. } = &operation.kind
            && value.access == StructuralAccess::Owned
            && frontier
                .iter()
                .any(|claim| claim.place == value.place && claim.path.starts_with(&value.path))
        {
            return Err(
                "borrowed-storage custody exit needs its own exact restoration evidence, not a nominal-disposal inference",
            );
        }
    }
    if let Some(result) = operation.result.as_structural() {
        for claim in frontier.iter_mut() {
            if result
                .claims
                .iter()
                .any(|binding| binding.claim == claim.identity)
            {
                *claim = produced_claim(operation, claim.identity)?;
            }
        }
    }
    Ok(true)
}

fn apply_nominal_disposals(
    module: &TerminalModule,
    machine: &TerminalMachine,
    actions: &[TerminalAffineCleanupAction],
    frontier: &mut Vec<ClaimLocation>,
    projection: ContentProjectionIdentity,
    traversal: &mut OriginTraversal,
) -> Result<(), &'static str> {
    for action in actions {
        match action {
            TerminalAffineCleanupAction::InvokeOwned(cleanup) => {
                let root = super::super::place_type(machine, cleanup.subject.place)
                    .ok_or("owned cleanup current root has no structural type")?;
                let types = traversal.types(module);
                if crate::runtime_structural_path_tip(types, root, &cleanup.subject.path)
                    .map(|selected| selected.id)
                    != Some(cleanup.structural_type)
                {
                    return Err("owned cleanup changes its current typed subject");
                }
                let callee =
                    crate::nominal_cleanup::owned_target(types, module.machines.iter(), cleanup)?;
                let selected = frontier
                    .iter()
                    .filter(|claim| {
                        claim.place == cleanup.subject.place
                            && claim.path.starts_with(&cleanup.subject.path)
                    })
                    .cloned()
                    .collect::<Vec<_>>();
                for claim in selected {
                    traversal.visit()?;
                    let mut transfers = cleanup
                        .claim_transfers
                        .iter()
                        .filter(|transfer| transfer.claim == claim.identity);
                    let transfer = transfers
                        .next()
                        .ok_or("owned cleanup omits a live independent claim")?;
                    if transfers.next().is_some() || transfer.argument_index != 0 {
                        return Err("owned cleanup duplicates or misroutes its input claim");
                    }
                    let path_matches = claim.path.len()
                        == cleanup.subject.path.len() + transfer.path.len()
                        && claim.path.starts_with(&cleanup.subject.path)
                        && claim.path[cleanup.subject.path.len()..] == transfer.path;
                    if !path_matches {
                        return Err("owned cleanup transfers a different current claim subject");
                    }
                    if !entry_claim_is_retired(
                        module,
                        callee,
                        transferred_entry_claim(callee, transfer)?,
                        projection,
                        traversal,
                    )? {
                        return Err("owned cleanup does not retire its transferred claim");
                    }
                    frontier.retain(|current| current.identity != claim.identity);
                }
            }
            TerminalAffineCleanupAction::DiscardRoot(place)
            | TerminalAffineCleanupAction::RetireHome(place) => {
                if frontier.iter().any(|claim| claim.place == *place) {
                    return Err(
                        "home retirement or claim-free discard cannot discharge a nominal claim",
                    );
                }
            }
            TerminalAffineCleanupAction::DiscardResidual(discard) => {
                if frontier.iter().any(|claim| {
                    claim.place == discard.place
                        && crate::structural_paths_may_overlap(&claim.path, &discard.path)
                }) {
                    return Err("claim-free residual disposal cannot discharge a nominal claim");
                }
            }
        }
    }
    Ok(())
}

fn bind_successor_claims(
    machine: &TerminalMachine,
    target: BlockId,
    arguments: &[StructuralArgument],
    frontier: &mut [ClaimLocation],
) -> Result<(), &'static str> {
    let block = machine
        .block(&target)
        .ok_or("nominal retirement successor block is absent")?;
    for claim in frontier {
        let mut matching = arguments.iter().enumerate().filter(|(_, argument)| {
            argument.access == StructuralAccess::Owned
                && argument.place == claim.place
                && claim.path.starts_with(&argument.path)
        });
        let Some((position, argument)) = matching.next() else {
            continue;
        };
        if matching.next().is_some() {
            return Err("nominal retirement edge duplicates a live claim");
        }
        let parameter = block
            .structural_parameters
            .get(position)
            .ok_or("nominal retirement edge lacks its target formal")?;
        if parameter.access != StructuralAccess::Owned {
            return Err("nominal retirement edge changes owned access");
        }
        let suffix = &claim.path[argument.path.len()..];
        let mut bindings = machine
            .block_entry_claims
            .iter()
            .filter(|entry| entry.input == parameter.place && entry.path.as_slice() == suffix);
        if let Some(binding) = bindings.next() {
            if bindings.next().is_some() {
                return Err("nominal retirement arrival has ambiguous claim names");
            }
            claim.identity = binding.claim;
        }
        claim.place = parameter.place;
        if !argument.path.is_empty() {
            claim.path.drain(..argument.path.len());
        }
    }
    Ok(())
}

fn entry_claim_is_retired(
    module: &TerminalModule,
    machine: &TerminalMachine,
    input: ClaimId,
    projection: ContentProjectionIdentity,
    traversal: &mut OriginTraversal,
) -> Result<bool, &'static str> {
    traversal.visit()?;
    let key = (machine.id, input);
    if let Ok(existing_index) = traversal
        .retired
        .binary_search_by_key(&key, |(candidate, _)| *candidate)
    {
        return Ok(traversal.retired[existing_index].1);
    }
    if traversal.retirement_active.contains(&key) || traversal.retirement_active.len() >= 128 {
        return Err("nominal retirement call graph is circular or exceeds its receiving depth");
    }
    let declaration = machine
        .entry_claims
        .iter()
        .find(|entry| entry.claim == input)
        .ok_or("nominal retirement has no exact original entry claim")?;
    traversal.retirement_active.push(key);
    let result = (|| {
        let mut pending = vec![(
            machine.entry,
            vec![ClaimLocation {
                identity: input,
                place: declaration.input,
                path: declaration.path.clone(),
            }],
        )];
        let mut entered: Vec<(BlockId, Vec<ClaimLocation>)> = Vec::new();
        let mut normal = false;
        while let Some((block, mut frontier)) = pending.pop() {
            traversal.visit()?;
            if frontier.len() > 1 && !frontier.is_sorted_by_key(|claim| claim.identity) {
                frontier.sort_unstable_by_key(|claim| claim.identity);
            }
            let insert_slot = if let Some((last_block, previous)) = entered.last() {
                if block > *last_block {
                    Some(entered.len())
                } else if block == *last_block {
                    if previous != &frontier {
                        return Err("nominal retirement frontier differs across incoming paths");
                    }
                    continue;
                } else {
                    match entered.binary_search_by_key(&block, |(candidate, _)| *candidate) {
                        Ok(existing_slot) => {
                            if entered[existing_slot].1 != frontier {
                                return Err(
                                    "nominal retirement frontier differs across incoming paths",
                                );
                            }
                            continue;
                        }
                        Err(slot) => Some(slot),
                    }
                }
            } else {
                Some(0)
            };
            if let Some(slot) = insert_slot {
                entered.insert(slot, (block, frontier.clone()));
            }
            let body = machine
                .block(&block)
                .ok_or("nominal retirement control block is absent")?;
            for current in &body.operations {
                traversal.visit()?;
                if !advance_owned_frontier(
                    module,
                    machine,
                    current,
                    &mut frontier,
                    projection,
                    traversal,
                )? {
                    return Ok(false);
                }
            }
            match &body.terminator {
                Terminator::Return {
                    cleanup_actions, ..
                }
                | Terminator::ReturnUnit {
                    cleanup_actions, ..
                }
                | Terminator::ReturnStructural {
                    cleanup_actions, ..
                } => {
                    if let Terminator::ReturnStructural {
                        returned_claims, ..
                    } = &body.terminator
                        && returned_claims.iter().any(|returned| {
                            frontier
                                .iter()
                                .any(|claim| claim.identity == returned.claim)
                        })
                    {
                        return Ok(false);
                    }
                    apply_nominal_disposals(
                        module,
                        machine,
                        cleanup_actions,
                        &mut frontier,
                        projection,
                        traversal,
                    )?;
                    normal = true;
                    if !frontier.is_empty() {
                        return Ok(false);
                    }
                }
                Terminator::Jump {
                    target,
                    structural_arguments,
                    cleanup_actions,
                    ..
                } => {
                    apply_nominal_disposals(
                        module,
                        machine,
                        cleanup_actions,
                        &mut frontier,
                        projection,
                        traversal,
                    )?;
                    bind_successor_claims(machine, *target, structural_arguments, &mut frontier)?;
                    pending.push((*target, frontier));
                }
                Terminator::Conditional {
                    when_true,
                    when_false,
                    ..
                } => {
                    for edge in [when_true, when_false] {
                        let mut selected = frontier.clone();
                        apply_nominal_disposals(
                            module,
                            machine,
                            &edge.cleanup_actions,
                            &mut selected,
                            projection,
                            traversal,
                        )?;
                        bind_successor_claims(
                            machine,
                            edge.target,
                            &edge.structural_arguments,
                            &mut selected,
                        )?;
                        pending.push((edge.target, selected));
                    }
                }
                Terminator::StructuralCase { cases, .. } => {
                    for edge in cases {
                        let mut selected = frontier.clone();
                        apply_nominal_disposals(
                            module,
                            machine,
                            &edge.cleanup_actions,
                            &mut selected,
                            projection,
                            traversal,
                        )?;
                        bind_successor_claims(
                            machine,
                            edge.target,
                            &edge.structural_arguments,
                            &mut selected,
                        )?;
                        pending.push((edge.target, selected));
                    }
                }
                Terminator::Crash { .. }
                | Terminator::PrivilegeExit { .. }
                | Terminator::EliminateEmpty { .. }
                | Terminator::ExternalCompletion { .. }
                | Terminator::InvokeNoNormal { .. } => {}
            }
        }
        if !normal {
            return Err("nominal retirement has no grounded normal return");
        }
        Ok(true)
    })();
    traversal.retirement_active.pop();
    if let Ok(result) = result {
        if traversal
            .retired
            .last()
            .is_none_or(|(last_key, _)| *last_key < key)
        {
            traversal.retired.push((key, result));
        } else if let Err(insert_index) = traversal
            .retired
            .binary_search_by_key(&key, |(candidate, _)| *candidate)
        {
            traversal.retired.insert(insert_index, (key, result));
        }
    }
    result
}
