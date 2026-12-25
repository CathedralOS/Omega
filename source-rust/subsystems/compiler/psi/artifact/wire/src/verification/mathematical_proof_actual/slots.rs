// Collects every call, terminator invocation, and control-flow edge carrying mathematical proof formals or actuals and binds their rosters between received and expected modules.

use super::MathematicalProofActualError as Error;
use semantic_vocabulary::ProofTerm;
use terminal_psi::{
    Block, CheckedMachineDeclaration, ErasedProofFormal, OperationKind, TerminalMachine,
    TerminalModule, Terminator,
};

fn all_distinct_fast<T: Copy + Ord>(values: impl Iterator<Item = T>, scratch: &mut Vec<T>) -> bool {
    scratch.clear();
    let mut strictly_inc = true;
    let mut prev: Option<T> = None;
    for value in values {
        if let Some(last) = prev {
            if value == last {
                return false;
            }
            if value < last {
                strictly_inc = false;
            }
        }
        prev = Some(value);
        scratch.push(value);
    }
    if strictly_inc {
        return true;
    }
    scratch.sort_unstable();
    scratch.windows(2).all(|pair| pair[0] != pair[1])
}

/// Type identities that name a mathematical carrier.
type CarrierIndex = arena::DirectProbeTable<u32, ()>;

fn index_carriers(module: &TerminalModule) -> CarrierIndex {
    let rows = &module.types.mathematical_carriers;
    let mut carriers = CarrierIndex::with_capacity(rows.len());
    for row in rows {
        carriers.insert(row.type_identity.0, ());
    }
    carriers
}

fn find_block_by_id(blocks: &[Block], id: semantic_vocabulary::BlockId) -> Option<&Block> {
    let first = blocks.first()?;
    if first.id == id {
        return Some(first);
    }
    let last_index = blocks.len() - 1;
    let last = &blocks[last_index];
    if last.id == id {
        return Some(last);
    }
    if last_index <= 1 {
        return None;
    }
    if let Some(slot) = id
        .get()
        .checked_sub(1)
        .and_then(|slot| usize::try_from(slot).ok())
        && let Some(block) = blocks.get(slot)
        && block.id == id
    {
        return Some(block);
    }
    let interior = &blocks[1..last_index];
    let position = interior.partition_point(|block| block.id < id);
    match interior.get(position) {
        Some(block) if block.id == id => Some(block),
        _ => interior.iter().find(|block| block.id == id),
    }
}

pub(crate) struct Slot<'a> {
    pub key: (u64, u64, u8, u64, u64), // `(machine_id, block_id, site_kind 1..=8, op_ordinal_or_edge, op_or_edge_id)` — unique per module.
    pub target: (u64, u64), // `(callee_machine_id, 0)` for calls, `(0, target_block_id)` for jumps/branches.
    pub owner: &'a TerminalMachine,
    pub block: &'a Block,
    pub callee: Option<&'a CheckedMachineDeclaration>, // Present for machine calls; `None` for intra-machine control edges.
    pub formals: &'a [ErasedProofFormal],
    pub actuals: &'a [ProofTerm],
}

fn contains_mathematical_with(
    carriers: &CarrierIndex,
    term: &ProofTerm,
    caller: &[ErasedProofFormal],
    invocation: &[ErasedProofFormal],
) -> bool {
    let mut pending = vec![term];
    while let Some(term) = pending.pop() {
        match term {
            ProofTerm::Mathematical { .. } | ProofTerm::MathematicalApplication { .. } => {
                return true;
            }
            ProofTerm::Formal { position }
                if caller
                    .get(*position as usize)
                    .is_some_and(|formal| carriers.contains_key(formal.type_identity.0)) =>
            {
                return true;
            }
            ProofTerm::InvocationFormal { position }
                if invocation
                    .get(*position as usize)
                    .is_some_and(|formal| carriers.contains_key(formal.type_identity.0)) =>
            {
                return true;
            }
            ProofTerm::Construction { fields, .. } => {
                pending.extend(fields.iter().map(|field| &field.term))
            }
            ProofTerm::Array { elements, .. } => pending.extend(elements),
            ProofTerm::Formal { .. }
            | ProofTerm::InvocationFormal { .. }
            | ProofTerm::Scalar(_)
            | ProofTerm::Projection { .. } => {}
        }
    }
    false
}

pub(crate) fn contains_mathematical(
    module: &TerminalModule,
    term: &ProofTerm,
    caller: &[ErasedProofFormal],
    invocation: &[ErasedProofFormal],
) -> bool {
    let carriers = index_carriers(module);
    contains_mathematical_with(&carriers, term, caller, invocation)
}

fn has_mathematical_with(carriers: &CarrierIndex, formals: &[ErasedProofFormal]) -> bool {
    if carriers.is_empty() {
        return false;
    }
    formals
        .iter()
        .any(|formal| carriers.contains_key(formal.type_identity.0))
}
pub(crate) fn same_formals(
    left: &TerminalModule,
    left_formals: &[ErasedProofFormal],
    right: &TerminalModule,
    right_formals: &[ErasedProofFormal],
) -> Result<(), Error> {
    if left_formals.len() != right_formals.len()
        || left_formals
            .iter()
            .zip(right_formals)
            .any(|(left_formal, right_formal)| {
                let left = left
                    .identities
                    .text(left_formal.type_identity)
                    .filter(|text| !text.is_empty());
                let right = right
                    .identities
                    .text(right_formal.type_identity)
                    .filter(|text| !text.is_empty());
                left_formal.source != right_formal.source
                    || left.is_none()
                    || right.is_none()
                    || left != right
            })
    {
        return Err(Error::SourceCarrierMismatch);
    }
    Ok(())
}
fn same_declaration(
    left: &TerminalModule,
    left_declaration: Option<&CheckedMachineDeclaration>,
    right: &TerminalModule,
    right_declaration: Option<&CheckedMachineDeclaration>,
) -> Result<(), Error> {
    match (left_declaration, right_declaration) {
        (Some(left_decl), Some(right_decl))
            if left_decl.same_identity_as(&left.identities, right_decl, &right.identities) =>
        {
            Ok(())
        }
        _ => Err(Error::SourceCarrierMismatch),
    }
}
pub(crate) fn bind_slot(
    actual: &TerminalModule,
    actual_slot: &Slot<'_>,
    expected: &TerminalModule,
    expected_slot: &Slot<'_>,
) -> Result<(), Error> {
    if actual_slot.target != expected_slot.target {
        return Err(Error::SourceCarrierMismatch);
    }
    same_declaration(
        actual,
        actual_slot.owner.declaration.as_ref(),
        expected,
        expected_slot.owner.declaration.as_ref(),
    )?;
    if actual_slot.callee.is_some() || expected_slot.callee.is_some() {
        same_declaration(actual, actual_slot.callee, expected, expected_slot.callee)?;
    }
    same_formals(
        actual,
        &actual_slot.owner.contract.erased_proof_formals,
        expected,
        &expected_slot.owner.contract.erased_proof_formals,
    )?;
    same_formals(actual, actual_slot.formals, expected, expected_slot.formals)?;
    same_formals(
        actual,
        &actual_slot.block.erased_proof_formals,
        expected,
        &expected_slot.block.erased_proof_formals,
    )
}

pub(crate) fn collect(module: &TerminalModule) -> Result<Vec<Slot<'_>>, Error> {
    let mut carriers = CarrierIndex::new();
    if !module.types.mathematical_carriers.is_empty() {
        let mut texts = Vec::with_capacity(module.types.mathematical_carriers.len());
        let mut texts_strictly_inc = true;
        let mut prev_text: Option<&str> = None;
        for row in &module.types.mathematical_carriers {
            if carriers.insert(row.type_identity.0, ()).is_some() {
                return Err(Error::KernelCarrierMismatch);
            }
            let text = module
                .identities
                .text(row.type_identity)
                .filter(|text| !text.is_empty())
                .ok_or(Error::SourceCarrierMismatch)?;
            if let Some(prev) = prev_text {
                if text == prev {
                    return Err(Error::SourceCarrierMismatch);
                }
                if text < prev {
                    texts_strictly_inc = false;
                }
            }
            prev_text = Some(text);
            texts.push(text);
        }
        if !texts_strictly_inc {
            texts.sort_unstable();
            if texts.windows(2).any(|pair| pair[0] == pair[1]) {
                return Err(Error::SourceCarrierMismatch);
            }
        }
    }
    let mut machine_ids = Vec::new();
    if !all_distinct_fast(
        module.machines.iter().map(|owner| owner.id),
        &mut machine_ids,
    ) {
        return Err(Error::SourceCarrierMismatch);
    }
    let mut block_ids = Vec::new();
    let mut slots = Vec::new();
    for owner in &module.machines {
        if !all_distinct_fast(owner.blocks.iter().map(|block| block.id), &mut block_ids) {
            return Err(Error::SourceCarrierMismatch);
        }
        for block in &owner.blocks {
            for (ordinal, operation) in block.operations.iter().enumerate() {
                let direct = operation.module_invocation().and_then(|invocation| {
                    let kind = if matches!(operation.kind, OperationKind::Call { .. }) {
                        1u8
                    } else if matches!(operation.kind, OperationKind::CallUnit { .. }) {
                        2u8
                    } else if matches!(operation.kind, OperationKind::CallStructuralScalar { .. }) {
                        3u8
                    } else if matches!(
                        operation.kind,
                        OperationKind::CallStructuralWithScalarArguments { .. }
                    ) {
                        4u8
                    } else if matches!(operation.kind, OperationKind::CallStructural { .. }) {
                        9u8
                    } else {
                        return None;
                    };
                    Some((kind, invocation.callee, invocation.erased_proof_arguments))
                });
                if let Some((kind, callee, actuals)) = direct {
                    module.machine(callee).ok_or(Error::SourceCarrierMismatch)?;
                    let contract = module
                        .invocation_machine_contract(callee, operation.required_contract)
                        .ok_or(Error::SourceCarrierMismatch)?;
                    let formals = &contract.erased_proof_formals;
                    if has_mathematical_with(&carriers, formals)
                        || actuals.iter().any(|term| {
                            contains_mathematical_with(
                                &carriers,
                                term,
                                &block.erased_proof_formals,
                                &owner.contract.erased_proof_formals,
                            )
                        })
                    {
                        slots.push(Slot {
                            key: (
                                owner.id.get(),
                                block.id.get(),
                                kind,
                                ordinal as u64,
                                operation.id.get(),
                            ),
                            target: (callee.get(), 0),
                            owner,
                            block,
                            callee: contract.declaration.as_ref(),
                            formals,
                            actuals,
                        });
                    }
                }
            }
            if let Some(invocation) = block.terminator.module_invocation() {
                module
                    .machine(invocation.callee)
                    .ok_or(Error::SourceCarrierMismatch)?;
                let contract = module
                    .invocation_machine_contract(invocation.callee, invocation.required_contract)
                    .ok_or(Error::SourceCarrierMismatch)?;
                let formals = &contract.erased_proof_formals;
                let actuals = invocation.erased_proof_arguments;
                if has_mathematical_with(&carriers, formals)
                    || actuals.iter().any(|term| {
                        contains_mathematical_with(
                            &carriers,
                            term,
                            &block.erased_proof_formals,
                            &owner.contract.erased_proof_formals,
                        )
                    })
                {
                    slots.push(Slot {
                        key: (
                            owner.id.get(),
                            block.id.get(),
                            8,
                            block.terminator.edge().get(),
                            0,
                        ),
                        target: (invocation.callee.get(), 0),
                        owner,
                        block,
                        callee: contract.declaration.as_ref(),
                        formals,
                        actuals,
                    });
                }
            }
            let (edge_count, edges) = match &block.terminator {
                Terminator::Jump {
                    edge,
                    target,
                    erased_proof_arguments,
                    ..
                } => (
                    1,
                    [Some((5u8, *edge, *target, erased_proof_arguments)), None],
                ),
                Terminator::Conditional {
                    when_true,
                    when_false,
                    ..
                } => (
                    2,
                    [
                        Some((
                            6u8,
                            when_true.edge,
                            when_true.target,
                            &when_true.erased_proof_arguments,
                        )),
                        Some((
                            7u8,
                            when_false.edge,
                            when_false.target,
                            &when_false.erased_proof_arguments,
                        )),
                    ],
                ),
                Terminator::EliminateEmpty { .. }
                | Terminator::InvokeNoNormal { .. }
                | Terminator::ExternalCompletion { .. }
                | Terminator::StructuralCase { .. }
                | Terminator::Return { .. }
                | Terminator::ReturnUnit { .. }
                | Terminator::ReturnStructural { .. }
                | Terminator::Crash { .. }
                | Terminator::PrivilegeExit { .. } => (0, [None, None]),
            };
            for (kind, edge, target, actuals) in edges[..edge_count].iter().flatten().copied() {
                let destination =
                    find_block_by_id(&owner.blocks, target).ok_or(Error::SourceCarrierMismatch)?;
                let formals = &destination.erased_proof_formals;
                if has_mathematical_with(&carriers, formals)
                    || actuals.iter().any(|term| {
                        contains_mathematical_with(
                            &carriers,
                            term,
                            &block.erased_proof_formals,
                            &owner.contract.erased_proof_formals,
                        )
                    })
                {
                    slots.push(Slot {
                        key: (owner.id.get(), block.id.get(), kind, 0, edge.get()),
                        target: (0, target.get()),
                        owner,
                        block,
                        callee: None,
                        formals,
                        actuals,
                    });
                }
            }
            if let Terminator::StructuralCase { cases, .. } = &block.terminator {
                for case in cases {
                    let destination = find_block_by_id(&owner.blocks, case.target)
                        .ok_or(Error::SourceCarrierMismatch)?;
                    if has_mathematical_with(&carriers, &destination.erased_proof_formals) {
                        return Err(Error::SourceCarrierMismatch);
                    }
                }
            }
            for (_, actions) in block.terminator.cleanup_rosters() {
                for action in actions {
                    let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(cleanup) = action
                    else {
                        continue;
                    };
                    module
                        .machine(cleanup.cleanup_machine)
                        .ok_or(Error::SourceCarrierMismatch)?;
                    let contract = module
                        .invocation_machine_contract(cleanup.cleanup_machine, None)
                        .ok_or(Error::SourceCarrierMismatch)?;
                    if has_mathematical_with(&carriers, &contract.erased_proof_formals) {
                        return Err(Error::SourceCarrierMismatch);
                    }
                }
            }
        }
    }
    let mut keys = Vec::new();
    if !all_distinct_fast(slots.iter().map(|slot| slot.key), &mut keys) {
        return Err(Error::SourceCarrierMismatch);
    }
    Ok(slots)
}

fn same_formal_carriers(
    left: &TerminalModule,
    left_by_id: &[(
        terminal_psi::TerminalIdentityIndex,
        &terminal_psi::TerminalMathematicalCarrier,
    )],
    left_formals: &[ErasedProofFormal],
    right_by_text: &[(&str, &terminal_psi::TerminalMathematicalCarrier)],
) -> Result<(), Error> {
    for formal in left_formals {
        let Some(left_carrier) = super::find_carrier_by_id(left_by_id, formal.type_identity) else {
            continue;
        };
        let text = left
            .identities
            .text(formal.type_identity)
            .filter(|text| !text.is_empty())
            .ok_or(Error::SourceCarrierMismatch)?;
        let right_carrier =
            super::find_carrier_by_text(right_by_text, text).ok_or(Error::KernelCarrierMismatch)?;
        if right_carrier.carrier_key != left_carrier.carrier_key {
            return Err(Error::KernelCarrierMismatch);
        }
    }
    Ok(())
}

pub(crate) fn bind_rosters(
    actual: &TerminalModule,
    expected: &TerminalModule,
) -> Result<(), Error> {
    let actual_carriers = index_carriers(actual);
    let expected_carriers = index_carriers(expected);
    let actual_by_id = super::index_carriers_by_id(&actual.types.mathematical_carriers);
    let expected_by_id = super::index_carriers_by_id(&expected.types.mathematical_carriers);
    let actual_by_text = super::index_carriers_by_text(actual);
    let expected_by_text = super::index_carriers_by_text(expected);
    for (left, left_carriers, left_by_id, right, right_by_text) in [
        (
            actual,
            &actual_carriers,
            &actual_by_id,
            expected,
            &expected_by_text,
        ),
        (
            expected,
            &expected_carriers,
            &expected_by_id,
            actual,
            &actual_by_text,
        ),
    ] {
        if left_carriers.is_empty() {
            continue;
        }
        for owner in &left.machines {
            let math_contract =
                has_mathematical_with(left_carriers, &owner.contract.erased_proof_formals);
            let math_blocks = owner
                .blocks
                .iter()
                .filter(|block| has_mathematical_with(left_carriers, &block.erased_proof_formals))
                .collect::<Vec<_>>();
            if !math_contract && math_blocks.is_empty() {
                continue;
            }
            let other = right
                .machine(owner.id)
                .ok_or(Error::SourceCarrierMismatch)?;
            same_declaration(
                left,
                owner.declaration.as_ref(),
                right,
                other.declaration.as_ref(),
            )?;
            if math_contract {
                same_formals(
                    left,
                    &owner.contract.erased_proof_formals,
                    right,
                    &other.contract.erased_proof_formals,
                )?;
                same_formal_carriers(
                    left,
                    left_by_id,
                    &owner.contract.erased_proof_formals,
                    right_by_text,
                )?;
            }
            for block in math_blocks {
                let other = find_block_by_id(&other.blocks, block.id)
                    .ok_or(Error::SourceCarrierMismatch)?;
                same_formals(
                    left,
                    &block.erased_proof_formals,
                    right,
                    &other.erased_proof_formals,
                )?;
                same_formal_carriers(left, left_by_id, &block.erased_proof_formals, right_by_text)?;
            }
        }
    }
    Ok(())
}
