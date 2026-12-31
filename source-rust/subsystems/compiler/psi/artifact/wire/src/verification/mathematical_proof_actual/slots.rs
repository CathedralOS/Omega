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
    interior.get(position).filter(|block| block.id == id)
}

fn find_slab_block_formals(
    slab: &terminal_psi::machines::body_slab::WaveBodySlab,
    span: terminal_psi::machines::body_slab::MachineBodySpan,
    id: semantic_vocabulary::BlockId,
) -> Option<&[ErasedProofFormal]> {
    let blocks_len = slab.blocks(span).len();
    if blocks_len == 0 {
        return None;
    }
    let first_fields = slab.block_fields(span, 0);
    if first_fields.id == id {
        return Some(first_fields.erased_proof_formals);
    }
    let last_index = blocks_len - 1;
    let last_fields = slab.block_fields(span, last_index);
    if last_fields.id == id {
        return Some(last_fields.erased_proof_formals);
    }
    if last_index <= 1 {
        return None;
    }
    if let Some(slot) = id
        .get()
        .checked_sub(1)
        .and_then(|slot| usize::try_from(slot).ok())
        && slot < blocks_len
    {
        let fields = slab.block_fields(span, slot);
        if fields.id == id {
            return Some(fields.erased_proof_formals);
        }
    }
    let mut low = 1usize;
    let mut high = last_index;
    while low < high {
        let mid = low + (high - low) / 2;
        if slab.block_fields(span, mid).id < id {
            low = mid + 1;
        } else {
            high = mid;
        }
    }
    if low < last_index {
        let fields = slab.block_fields(span, low);
        if fields.id == id {
            return Some(fields.erased_proof_formals);
        }
    }
    None
}

pub(crate) struct Slot<'a> {
    pub key: (u64, u64, u8, u64, u64), // `(machine_id, block_id, site_kind 1..=8, op_ordinal_or_edge, op_or_edge_id)` — unique per module.
    pub target: (u64, u64), // `(callee_machine_id, 0)` for calls, `(0, target_block_id)` for jumps/branches.
    pub owner: &'a TerminalMachine,
    pub block_parameters: &'a [terminal_psi::ValueDeclaration],
    pub block_formals: &'a [ErasedProofFormal],
    pub callee: Option<&'a CheckedMachineDeclaration>, // Present for machine calls; `None` for intra-machine control edges.
    pub formals: &'a [ErasedProofFormal],
    pub actuals: std::borrow::Cow<'a, [ProofTerm]>,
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
        actual_slot.block_formals,
        expected,
        expected_slot.block_formals,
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
    for (owner_slot, owner) in module.machines.iter().enumerate() {
        let body = module.machine_body(owner_slot);
        if let Some((slab, span)) = body {
            if !all_distinct_fast(
                (0..slab.blocks(span).len()).map(|position| slab.block_fields(span, position).id),
                &mut block_ids,
            ) {
                return Err(Error::SourceCarrierMismatch);
            }
            for (block_position, row) in slab.blocks(span).iter().enumerate() {
                let fields = slab.block_fields(span, block_position);
                let block_id = fields.id;
                for (ordinal, op) in slab.block_ops(row).iter().enumerate() {
                    let operation = op.decode_operation(slab);
                    let direct = operation.module_invocation().and_then(|invocation| {
                        let kind = if matches!(operation.kind, OperationKind::Call { .. }) {
                            1u8
                        } else if matches!(operation.kind, OperationKind::CallUnit { .. }) {
                            2u8
                        } else if matches!(
                            operation.kind,
                            OperationKind::CallStructuralScalar { .. }
                        ) {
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
                                    fields.erased_proof_formals,
                                    &owner.contract.erased_proof_formals,
                                )
                            })
                        {
                            slots.push(Slot {
                                key: (
                                    owner.id.get(),
                                    block_id.get(),
                                    kind,
                                    ordinal as u64,
                                    operation.id.get(),
                                ),
                                target: (callee.get(), 0),
                                owner,
                                block_parameters: fields.parameters,
                                block_formals: fields.erased_proof_formals,
                                callee: contract.declaration.as_ref(),
                                formals,
                                actuals: std::borrow::Cow::Owned(actuals.to_vec()),
                            });
                        }
                    }
                }
                let terminator = slab.terminator(row).decode_terminator(slab);
                if let Some(invocation) = terminator.module_invocation() {
                    module
                        .machine(invocation.callee)
                        .ok_or(Error::SourceCarrierMismatch)?;
                    let contract = module
                        .invocation_machine_contract(
                            invocation.callee,
                            invocation.required_contract,
                        )
                        .ok_or(Error::SourceCarrierMismatch)?;
                    let formals = &contract.erased_proof_formals;
                    let actuals = invocation.erased_proof_arguments;
                    if has_mathematical_with(&carriers, formals)
                        || actuals.iter().any(|term| {
                            contains_mathematical_with(
                                &carriers,
                                term,
                                fields.erased_proof_formals,
                                &owner.contract.erased_proof_formals,
                            )
                        })
                    {
                        slots.push(Slot {
                            key: (
                                owner.id.get(),
                                block_id.get(),
                                8,
                                terminator.edge().get(),
                                0,
                            ),
                            target: (invocation.callee.get(), 0),
                            owner,
                            block_parameters: fields.parameters,
                            block_formals: fields.erased_proof_formals,
                            callee: contract.declaration.as_ref(),
                            formals,
                            actuals: std::borrow::Cow::Owned(actuals.to_vec()),
                        });
                    }
                }
                let (edge_count, edges) = match &terminator {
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
                    let formals = find_slab_block_formals(slab, span, target)
                        .ok_or(Error::SourceCarrierMismatch)?;
                    if has_mathematical_with(&carriers, formals)
                        || actuals.iter().any(|term| {
                            contains_mathematical_with(
                                &carriers,
                                term,
                                fields.erased_proof_formals,
                                &owner.contract.erased_proof_formals,
                            )
                        })
                    {
                        slots.push(Slot {
                            key: (owner.id.get(), block_id.get(), kind, 0, edge.get()),
                            target: (0, target.get()),
                            owner,
                            block_parameters: fields.parameters,
                            block_formals: fields.erased_proof_formals,
                            callee: None,
                            formals,
                            actuals: std::borrow::Cow::Owned(actuals.to_vec()),
                        });
                    }
                }
                if let Terminator::StructuralCase { cases, .. } = &terminator {
                    for case in cases {
                        let dest_formals = find_slab_block_formals(slab, span, case.target)
                            .ok_or(Error::SourceCarrierMismatch)?;
                        if has_mathematical_with(&carriers, dest_formals) {
                            return Err(Error::SourceCarrierMismatch);
                        }
                    }
                }
                for (_, actions) in terminator.cleanup_rosters() {
                    for action in actions {
                        let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(cleanup) =
                            action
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
            continue;
        }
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
                            block_parameters: &block.parameters,
                            block_formals: &block.erased_proof_formals,
                            callee: contract.declaration.as_ref(),
                            formals,
                            actuals: std::borrow::Cow::Borrowed(actuals),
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
                        block_parameters: &block.parameters,
                        block_formals: &block.erased_proof_formals,
                        callee: contract.declaration.as_ref(),
                        formals,
                        actuals: std::borrow::Cow::Borrowed(actuals),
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
                        block_parameters: &block.parameters,
                        block_formals: &block.erased_proof_formals,
                        callee: None,
                        formals,
                        actuals: std::borrow::Cow::Borrowed(actuals),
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
        for (owner_slot, owner) in left.machines.iter().enumerate() {
            let math_contract =
                has_mathematical_with(left_carriers, &owner.contract.erased_proof_formals);
            let math_blocks: Vec<(semantic_vocabulary::BlockId, &[ErasedProofFormal])> =
                if let Some((slab, span)) = left.machine_body(owner_slot) {
                    (0..slab.blocks(span).len())
                        .filter_map(|position| {
                            let fields = slab.block_fields(span, position);
                            has_mathematical_with(left_carriers, fields.erased_proof_formals)
                                .then_some((fields.id, fields.erased_proof_formals))
                        })
                        .collect()
                } else {
                    owner
                        .blocks
                        .iter()
                        .filter_map(|block| {
                            has_mathematical_with(left_carriers, &block.erased_proof_formals)
                                .then_some((block.id, block.erased_proof_formals.as_slice()))
                        })
                        .collect()
                };
            if !math_contract && math_blocks.is_empty() {
                continue;
            }
            let other = right
                .machine(owner.id)
                .ok_or(Error::SourceCarrierMismatch)?;
            let other_slot = (other as *const TerminalMachine as usize
                - right.machines.as_ptr() as usize)
                / std::mem::size_of::<TerminalMachine>();
            let other_body = right.machine_body(other_slot);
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
            for (block_id, block_formals) in math_blocks {
                let other_formals = if let Some((other_slab, other_span)) = other_body {
                    find_slab_block_formals(other_slab, other_span, block_id)
                        .ok_or(Error::SourceCarrierMismatch)?
                } else {
                    find_block_by_id(&other.blocks, block_id)
                        .ok_or(Error::SourceCarrierMismatch)?
                        .erased_proof_formals
                        .as_slice()
                };
                same_formals(left, block_formals, right, other_formals)?;
                same_formal_carriers(left, left_by_id, block_formals, right_by_text)?;
            }
        }
    }
    Ok(())
}
