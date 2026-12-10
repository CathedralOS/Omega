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

pub(crate) struct Slot<'a> {
    pub key: (u64, u64, u8, u64, u64),
    pub target: (u64, u64),
    pub owner: &'a TerminalMachine,
    pub block: &'a Block,
    pub callee: Option<&'a CheckedMachineDeclaration>,
    pub formals: &'a [ErasedProofFormal],
    pub actuals: &'a [ProofTerm],
}

pub(crate) fn contains_mathematical(
    module: &TerminalModule,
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
                if caller.get(*position as usize).is_some_and(|formal| {
                    has_mathematical(module, std::slice::from_ref(formal))
                }) =>
            {
                return true;
            }
            ProofTerm::InvocationFormal { position }
                if invocation.get(*position as usize).is_some_and(|formal| {
                    has_mathematical(module, std::slice::from_ref(formal))
                }) =>
            {
                return true;
            }
            ProofTerm::Construction { fields, .. } => {
                pending.extend(fields.iter().map(|field| &field.term))
            }
            ProofTerm::Array { elements, .. } => pending.extend(elements),
            _ => {}
        }
    }
    false
}
fn has_mathematical(module: &TerminalModule, formals: &[ErasedProofFormal]) -> bool {
    formals.iter().any(|formal| {
        module
            .types
            .mathematical_carriers
            .iter()
            .any(|carrier| carrier.type_identity == formal.type_identity)
    })
}
pub(crate) fn same_formals(
    left: &TerminalModule,
    a: &[ErasedProofFormal],
    right: &TerminalModule,
    b: &[ErasedProofFormal],
) -> Result<(), Error> {
    if a.len() != b.len()
        || a.iter().zip(b).any(|(a, b)| {
            let left = left
                .identities
                .text(a.type_identity)
                .filter(|s| !s.is_empty());
            let right = right
                .identities
                .text(b.type_identity)
                .filter(|s| !s.is_empty());
            a.source != b.source || left.is_none() || right.is_none() || left != right
        })
    {
        return Err(Error::SourceCarrierMismatch);
    }
    Ok(())
}
fn same_declaration(
    left: &TerminalModule,
    a: Option<&CheckedMachineDeclaration>,
    right: &TerminalModule,
    b: Option<&CheckedMachineDeclaration>,
) -> Result<(), Error> {
    match (a, b) {
        (Some(a), Some(b)) if a.same_identity_as(&left.identities, b, &right.identities) => Ok(()),
        _ => Err(Error::SourceCarrierMismatch),
    }
}
pub(crate) fn bind_slot(
    actual: &TerminalModule,
    a: &Slot<'_>,
    expected: &TerminalModule,
    b: &Slot<'_>,
) -> Result<(), Error> {
    if a.target != b.target {
        return Err(Error::SourceCarrierMismatch);
    }
    same_declaration(
        actual,
        a.owner.declaration.as_ref(),
        expected,
        b.owner.declaration.as_ref(),
    )?;
    if a.callee.is_some() || b.callee.is_some() {
        same_declaration(actual, a.callee, expected, b.callee)?;
    }
    same_formals(
        actual,
        &a.owner.contract.erased_proof_formals,
        expected,
        &b.owner.contract.erased_proof_formals,
    )?;
    same_formals(actual, a.formals, expected, b.formals)?;
    same_formals(
        actual,
        &a.block.erased_proof_formals,
        expected,
        &b.block.erased_proof_formals,
    )
}

pub(crate) fn collect(module: &TerminalModule) -> Result<Vec<Slot<'_>>, Error> {
    if !module.types.mathematical_carriers.is_empty() {
        let mut identities = Vec::with_capacity(module.types.mathematical_carriers.len());
        let mut texts = Vec::with_capacity(module.types.mathematical_carriers.len());
        for row in &module.types.mathematical_carriers {
            match identities.binary_search(&row.type_identity) {
                Ok(_) => return Err(Error::KernelCarrierMismatch),
                Err(slot) => identities.insert(slot, row.type_identity),
            }
            let text = module
                .identities
                .text(row.type_identity)
                .filter(|text| !text.is_empty())
                .ok_or(Error::SourceCarrierMismatch)?;
            match texts.binary_search(&text) {
                Ok(_) => return Err(Error::SourceCarrierMismatch),
                Err(slot) => texts.insert(slot, text),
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
                let direct = match &operation.kind {
                    OperationKind::Call {
                        callee,
                        erased_proof_arguments,
                        ..
                    } => Some((1, callee, erased_proof_arguments)),
                    OperationKind::CallUnit {
                        callee,
                        erased_proof_arguments,
                        ..
                    } => Some((2, callee, erased_proof_arguments)),
                    OperationKind::CallStructuralScalar {
                        callee,
                        erased_proof_arguments,
                        ..
                    } => Some((3, callee, erased_proof_arguments)),
                    OperationKind::CallStructuralWithScalarArguments {
                        callee,
                        erased_proof_arguments,
                        ..
                    } => Some((4, callee, erased_proof_arguments)),
                    _ => None,
                };
                if let Some((kind, callee, actuals)) = direct {
                    let mut candidates = module
                        .machines
                        .iter()
                        .filter(|machine| machine.id == *callee);
                    candidates.next().ok_or(Error::SourceCarrierMismatch)?;
                    if candidates.next().is_some() {
                        return Err(Error::SourceCarrierMismatch);
                    }
                    let contract = module
                        .invocation_machine_contract(*callee, operation.required_contract)
                        .ok_or(Error::SourceCarrierMismatch)?;
                    let formals = &contract.erased_proof_formals;
                    if has_mathematical(module, formals)
                        || actuals.iter().any(|term| {
                            contains_mathematical(
                                module,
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
                let mut candidates = module
                    .machines
                    .iter()
                    .filter(|machine| machine.id == invocation.callee);
                candidates.next().ok_or(Error::SourceCarrierMismatch)?;
                if candidates.next().is_some() {
                    return Err(Error::SourceCarrierMismatch);
                }
                let contract = module
                    .invocation_machine_contract(invocation.callee, invocation.required_contract)
                    .ok_or(Error::SourceCarrierMismatch)?;
                let formals = &contract.erased_proof_formals;
                let actuals = invocation.erased_proof_arguments;
                if has_mathematical(module, formals)
                    || actuals.iter().any(|term| {
                        contains_mathematical(
                            module,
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
                _ => (0, [None, None]),
            };
            for (kind, edge, target, actuals) in edges[..edge_count].iter().flatten().copied() {
                let mut candidates = owner.blocks.iter().filter(|block| block.id == target);
                let destination = candidates.next().ok_or(Error::SourceCarrierMismatch)?;
                if candidates.next().is_some() {
                    return Err(Error::SourceCarrierMismatch);
                }
                let formals = &destination.erased_proof_formals;
                if has_mathematical(module, formals)
                    || actuals.iter().any(|term| {
                        contains_mathematical(
                            module,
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
        }
    }
    let mut keys = Vec::new();
    if !all_distinct_fast(slots.iter().map(|slot| slot.key), &mut keys) {
        return Err(Error::SourceCarrierMismatch);
    }
    Ok(slots)
}

pub(crate) fn bind_rosters(
    actual: &TerminalModule,
    expected: &TerminalModule,
) -> Result<(), Error> {
    for (left, right) in [(actual, expected), (expected, actual)] {
        for owner in &left.machines {
            let math_contract = has_mathematical(left, &owner.contract.erased_proof_formals);
            let math_blocks = owner
                .blocks
                .iter()
                .filter(|block| has_mathematical(left, &block.erased_proof_formals))
                .collect::<Vec<_>>();
            if !math_contract && math_blocks.is_empty() {
                continue;
            }
            let mut candidates = right
                .machines
                .iter()
                .filter(|machine| machine.id == owner.id);
            let other = candidates.next().ok_or(Error::SourceCarrierMismatch)?;
            if candidates.next().is_some() {
                return Err(Error::SourceCarrierMismatch);
            }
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
            }
            for block in math_blocks {
                let mut candidates = other
                    .blocks
                    .iter()
                    .filter(|candidate| candidate.id == block.id);
                let other = candidates.next().ok_or(Error::SourceCarrierMismatch)?;
                if candidates.next().is_some() {
                    return Err(Error::SourceCarrierMismatch);
                }
                same_formals(
                    left,
                    &block.erased_proof_formals,
                    right,
                    &other.erased_proof_formals,
                )?;
            }
        }
    }
    Ok(())
}
