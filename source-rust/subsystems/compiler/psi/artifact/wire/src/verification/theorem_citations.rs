// Validates theorem parameter contracts, invocation supply sites, logical subject dominance, and carried theorem derivations at decode and verification time.

use mathematical_kernel::Budget;
use semantic_vocabulary::{InvocationSite, ProofTerm};
use terminal_psi::{OperationKind, TerminalModule, TheoremCitation, TheoremSource};

pub struct TheoremCitationContext<'a> {
    pub owner: &'a terminal_psi::TerminalMachine, // Calling machine that owns `citation.site`.
    pub callee: &'a terminal_psi::TerminalMachine, // Direct callee machine (never a selected public contract).
    pub parameter: &'a terminal_psi::TheoremParameter,
    pub actuals: &'a [ProofTerm], // `erased_proof_arguments` slice on the invoking call operation.
}

pub fn theorem_citation_context<'a>(
    module: &'a TerminalModule,
    citation: &TheoremCitation,
) -> Result<TheoremCitationContext<'a>, &'static str> {
    let owner = module
        .machine(citation.machine)
        .ok_or("theorem supply has no caller")?;
    let InvocationSite::Operation(site) = citation.site else {
        return Err("theorem supply needs its exact declared invocation");
    };
    let mut operations = owner
        .blocks
        .iter()
        .flat_map(|block| &block.operations)
        .filter(|operation| operation.id == site);
    let operation = operations
        .next()
        .ok_or("theorem supply has no invocation operation")?;
    if operations.next().is_some() {
        return Err("theorem supply has ambiguous invocation identity");
    }
    if operation.required_contract.is_some() {
        return Err(
            "theorem supply through a selected public contract needs its complete logical correspondence",
        );
    }
    let Some(invocation) = operation.module_invocation() else {
        return Err("theorem supply names no exact declared call");
    };
    if matches!(operation.kind, OperationKind::CallStructural { .. }) {
        return Err("theorem supply names no exact declared call");
    }
    let (callee, actuals) = (invocation.callee, invocation.erased_proof_arguments);
    let callee = module
        .machine(callee)
        .ok_or("theorem supply has no callee")?;
    let parameter =
        terminal_semantics::theorems::parameter(module, callee.id, citation.proof_position)?;
    Ok(TheoremCitationContext {
        owner,
        callee,
        parameter,
        actuals,
    })
}

struct CarrierLookup<'a> {
    carriers: &'a [terminal_psi::TerminalMathematicalCarrier],
    sorted: bool, // True only when `len > 8` and sorted by `type_identity`; enables `partition_point` lookup.
}

impl<'a> CarrierLookup<'a> {
    fn new(module: &'a TerminalModule) -> Self {
        let carriers = module.types.mathematical_carriers.as_slice();
        let sorted = carriers.len() > 8 && carriers.is_sorted_by_key(|row| row.type_identity);
        Self { carriers, sorted }
    }

    #[inline]
    fn find(
        &self,
        type_identity: terminal_psi::TerminalIdentityIndex,
    ) -> Option<&'a terminal_psi::TerminalMathematicalCarrier> {
        if self.sorted {
            let carrier_index = self
                .carriers
                .partition_point(|row| row.type_identity < type_identity);
            self.carriers
                .get(carrier_index)
                .filter(|row| row.type_identity == type_identity)
        } else {
            self.carriers
                .iter()
                .find(|row| row.type_identity == type_identity)
        }
    }
}

/// Return the proof that the recorded source actually supplies. Callers may
/// install it during checking, or compare it with received artifact bytes.
pub fn theorem_citation_actual(
    module: &TerminalModule,
    citation: &TheoremCitation,
    budget: &mut Budget,
) -> Result<ProofTerm, &'static str> {
    let context = theorem_citation_context(module, citation)?;
    let carriers = CarrierLookup::new(module);
    theorem_citation_actual_with_context(module, citation, &context, &carriers, budget)
}

fn theorem_citation_actual_with_context(
    module: &TerminalModule,
    citation: &TheoremCitation,
    context: &TheoremCitationContext<'_>,
    carriers: &CarrierLookup<'_>,
    budget: &mut Budget,
) -> Result<ProofTerm, &'static str> {
    let expected = &context.callee.contract.erased_proof_formals[citation.proof_position as usize];
    let carrier = carriers
        .find(expected.type_identity)
        .ok_or("theorem supply has no expected mathematical carrier")?;
    match citation.source {
        TheoremSource::Formal(position) => {
            if !citation.instantiation.is_empty() {
                return Err("forwarded theorem acquired an instantiation");
            }
            validate_forwarded_theorem(
                module,
                citation,
                context,
                carriers,
                position,
                &carrier.carrier_key,
            )?;
            Ok(ProofTerm::InvocationFormal { position })
        }
        TheoremSource::Named(source) => {
            let allowance = budget.remaining();
            let supplied = module
                .machine(source)
                .ok_or("cited theorem has no independently checked source machine")?;
            for (position, supply) in citation.instantiation.iter().enumerate() {
                validate_instantiation(
                    module,
                    carriers,
                    context.owner,
                    source,
                    position,
                    supply,
                    |expected, key| {
                        named_supply(module, expected, key, supply, &mut Budget::new(allowance))
                    },
                )?;
            }
            let formals = terminal_semantics::theorems::proof_formal_contracts(module, source)?;
            let theorem = terminal_semantics::theorems::denote_citation(
                module,
                &context.parameter.contract,
                supplied,
                &formals,
                citation.instantiation.len(),
                &citation.derivations,
                &mut Budget::new(allowance),
            )?;
            let actual_key = crate::theorem_implication_key(
                &theorem.denotation.arena,
                &theorem.denotation.proof_evidence,
            )
            .map_err(|_| "cited theorem has no canonical mathematical type")?;
            if actual_key != carrier.carrier_key {
                return Err("cited theorem proves another complete implication");
            }
            let proof_evidence = crate::encode_mathematical_proof_evidence(
                &theorem.denotation.arena,
                &theorem.denotation.proof_evidence,
            )
            .map_err(|_| "cited theorem has no canonical mathematical proof evidence")?;
            let type_identity = module
                .identities
                .text(expected.type_identity)
                .filter(|name| !name.is_empty())
                .ok_or("theorem type has no exact source identity")?
                .into();
            Ok(ProofTerm::Mathematical {
                type_identity,
                proof_evidence,
            })
        }
    }
}

fn validate_forwarded_theorem(
    module: &TerminalModule,
    citation: &TheoremCitation,
    context: &TheoremCitationContext<'_>,
    carriers: &CarrierLookup<'_>,
    position: u32,
    expected_key: &[u8],
) -> Result<(), &'static str> {
    if !citation.derivations.is_empty() {
        return Err("forwarded theorem acquired an unrelated derivation");
    }
    terminal_semantics::theorems::parameter(module, context.owner.id, position)?;
    let source = context
        .owner
        .contract
        .erased_proof_formals
        .get(position as usize)
        .ok_or("forwarded theorem has no exact invocation formal")?;
    let source_carrier = carriers
        .find(source.type_identity)
        .ok_or("forwarded theorem lost its mathematical type")?;
    if source_carrier.carrier_key != expected_key {
        return Err("forwarded theorem has another complete implication");
    }
    Ok(())
}

/// Explicitly verify each carried derivation against its source and complete
/// implication. This entails a kernel check and cannot grant execution authority.
pub fn validate_theorem_evidence(
    module: &TerminalModule,
    budget: &mut Budget,
) -> Result<(), &'static str> {
    let contexts = validate_theorem_supply_sites_collecting(module, true)?;
    let carriers = CarrierLookup::new(module);
    let allowance = budget.remaining();
    for (citation, context) in module.proofs.theorem_citations.iter().zip(&contexts) {
        let actual = context
            .actuals
            .get(citation.proof_position as usize)
            .ok_or("call lost an explicit theorem argument")?;
        if *actual
            != theorem_citation_actual_with_context(
                module,
                citation,
                context,
                &carriers,
                &mut Budget::new(allowance),
            )?
        {
            return Err("theorem argument differs from its checked source derivation");
        }
    }
    for application in &module.proofs.theorem_applications {
        validate_application_supplies(module, &carriers, application, |expected, key, supply| {
            named_supply(module, expected, key, supply, &mut Budget::new(allowance))
        })?;
    }
    Ok(())
}

/// Check the complete invocation roster independently of theorem derivation.
pub fn find_logical_callee<'a>(
    logical_callees: &[&'a terminal_psi::TerminalMachine],
    callee: semantic_vocabulary::MachineId,
) -> Option<&'a terminal_psi::TerminalMachine> {
    let first = *logical_callees.first()?;
    if callee <= first.id {
        return (callee == first.id).then_some(first);
    }
    let last_index = logical_callees.len() - 1;
    let last = logical_callees[last_index];
    if callee >= last.id {
        return (callee == last.id).then_some(last);
    }
    if last_index <= 1 {
        return None;
    }
    if let Some(slot) = callee
        .get()
        .checked_sub(1)
        .and_then(|slot| usize::try_from(slot).ok())
        && let Some(&candidate) = logical_callees.get(slot)
        && candidate.id == callee
    {
        return Some(candidate);
    }
    if let Some(offset) = callee
        .get()
        .checked_sub(first.id.get())
        .and_then(|slot| usize::try_from(slot).ok())
        && let Some(&candidate) = logical_callees.get(offset)
        && candidate.id == callee
    {
        return Some(candidate);
    }
    logical_callees[1..last_index]
        .binary_search_by_key(&callee, |machine| machine.id)
        .ok()
        .map(|index| logical_callees[1 + index])
}

fn equal_range_by_key<T, K: Ord>(rows: &[T], target: K, key: impl Fn(&T) -> K) -> &[T] {
    let Some(first) = rows.first() else {
        return &[];
    };
    let first_key = key(first);
    if target < first_key {
        return &[];
    }
    let last_index = rows.len() - 1;
    let last_key = key(&rows[last_index]);
    if target > last_key {
        return &[];
    }
    if target == first_key {
        if target == last_key {
            return rows;
        }
        if key(&rows[1]) != target {
            return &rows[..1];
        }
        let count = 2 + rows[2..last_index].partition_point(|row| key(row) == target);
        return &rows[..count];
    }
    if last_index <= 1 {
        return if target == last_key { &rows[1..2] } else { &[] };
    }
    let start = 1 + rows[1..last_index].partition_point(|row| key(row) < target);
    if target == last_key {
        return &rows[start..];
    }
    let tail = &rows[start..];
    if key(&tail[0]) != target {
        return &[];
    }
    if key(&tail[1]) != target {
        return &tail[..1];
    }
    let count = 2 + tail[2..tail.len() - 1].partition_point(|row| key(row) == target);
    &tail[..count]
}

fn citations_for_site(
    rows: &[TheoremCitation],
    site: (semantic_vocabulary::MachineId, InvocationSite),
) -> &[TheoremCitation] {
    equal_range_by_key(rows, site, |row| (row.machine, row.site))
}

fn rows_for_machine<T>(
    rows: &[T],
    machine: semantic_vocabulary::MachineId,
    key: impl Fn(&T) -> semantic_vocabulary::MachineId,
) -> &[T] {
    equal_range_by_key(rows, machine, key)
}

pub fn validate_theorem_supply_sites(module: &TerminalModule) -> Result<(), &'static str> {
    validate_theorem_supply_sites_collecting(module, false)?;
    Ok(())
}

fn validate_theorem_supply_sites_collecting<'a>(
    module: &'a TerminalModule,
    collect_contexts: bool,
) -> Result<Vec<TheoremCitationContext<'a>>, &'static str> {
    let mut contexts = if collect_contexts {
        Vec::with_capacity(module.proofs.theorem_citations.len())
    } else {
        Vec::new()
    };
    let mut previous = None;
    for citation in &module.proofs.theorem_citations {
        let key = (citation.machine, citation.site, citation.proof_position);
        if previous.is_some_and(|previous| previous >= key) {
            return Err("theorem supplies are duplicated or unordered");
        }
        previous = Some(key);
        let context = theorem_citation_context(module, citation)?;
        context
            .actuals
            .get(citation.proof_position as usize)
            .ok_or("call lost an explicit theorem argument")?;
        if collect_contexts {
            contexts.push(context);
        }
    }
    let mut logical_callees: Vec<_> = module
        .machines
        .iter()
        .filter(|machine| {
            machine.contract.erased_proof_formals.iter().any(|formal| {
                matches!(
                    formal.source,
                    terminal_psi::ProofFormalSource::GenericParameter(_)
                )
            })
        })
        .collect();
    if logical_callees.is_empty() {
        return Ok(contexts);
    }
    if logical_callees.len() > 1 && !logical_callees.is_sorted_by_key(|machine| machine.id) {
        logical_callees.sort_unstable_by_key(|machine| machine.id);
    }
    for owner in &module.machines {
        for invocation in owner.module_invocations() {
            let Some(callee) = find_logical_callee(&logical_callees, invocation.inputs.callee)
            else {
                continue;
            };
            if invocation.inputs.erased_proof_arguments.len()
                != callee.contract.erased_proof_formals.len()
            {
                return Err("call lost its complete proof argument telescope");
            }
            let site = (owner.id, invocation.site);
            let citations = citations_for_site(&module.proofs.theorem_citations, site);
            let logical_positions = callee
                .contract
                .erased_proof_formals
                .iter()
                .enumerate()
                .filter_map(|(position, formal)| {
                    matches!(
                        formal.source,
                        terminal_psi::ProofFormalSource::GenericParameter(_)
                    )
                    .then_some(position)
                });
            if !citations
                .iter()
                .map(|row| row.proof_position as usize)
                .eq(logical_positions)
            {
                return Err("call lost the exact source of a proof argument");
            }
        }
    }
    Ok(contexts)
}

/// Validate the lowered source's correspondence between a declared implication
/// and its independent mathematical type before the checker uses it.
pub fn validate_theorem_parameters(module: &TerminalModule) -> Result<(), &'static str> {
    let sums = terminal_semantics::theorems::module_sums(module);
    validate_parameters_with(module, |contract, stored| {
        let expected =
            terminal_semantics::theorems::contract_type(contract, &sums, &mut Budget::default())?;
        let key = crate::theorem_implication_key(
            &expected.arena,
            &mathematical_kernel::MathematicalProofEvidence {
                signature: expected.signature,
                level_arity: 0,
                context: Vec::new(),
                term: expected.ty,
                expected: expected.ty,
            },
        )
        .map_err(|_| "logical parameter has no canonical mathematical type")?;
        if key != stored {
            return Err("logical parameter differs from its complete aliased implication");
        }
        Ok(())
    })
}

/// Read the recorded type, proof source, ordered judgments and the exact type
/// carried by the actual. The host separately authorizes these precise bytes.
pub(crate) fn validate_received_theorems(module: &TerminalModule) -> Result<(), &'static str> {
    validate_parameters_with(module, |contract, stored| {
        terminal_semantics::theorems::contract_subjects(contract)?;
        let decoded = crate::decode_mathematical_proof_evidence(stored)
            .map_err(|_| "logical parameter has no canonical mathematical type")?;
        if decoded.proof_evidence.level_arity != 0
            || !decoded.proof_evidence.context.is_empty()
            || crate::theorem_implication_key(&decoded.arena, &decoded.proof_evidence)
                .map_err(|_| "logical parameter key has an invalid dependency")?
                != stored
        {
            return Err("logical parameter has a noncanonical or open mathematical type");
        }
        Ok(())
    })?;
    let contexts = validate_theorem_supply_sites_collecting(module, true)?;
    let carriers = CarrierLookup::new(module);
    for (citation, context) in module.proofs.theorem_citations.iter().zip(&contexts) {
        let expected =
            &context.callee.contract.erased_proof_formals[citation.proof_position as usize];
        let carrier = carriers
            .find(expected.type_identity)
            .ok_or("theorem supply has no expected mathematical carrier")?;
        let actual = context
            .actuals
            .get(citation.proof_position as usize)
            .ok_or("call lost an explicit theorem argument")?;
        match (citation.source, actual) {
            (TheoremSource::Formal(source), ProofTerm::InvocationFormal { position })
                if source == *position && citation.instantiation.is_empty() =>
            {
                validate_forwarded_theorem(
                    module,
                    citation,
                    context,
                    &carriers,
                    source,
                    &carrier.carrier_key,
                )?;
            }
            (
                TheoremSource::Named(source),
                ProofTerm::Mathematical {
                    type_identity,
                    proof_evidence,
                },
            ) => {
                let supplied = module
                    .machine(source)
                    .ok_or("cited theorem has no source machine")?;
                for (position, supply) in citation.instantiation.iter().enumerate() {
                    validate_instantiation(
                        module,
                        &carriers,
                        context.owner,
                        source,
                        position,
                        supply,
                        |expected, _| recorded_supply(module, expected, supply),
                    )?;
                }
                let formals = terminal_semantics::theorems::proof_formal_contracts(module, source)?;
                let goals = terminal_semantics::theorems::recorded_citation_goals(
                    module,
                    &context.parameter.contract,
                    supplied,
                    &formals,
                    citation.instantiation.len(),
                )?;
                recorded_roles(&citation.derivations, goals)?;
                let decoded = crate::decode_mathematical_proof_evidence(proof_evidence)
                    .map_err(|_| "theorem supply has no canonical mathematical proof evidence")?;
                if module.identities.text(expected.type_identity) != Some(type_identity.as_ref())
                    || decoded.proof_evidence.level_arity != 0
                    || !decoded.proof_evidence.context.is_empty()
                    || crate::theorem_implication_key(&decoded.arena, &decoded.proof_evidence)
                        .map_err(|_| "theorem supply has an invalid type dependency")?
                        != carrier.carrier_key
                {
                    return Err("theorem supply has another mathematical carrier");
                }
            }
            _ => return Err("theorem argument differs from its recorded source"),
        }
    }
    for application in &module.proofs.theorem_applications {
        validate_application_supplies(module, &carriers, application, |expected, _, supply| {
            recorded_supply(module, expected, supply)
        })?;
    }
    Ok(())
}

fn validate_parameters_with(
    module: &TerminalModule,
    check_carrier: impl Fn(&terminal_psi::TheoremContract, &[u8]) -> Result<(), &'static str>,
) -> Result<(), &'static str> {
    if module.proofs.theorem_parameters.windows(2).any(|pair| {
        (pair[0].machine, pair[0].proof_position) >= (pair[1].machine, pair[1].proof_position)
    }) {
        return Err("logical parameters are duplicated or unordered");
    }
    let carriers = CarrierLookup::new(module);
    for row in &module.proofs.theorem_parameters {
        let parameter =
            terminal_semantics::theorems::parameter(module, row.machine, row.proof_position)?;
        let owner = module
            .machine(row.machine)
            .ok_or("logical parameter has no owning machine")?;
        let formal = &owner.contract.erased_proof_formals[row.proof_position as usize];
        let carrier = carriers
            .find(formal.type_identity)
            .ok_or("logical parameter has no retained mathematical carrier")?;
        if !module
            .identities
            .text(formal.type_identity)
            .is_some_and(|text| !text.is_empty())
        {
            return Err("logical parameter has no exact type identity");
        }
        check_carrier(&parameter.contract, &carrier.carrier_key)?;
    }
    let parameter_rows = &module.proofs.theorem_parameters;
    for machine in &module.machines {
        let mut logical = 0;
        let mut previous = None;
        for (position, formal) in machine.contract.erased_proof_formals.iter().enumerate() {
            if let terminal_psi::ProofFormalSource::GenericParameter(source) = formal.source {
                if previous.is_some_and(|previous| previous >= source) {
                    return Err("logical header positions are duplicated or unordered");
                }
                previous = Some(source);
                let position =
                    u32::try_from(position).map_err(|_| "logical parameter position overflow")?;
                terminal_semantics::theorems::parameter(module, machine.id, position)?;
                logical += 1;
            }
        }
        let recorded = rows_for_machine(parameter_rows, machine.id, |row| row.machine).len();
        if recorded != logical {
            return Err("logical header lost or added a proof parameter");
        }
    }
    let mut previous = None;
    for row in &module.proofs.theorem_applications {
        if previous.is_some_and(|previous| previous >= (row.machine, row.edge)) {
            return Err("logical applications are duplicated or unordered");
        }
        previous = Some((row.machine, row.edge));
        let owner = module
            .machine(row.machine)
            .ok_or("logical application has no owner")?;
        terminal_semantics::theorems::application(module, owner, row)?;
    }
    let application_rows = &module.proofs.theorem_applications;
    if !application_rows.is_empty() {
        for machine in &module.machines {
            let machine_applications =
                rows_for_machine(application_rows, machine.id, |row| row.machine);
            if !machine_applications.is_empty() {
                validate_application_subjects(machine, machine_applications)?;
            }
        }
    }
    Ok(())
}

fn find_scalar_declaration(
    declarations: &[(
        semantic_vocabulary::ValueId,
        semantic_vocabulary::ScalarType,
        semantic_vocabulary::BlockId,
    )],
    value: semantic_vocabulary::ValueId,
) -> Option<(
    semantic_vocabulary::ValueId,
    semantic_vocabulary::ScalarType,
    semantic_vocabulary::BlockId,
)> {
    let &first = declarations.first()?;
    if value <= first.0 {
        return (value == first.0).then_some(first);
    }
    let last_index = declarations.len() - 1;
    let last = declarations[last_index];
    if value >= last.0 {
        return (value == last.0).then_some(last);
    }
    if last_index <= 1 {
        return None;
    }
    if let Some(slot) = value
        .get()
        .checked_sub(1)
        .and_then(|slot| usize::try_from(slot).ok())
        && let Some(&candidate) = declarations.get(slot)
        && candidate.0 == value
    {
        return Some(candidate);
    }
    if let Some(offset) = value
        .get()
        .checked_sub(first.0.get())
        .and_then(|slot| usize::try_from(slot).ok())
        && let Some(&candidate) = declarations.get(offset)
        && candidate.0 == value
    {
        return Some(candidate);
    }
    declarations[1..last_index]
        .binary_search_by_key(&value, |(id, ..)| *id)
        .ok()
        .map(|index| declarations[1 + index])
}

/// Logical operands are absent from executable opcodes, so their received IDs
/// need the same declared carrier and control-flow availability as runtime IDs.
fn validate_application_subjects(
    machine: &terminal_psi::TerminalMachine,
    applications: &[terminal_psi::TheoremApplication],
) -> Result<(), &'static str> {
    use semantic_vocabulary::ScalarTerm;
    if applications.is_empty() {
        return Ok(());
    }
    let declaration_capacity = machine.parameters.len()
        + machine.contract.erased_scalar_formals.len()
        + machine
            .blocks
            .iter()
            .map(|block| {
                block.parameters.len()
                    + block
                        .operations
                        .iter()
                        .filter(|operation| operation.result.scalar_ref().is_some())
                        .count()
            })
            .sum::<usize>();
    let mut declarations = Vec::with_capacity(declaration_capacity);
    declarations.extend(
        machine
            .parameters
            .iter()
            .chain(&machine.contract.erased_scalar_formals)
            .map(|value| (value.id, value.scalar_type, machine.entry)),
    );
    for block in &machine.blocks {
        declarations.extend(
            block
                .parameters
                .iter()
                .map(|value| (value.id, value.scalar_type, block.id)),
        );
        declarations.extend(block.operations.iter().filter_map(|operation| {
            let value = operation.result.scalar_ref()?;
            Some((value.id, value.scalar_type, block.id))
        }));
    }
    if declarations.len() > 1 {
        if !declarations.is_sorted_by_key(|(value, ..)| *value) {
            declarations.sort_unstable_by_key(|(value, ..)| *value);
        }
        if declarations.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err("logical subjects have ambiguous scalar declarations");
        }
    }
    let dominators = terminal_semantics::control_graph::checked_dominators(machine)
        .map_err(|_| "logical application has a malformed control graph")?;
    for application in applications {
        let source = machine
            .blocks
            .iter()
            .find(|block| {
                matches!(
                    block.terminator, terminal_psi::Terminator::Jump { edge, target, .. }
                    if edge == application.edge && target == application.successor
                )
            })
            .ok_or("logical application has no source block")?;
        for argument in &application.arguments {
            let ScalarTerm::Value {
                id: value,
                scalar_type,
            } = argument
            else {
                continue;
            };
            let row = find_scalar_declaration(&declarations, *value)
                .ok_or("logical subject has no declared fixed scalar")?;
            if row.1 != *scalar_type || !dominators.dominates(row.2, source.id) {
                return Err(
                    "logical subject has another carrier or is unavailable before its application",
                );
            }
        }
    }
    Ok(())
}

/// The recorded derivations keep their roles and declared judgments.
fn recorded_roles(
    derivations: &[terminal_psi::ProofEvidenceEnvelope],
    goals: [semantic_vocabulary::Proposition; 3],
) -> Result<(), &'static str> {
    if derivations.len() != goals.len()
        || derivations
            .iter()
            .zip(goals)
            .enumerate()
            .any(|(index, (derivation, goal))| {
                derivation.identity.get() != index as u64 + 1
                    || derivation.proof_system_marker != terminal_psi::ProofSystemMarker::CURRENT
                    || derivation.proof.conclusion != goal
            })
    {
        return Err("theorem derivation lost its declared judgment or role");
    }
    Ok(())
}

/// One supply for the cited machine's own proof formal at `position`. It answers
/// that formal's alias: a forwarded formal of the citing machine must state the
/// same implication and carry no derivation, and a named supply is handed to
/// `check` with the alias contract and its expected implication key.
fn validate_instantiation(
    module: &TerminalModule,
    carriers: &CarrierLookup<'_>,
    owner: &terminal_psi::TerminalMachine,
    cited: semantic_vocabulary::MachineId,
    position: usize,
    supply: &terminal_psi::TheoremInstantiation,
    check: impl FnOnce(&terminal_psi::TheoremContract, &[u8]) -> Result<(), &'static str>,
) -> Result<(), &'static str> {
    let position = u32::try_from(position).map_err(|_| "theorem instantiation overflow")?;
    let parameter = terminal_semantics::theorems::parameter(module, cited, position)?;
    let cited_machine = module
        .machine(cited)
        .ok_or("instantiated theorem has no source machine")?;
    let key = carrier_key(
        carriers,
        &cited_machine.contract.erased_proof_formals[position as usize],
    )?;
    match supply.source {
        TheoremSource::Formal(source) => {
            if !supply.derivations.is_empty() {
                return Err("forwarded theorem acquired an unrelated derivation");
            }
            terminal_semantics::theorems::parameter(module, owner.id, source)?;
            let formal = owner
                .contract
                .erased_proof_formals
                .get(source as usize)
                .ok_or("forwarded theorem has no exact invocation formal")?;
            if carrier_key(carriers, formal)? != key {
                return Err("forwarded theorem has another complete implication");
            }
            Ok(())
        }
        TheoremSource::Named(inner) => {
            if inner == cited {
                return Err("an instantiated theorem cannot supply its own proof formal");
            }
            check(&parameter.contract, key)
        }
    }
}

fn carrier_key<'a>(
    carriers: &CarrierLookup<'a>,
    formal: &terminal_psi::ErasedProofFormal,
) -> Result<&'a [u8], &'static str> {
    carriers
        .find(formal.type_identity)
        .map(|row| row.carrier_key.as_slice())
        .ok_or("theorem formal has no mathematical carrier")
}

/// A named theorem supplied for `expected` replays its three derivations and
/// must prove exactly the implication `key` names.
fn named_supply(
    module: &TerminalModule,
    expected: &terminal_psi::TheoremContract,
    key: &[u8],
    supply: &terminal_psi::TheoremInstantiation,
    budget: &mut Budget,
) -> Result<(), &'static str> {
    let TheoremSource::Named(inner) = supply.source else {
        return Ok(());
    };
    let machine = module
        .machine(inner)
        .ok_or("instantiating theorem has no source machine")?;
    let formals = terminal_semantics::theorems::proof_formal_contracts(module, inner)?;
    let theorem = terminal_semantics::theorems::denote_citation(
        module,
        expected,
        machine,
        &formals,
        0,
        &supply.derivations,
        budget,
    )?;
    if crate::theorem_implication_key(
        &theorem.denotation.arena,
        &theorem.denotation.proof_evidence,
    )
    .map_err(|_| "instantiating theorem has no canonical mathematical type")?
        != key
    {
        return Err("instantiating theorem proves another complete implication");
    }
    Ok(())
}

/// A named theorem supplied for `expected` keeps its derivations' roles.
fn recorded_supply(
    module: &TerminalModule,
    expected: &terminal_psi::TheoremContract,
    supply: &terminal_psi::TheoremInstantiation,
) -> Result<(), &'static str> {
    let TheoremSource::Named(inner) = supply.source else {
        return Ok(());
    };
    let machine = module
        .machine(inner)
        .ok_or("instantiating theorem has no source machine")?;
    let formals = terminal_semantics::theorems::proof_formal_contracts(module, inner)?;
    let goals = terminal_semantics::theorems::recorded_citation_goals(
        module, expected, machine, &formals, 0,
    )?;
    recorded_roles(&supply.derivations, goals)
}

/// The canonical identity of a contract's complete implication.
fn implication_key(
    module: &TerminalModule,
    contract: &terminal_psi::TheoremContract,
) -> Result<Vec<u8>, &'static str> {
    let expected = terminal_semantics::theorems::contract_type(
        contract,
        &terminal_semantics::theorems::module_sums(module),
        &mut Budget::default(),
    )?;
    crate::theorem_implication_key(
        &expected.arena,
        &mathematical_kernel::MathematicalProofEvidence {
            signature: expected.signature,
            level_arity: 0,
            context: Vec::new(),
            term: expected.ty,
            expected: expected.ty,
        },
    )
    .map_err(|_| "logical contract has no canonical mathematical type")
}

/// The proofs an application gives its contract's own proof parameters,
/// such as `inner` in `Step::<inner>(n)`. A forwarded formal of the owner
/// must state the same implication; a named one is handed to `check`.
fn validate_application_supplies(
    module: &TerminalModule,
    carriers: &CarrierLookup<'_>,
    application: &terminal_psi::TheoremApplication,
    mut check: impl FnMut(
        &terminal_psi::TheoremContract,
        &[u8],
        &terminal_psi::TheoremInstantiation,
    ) -> Result<(), &'static str>,
) -> Result<(), &'static str> {
    let owner = module
        .machine(application.machine)
        .ok_or("logical application has no owner")?;
    let applied =
        terminal_semantics::theorems::applied(module, application.machine, application.source)?;
    if applied.proof_parameters.len() != application.instantiation.len() {
        return Err("logical use needs one proof for each of its contract's own proof parameters");
    }
    if application.instantiation.is_empty() {
        return Ok(());
    }
    for (expected, supply) in applied
        .proof_parameters
        .iter()
        .zip(&application.instantiation)
    {
        let key = implication_key(module, expected)?;
        match supply.source {
            TheoremSource::Formal(source) => {
                if !supply.derivations.is_empty() {
                    return Err("forwarded theorem acquired an unrelated derivation");
                }
                terminal_semantics::theorems::parameter(module, owner.id, source)?;
                let formal = owner
                    .contract
                    .erased_proof_formals
                    .get(source as usize)
                    .ok_or("forwarded theorem has no exact invocation formal")?;
                if carrier_key(carriers, formal)? != key.as_slice() {
                    return Err("forwarded theorem has another complete implication");
                }
            }
            TheoremSource::Named(_) => check(expected, &key, supply)?,
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::CarrierLookup;
    use terminal_psi::{TerminalIdentityIndex, TerminalMathematicalCarrier};

    #[test]
    fn carrier_lookup_uses_binary_search_when_sorted_and_falls_back_when_unsorted() {
        let sorted_rows: Vec<TerminalMathematicalCarrier> = (0..16u32)
            .map(|index| TerminalMathematicalCarrier {
                type_identity: TerminalIdentityIndex(index * 3 + 1),
                carrier_key: vec![index as u8],
            })
            .collect();
        let lookup = CarrierLookup {
            carriers: &sorted_rows,
            sorted: sorted_rows.len() > 8 && sorted_rows.is_sorted_by_key(|row| row.type_identity),
        };
        assert!(lookup.sorted);
        assert_eq!(
            lookup
                .find(TerminalIdentityIndex(1))
                .map(|row| row.carrier_key.as_slice()),
            Some(&[0u8][..])
        );
        assert_eq!(
            lookup
                .find(TerminalIdentityIndex(46))
                .map(|row| row.carrier_key.as_slice()),
            Some(&[15u8][..])
        );
        assert!(lookup.find(TerminalIdentityIndex(2)).is_none());

        // Duplicate keys return the first matching row, matching `Iterator::find`.
        let mut with_dup = sorted_rows.clone();
        with_dup[5].type_identity = with_dup[4].type_identity;
        let dup_lookup = CarrierLookup {
            carriers: &with_dup,
            sorted: with_dup.len() > 8 && with_dup.is_sorted_by_key(|row| row.type_identity),
        };
        assert!(dup_lookup.sorted);
        assert_eq!(
            dup_lookup
                .find(with_dup[4].type_identity)
                .map(|row| row.carrier_key.as_slice()),
            Some(&[4u8][..])
        );

        // Unsorted carriers fall back to linear scan without failing to find entries.
        let mut unsorted = sorted_rows;
        unsorted.swap(0, 15);
        let unsorted_lookup = CarrierLookup {
            carriers: &unsorted,
            sorted: unsorted.len() > 8 && unsorted.is_sorted_by_key(|row| row.type_identity),
        };
        assert!(!unsorted_lookup.sorted);
        assert_eq!(
            unsorted_lookup
                .find(TerminalIdentityIndex(1))
                .map(|row| row.carrier_key.as_slice()),
            Some(&[0u8][..])
        );
        assert_eq!(
            unsorted_lookup
                .find(TerminalIdentityIndex(46))
                .map(|row| row.carrier_key.as_slice()),
            Some(&[15u8][..])
        );
    }

    #[test]
    fn rejects_invoke_no_normal_and_call_structural_to_logical_callee_without_citation() {
        use crate::semantic_module::entry_tests::unit_machine;
        use semantic_vocabulary::{EdgeId, MachineId, OperationId, ProofTerm};
        use terminal_psi::{
            ErasedProofFormal, Operation, OperationKind, OperationResult, ProofFormalSource,
            TerminalModule, Terminator,
        };

        let mut callee = unit_machine(MachineId::new(1).unwrap());
        callee
            .contract
            .erased_proof_formals
            .push(ErasedProofFormal {
                type_identity: TerminalIdentityIndex(1),
                source: ProofFormalSource::GenericParameter(0),
            });

        let mut invoke_no_normal_caller = unit_machine(MachineId::new(2).unwrap());
        invoke_no_normal_caller.blocks[0].terminator = Terminator::InvokeNoNormal {
            edge: EdgeId::new(1).unwrap(),
            static_reach_binding: None,
            required_contract: None,
            callee: callee.id,
            arguments: Vec::new(),
            erased_arguments: Vec::new(),
            erased_proof_arguments: vec![ProofTerm::InvocationFormal { position: 0 }],
            structural_arguments: Vec::new(),
            claim_transfers: Vec::new(),
            requirement_obligations: Vec::new(),
            crash_continuations: Vec::new(),
        };
        let mut module = TerminalModule::declarations();
        module.machines = vec![callee.clone(), invoke_no_normal_caller];
        assert_eq!(
            super::validate_theorem_supply_sites(&module),
            Err("call lost the exact source of a proof argument")
        );

        let mut call_structural_caller = unit_machine(MachineId::new(3).unwrap());
        call_structural_caller.blocks[0].operations.push(Operation {
            id: OperationId::new(1).unwrap(),
            static_reach_binding: None,
            required_contract: None,
            suspension_crossing: None,
            kind: OperationKind::CallStructural {
                callee: callee.id,
                structural_arguments: Vec::new(),
                claim_transfers: Vec::new(),
                requirement_obligations: Vec::new(),
                crash_continuations: Vec::new(),
                selected_evidence: Vec::new(),
            },
            result: OperationResult::Unit,
        });
        let mut call_structural_module = TerminalModule::declarations();
        call_structural_module.machines = vec![callee, call_structural_caller];
        assert_eq!(
            super::validate_theorem_supply_sites(&call_structural_module),
            Err("call lost its complete proof argument telescope")
        );
    }

    #[test]
    fn validate_theorem_evidence_rejects_empty_instantiation_for_higher_order_application() {
        use crate::semantic_module::entry_tests::unit_machine;
        use semantic_vocabulary::{BlockId, EdgeId, MachineId, Proposition};
        use terminal_psi::{
            ErasedProofFormal, ProofFormalSource, TerminalModule, TheoremApplication,
            TheoremContract, TheoremParameter, TheoremSource,
        };

        let nested_contract = TheoremContract {
            parameters: Vec::new(),
            data_subjects: Vec::new(),
            requires: vec![Proposition::Truth],
            ensures: vec![Proposition::Truth],
            proof_parameters: Vec::new(),
        };
        let higher_order_contract = TheoremContract {
            parameters: Vec::new(),
            data_subjects: Vec::new(),
            requires: vec![Proposition::Truth],
            ensures: vec![Proposition::Truth],
            proof_parameters: vec![nested_contract.clone()],
        };

        let mut owner = unit_machine(MachineId::new(1).unwrap());
        owner.contract.erased_proof_formals.push(ErasedProofFormal {
            type_identity: TerminalIdentityIndex(1),
            source: ProofFormalSource::GenericParameter(0),
        });

        // Positive case: first-order contract with empty instantiation passes validate_theorem_evidence.
        let mut first_order_module = TerminalModule::declarations();
        first_order_module.machines = vec![owner.clone()];
        first_order_module
            .proofs
            .theorem_parameters
            .push(TheoremParameter {
                machine: owner.id,
                proof_position: 0,
                contract: nested_contract,
            });
        first_order_module
            .proofs
            .theorem_applications
            .push(TheoremApplication {
                machine: owner.id,
                edge: EdgeId::new(1).unwrap(),
                successor: BlockId::new(1).unwrap(),
                source: TheoremSource::Formal(0),
                arguments: Vec::new(),
                data_arguments: Vec::new(),
                requirements: Vec::new(),
                instantiation: Vec::new(),
            });
        assert!(
            super::validate_theorem_evidence(
                &first_order_module,
                &mut mathematical_kernel::Budget::default(),
            )
            .is_ok()
        );

        // Negative case: higher-order contract requiring a proof parameter cannot pass with empty instantiation.
        let mut higher_order_module = first_order_module;
        higher_order_module.proofs.theorem_parameters[0].contract = higher_order_contract;
        assert_eq!(
            super::validate_theorem_evidence(
                &higher_order_module,
                &mut mathematical_kernel::Budget::default(),
            ),
            Err("logical use needs one proof for each of its contract's own proof parameters")
        );
    }
}
