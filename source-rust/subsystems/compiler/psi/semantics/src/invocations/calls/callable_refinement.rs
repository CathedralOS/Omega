// Derives ordered contract-refinement implication goals in one positional formal namespace and verifies retained proof evidence and callable result refinements.

use crate::descriptors::row_source::DescriptorRowSource;
use semantic_vocabulary::{
    CallableContractId, CrashCause, MachineId, Proposition, PropositionId, ScalarTerm,
};
use terminal_psi::{
    CrashRouteGuard, EvidenceArgumentSubject, EvidenceCallableOwner, EvidenceContractLane,
    EvidenceContractLaneKind, TerminalMachineResult, TerminalModule,
};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum CallableRefinementGoalKind {
    Input,
    NormalOutput,
    GuardedOutput {
        guard: terminal_psi::OutcomeSpecificGuard,
        position: u32,
    },
    Crash {
        cause: CrashCause,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallableRefinementGoal {
    pub kind: CallableRefinementGoalKind,
    pub proposition: Proposition,
}

pub(crate) fn conjunction(values: impl IntoIterator<Item = Proposition>) -> Proposition {
    let mut values = values.into_iter().collect::<Vec<_>>();
    if values.len() > 1 && !values.windows(2).all(|pair| pair[0] < pair[1]) {
        values.sort_unstable();
        values.dedup();
    }
    match values.len() {
        0 => Proposition::Truth,
        1 => values.pop().expect("one conjunct"),
        _ => Proposition::Conjunction(values),
    }
}

fn disjunction(values: impl IntoIterator<Item = Proposition>) -> Proposition {
    let mut values = values.into_iter().collect::<Vec<_>>();
    if values.len() > 1 && !values.windows(2).all(|pair| pair[0] < pair[1]) {
        values.sort_unstable();
        values.dedup();
    }
    match values.len() {
        0 => Proposition::Falsehood,
        1 => values.pop().expect("one disjunct"),
        _ => Proposition::Disjunction(values),
    }
}

fn implication(premise: Proposition, conclusion: Proposition) -> Proposition {
    Proposition::Implication {
        premise: Box::new(premise),
        conclusion: Box::new(conclusion),
    }
}

const ATOM_CORRESPONDENCE_INLINE_LIMIT: usize = 16;
const EMPTY_REFINEMENT_SLOT: u32 = u32::MAX;

fn encode_refinement_slot(entry_index: usize) -> u32 {
    u32::try_from(entry_index)
        .ok()
        .filter(|&slot| slot != EMPTY_REFINEMENT_SLOT)
        .expect("refinement table entry index fits in u32 slot")
}

fn hash_proposition_id(id: PropositionId) -> u64 {
    use std::hash::BuildHasher as _;
    arena::BuildIndexHasher.hash_one(id)
}

#[derive(Default)]
struct AtomCorrespondenceTable {
    entries: Vec<(PropositionId, PropositionId)>, // `(source_atom, target_atom)` pairs; scanned linearly up to `ATOM_CORRESPONDENCE_INLINE_LIMIT`.
    slots: Option<std::sync::Arc<[u32]>>, // Power-of-two open-addressed index into `entries`; `EMPTY_REFINEMENT_SLOT` marks empty slots, grows at > 70% load (`(n + 1) * 10 > slots * 7`).
}

impl AtomCorrespondenceTable {
    fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    fn get(&self, source: PropositionId) -> Option<PropositionId> {
        let Some(slots) = &self.slots else {
            return self
                .entries
                .iter()
                .find(|&&(entry_source, _)| entry_source == source)
                .map(|&(_, target)| target);
        };
        let mask = slots.len() - 1;
        let mut slot_position = (hash_proposition_id(source) as usize) & mask;
        loop {
            let slot_value = slots[slot_position];
            if slot_value == EMPTY_REFINEMENT_SLOT {
                return None;
            }
            let (entry_source, target) = self.entries[slot_value as usize];
            if entry_source == source {
                return Some(target);
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn insert_consistent(
        &mut self,
        source: PropositionId,
        target: PropositionId,
    ) -> Result<(), &'static str> {
        if self.slots.is_none() {
            if let Some(&(_, existing_target)) = self
                .entries
                .iter()
                .find(|&&(entry_source, _)| entry_source == source)
            {
                if existing_target != target {
                    return Err("refinement evidence correspondence is ambiguous");
                }
                return Ok(());
            }
            self.entries.push((source, target));
            if self.entries.len() > ATOM_CORRESPONDENCE_INLINE_LIMIT {
                self.rebuild_slots((ATOM_CORRESPONDENCE_INLINE_LIMIT * 2).next_power_of_two() * 2);
            }
            return Ok(());
        }
        if let Some(slots) = &self.slots
            && (self.entries.len() + 1) * 10 > slots.len() * 7
        {
            self.rebuild_slots(slots.len() * 2);
        }
        let slots = std::sync::Arc::get_mut(self.slots.as_mut().expect("promoted slots exist"))
            .expect("AtomCorrespondenceTable slots uniquely owned");
        let mask = slots.len() - 1;
        let mut slot_position = (hash_proposition_id(source) as usize) & mask;
        loop {
            let slot_value = slots[slot_position];
            if slot_value == EMPTY_REFINEMENT_SLOT {
                let entry_index = self.entries.len();
                self.entries.push((source, target));
                slots[slot_position] = encode_refinement_slot(entry_index);
                return Ok(());
            }
            let entry_index = slot_value as usize;
            if self.entries[entry_index].0 == source {
                if self.entries[entry_index].1 != target {
                    return Err("refinement evidence correspondence is ambiguous");
                }
                return Ok(());
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn rebuild_slots(&mut self, capacity: usize) {
        let mut slots = vec![EMPTY_REFINEMENT_SLOT; capacity];
        let mask = capacity - 1;
        for (entry_index, &(entry_source, _)) in self.entries.iter().enumerate() {
            let mut slot_position = (hash_proposition_id(entry_source) as usize) & mask;
            while slots[slot_position] != EMPTY_REFINEMENT_SLOT {
                slot_position = (slot_position + 1) & mask;
            }
            slots[slot_position] = encode_refinement_slot(entry_index);
        }
        self.slots = Some(std::sync::Arc::from(slots));
    }
}

const RETAINED_OBLIGATION_INLINE_LIMIT: usize = 16;

fn hash_obligation_id(id: semantic_vocabulary::ObligationId) -> u64 {
    use std::hash::BuildHasher as _;
    arena::BuildIndexHasher.hash_one(id)
}

#[derive(Default)]
struct RetainedObligationSet {
    entries: Vec<semantic_vocabulary::ObligationId>, // Seen obligation IDs; scanned linearly up to `RETAINED_OBLIGATION_INLINE_LIMIT`.
    slots: Option<std::sync::Arc<[u32]>>, // Power-of-two open-addressed index into `entries`; `EMPTY_REFINEMENT_SLOT` marks empty slots, grows at > 70% load.
}

impl RetainedObligationSet {
    fn insert(&mut self, id: semantic_vocabulary::ObligationId) -> bool {
        if self.slots.is_none() {
            if self.entries.contains(&id) {
                return false;
            }
            self.entries.push(id);
            if self.entries.len() > RETAINED_OBLIGATION_INLINE_LIMIT {
                self.rebuild_slots((RETAINED_OBLIGATION_INLINE_LIMIT * 2).next_power_of_two() * 2);
            }
            return true;
        }
        if let Some(slots) = &self.slots
            && (self.entries.len() + 1) * 10 > slots.len() * 7
        {
            self.rebuild_slots(slots.len() * 2);
        }
        let slots = std::sync::Arc::get_mut(self.slots.as_mut().expect("promoted slots exist"))
            .expect("RetainedObligationSet slots uniquely owned");
        let mask = slots.len() - 1;
        let mut slot_position = (hash_obligation_id(id) as usize) & mask;
        loop {
            let slot_value = slots[slot_position];
            if slot_value == EMPTY_REFINEMENT_SLOT {
                let entry_index = self.entries.len();
                self.entries.push(id);
                slots[slot_position] = encode_refinement_slot(entry_index);
                return true;
            }
            if self.entries[slot_value as usize] == id {
                return false;
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn rebuild_slots(&mut self, capacity: usize) {
        let mut slots = vec![EMPTY_REFINEMENT_SLOT; capacity];
        let mask = capacity - 1;
        for (entry_index, &entry_id) in self.entries.iter().enumerate() {
            let mut slot_position = (hash_obligation_id(entry_id) as usize) & mask;
            while slots[slot_position] != EMPTY_REFINEMENT_SLOT {
                slot_position = (slot_position + 1) & mask;
            }
            slots[slot_position] = encode_refinement_slot(entry_index);
        }
        self.slots = Some(std::sync::Arc::from(slots));
    }
}

fn remap_atoms(value: &Proposition, atoms: &AtomCorrespondenceTable) -> Proposition {
    match value {
        Proposition::Atom(id) => Proposition::Atom(atoms.get(*id).unwrap_or(*id)),
        Proposition::Conjunction(values) => Proposition::Conjunction(
            values
                .iter()
                .map(|value| remap_atoms(value, atoms))
                .collect(),
        ),
        Proposition::Disjunction(values) => Proposition::Disjunction(
            values
                .iter()
                .map(|value| remap_atoms(value, atoms))
                .collect(),
        ),
        Proposition::Implication {
            premise,
            conclusion,
        } => implication(remap_atoms(premise, atoms), remap_atoms(conclusion, atoms)),
        _ => value.clone(),
    }
}

fn lane_proposition(
    module: &TerminalModule,
    lane: &EvidenceContractLane,
) -> Result<PropositionId, &'static str> {
    let mut terms = module
        .proofs
        .evidence_terms
        .iter()
        .filter(|term| term.id == lane.term);
    let term = terms.next().ok_or("refinement evidence lane has no term")?;
    if terms.next().is_some() {
        return Err("refinement evidence lane term is ambiguous");
    }
    Ok(term.proposition)
}

fn same_evidence_meaning(
    module: &TerminalModule,
    left: &EvidenceContractLane,
    right: &EvidenceContractLane,
) -> Result<bool, &'static str> {
    if left.argument_subjects != right.argument_subjects {
        return Ok(false);
    }
    let term = |lane: &EvidenceContractLane| {
        let mut terms = module
            .proofs
            .evidence_terms
            .iter()
            .filter(|term| term.id == lane.term);
        let found = terms.next().ok_or("refinement evidence term is absent")?;
        if terms.next().is_some() {
            return Err("refinement evidence term is ambiguous");
        }
        Ok(found)
    };
    let left_term = term(left)?;
    let right_term = term(right)?;
    if left_term.interface != right_term.interface {
        return Ok(false);
    }
    let application = |id| {
        let mut applications = module
            .proofs
            .proposition_applications
            .iter()
            .filter(|row| row.id == id);
        let found = applications
            .next()
            .ok_or("refinement evidence application is absent")?;
        if applications.next().is_some() {
            return Err("refinement evidence application is ambiguous");
        }
        Ok(found)
    };
    let left_application = application(left_term.proposition)?;
    let right_application = application(right_term.proposition)?;
    if left_application.declaration != right_application.declaration
        || left_application.binder_arguments != right_application.binder_arguments
        || left_application.evidence_interface != right_application.evidence_interface
        || left_application.arguments.len() != right_application.arguments.len()
        || left_application.arguments.len() != left.argument_subjects.len()
    {
        return Ok(false);
    }
    for (position, subject) in left.argument_subjects.iter().enumerate() {
        if subject.argument_position() as usize != position {
            return Err("refinement evidence subjects are not positional");
        }
        match subject {
            EvidenceArgumentSubject::Unknown { .. } => {
                return Err("refinement evidence has an unresolved subject");
            }
            EvidenceArgumentSubject::Closed { .. }
                if left_application.arguments[position]
                    != right_application.arguments[position] =>
            {
                return Ok(false);
            }
            _ => {}
        }
    }
    Ok(true)
}

/// The catalog retains the exact required result formal; it is never inferred
/// from predicates or from the selected machine body.
/// Physical qualifications/effects use their ordinary admission owners; these
/// goals retain the complete logical input, normal, guarded and crash contract.
/// A published signature, independently of whether it has an executable body.
/// A boundary/native header carries no invented machine or evidence identity.
pub use semantic_vocabulary::CallableCrashPolicy;

#[derive(Clone, Copy)]
pub struct CallableContractView<'a> {
    pub parameter_order: &'a [terminal_psi::BoundaryParameterKind],
    pub scalar_parameters: &'a [terminal_psi::ValueDeclaration],
    pub structural_parameters: &'a [terminal_psi::StructuralParameterDeclaration],
    pub result: &'a TerminalMachineResult,
    pub proof: &'a terminal_psi::MachineContract,
    pub evidence_owner: Option<EvidenceCallableOwner>, // `None` for boundary/native headers that carry no evidence-lane owner.
    pub crash_policy: CallableCrashPolicy,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallableResultRefinementError {
    pub machine: Option<MachineId>,
    pub detail: std::sync::Arc<str>,
}

/// Validate the declared runtime account and each selected body's actual
/// result. Logical proof evidence records cannot stand in for returned-storage proof.
pub fn validate_callable_result_refinements(
    module: &TerminalModule,
) -> Result<(), CallableResultRefinementError> {
    callable_result_refinements(&DescriptorRowSource::new(module))
}

/// `validate_callable_result_refinements`, reading the selected bodies'
/// borrowed-storage rows from the module's shared analyses.
pub fn validate_callable_result_refinements_in(
    analyses: &crate::ModuleAnalyses<'_>,
) -> Result<(), CallableResultRefinementError> {
    callable_result_refinements(&DescriptorRowSource::of(analyses))
}

fn callable_result_refinements(
    rows: &DescriptorRowSource<'_, '_>,
) -> Result<(), CallableResultRefinementError> {
    let module = rows.module();
    let refuse = |machine, detail: &str| CallableResultRefinementError {
        machine,
        detail: detail.into(),
    };
    for contract in &module.execution.callables.contracts {
        crate::references::callable_reference_result(&module.types.structural_types, contract)
            .map_err(|detail| refuse(None, detail))?;
    }
    let mut roots = Vec::new();
    let mut root_set = arena::IdSet::<MachineId>::new();
    for descriptor in &module.execution.callables.descriptors {
        let contract = module
            .execution
            .callables
            .contract(descriptor.contract)
            .ok_or_else(|| {
                refuse(
                    Some(descriptor.machine),
                    "runtime value has no callable contract",
                )
            })?;
        if contract.proof.result.structural().is_some_and(|result| {
            rows.type_index()
                .has_borrowed_storage(result.structural_type)
        }) && root_set.insert(descriptor.machine)
        {
            roots.push(descriptor.machine);
        }
    }
    if roots.is_empty() {
        return Ok(());
    }
    if roots.len() > 1 && !roots.is_sorted() {
        roots.sort_unstable();
    }
    let graph = rows
        .closure(
            crate::descriptor_results::DescriptorSlotKind::BorrowedStorage,
            roots.iter().copied(),
        )
        .map_err(|error| CallableResultRefinementError {
            machine: Some(error.machine()),
            detail: error.in_module(module).into(),
        })?;
    let mut analysis = crate::descriptor_results::DescriptorAnalysis::with_borrowed_storage_slots(
        &module.types.structural_types,
        &graph,
    );
    for descriptor in &module.execution.callables.descriptors {
        if !root_set.contains(descriptor.machine) {
            continue;
        }
        let body = module.machine(descriptor.machine).ok_or_else(|| {
            refuse(
                Some(descriptor.machine),
                "runtime value has no selected body",
            )
        })?;
        let declared = crate::references::callable_reference_result(
            &module.types.structural_types,
            module
                .execution
                .callables
                .contract(descriptor.contract)
                .ok_or_else(|| refuse(Some(body.id), "runtime value has no callable contract"))?,
        )
        .map_err(|detail| refuse(Some(body.id), detail))?;
        let result = body
            .result
            .structural()
            .ok_or_else(|| refuse(Some(body.id), "runtime value has no structural body result"))?;
        let contents = analysis.result_contents(module, body.id).ok_or_else(|| {
            match analysis.flow_arc(body.id) {
                Err(error) => CallableResultRefinementError {
                    machine: Some(body.id),
                    detail: error.in_module(module).into(),
                },
                Ok(_) => refuse(
                    Some(body.id),
                    "runtime value has no complete actual result origins",
                ),
            }
        })?;
        declared
            .validate_actual_result(&body.structural_parameters, result, &contents)
            .map_err(|detail| refuse(Some(body.id), detail))?;
    }
    Ok(())
}

pub fn callable_contract_refinement_goals(
    module: &TerminalModule,
    required: CallableContractId,
    selected: MachineId,
) -> Result<Vec<CallableRefinementGoal>, &'static str> {
    let required = module
        .execution
        .callables
        .contract(required)
        .ok_or("refinement has no required callable contract")?;
    let selected = module
        .machine(selected)
        .ok_or("refinement has no selected machine")?;
    if !required
        .result
        .matches_machine_result(&required.proof_result)
    {
        return Err("refinement required result differs from its retained proof formal");
    }
    contract_refinement_goals(
        module,
        CallableContractView {
            parameter_order: &required.parameter_order,
            scalar_parameters: &required.scalar_parameters,
            structural_parameters: &required.structural_parameters,
            result: &required.proof_result,
            proof: &required.proof,
            evidence_owner: Some(EvidenceCallableOwner::Runtime(required.id)),
            crash_policy: CallableCrashPolicy::Closed,
        },
        CallableContractView {
            parameter_order: &selected.parameter_order,
            scalar_parameters: &selected.parameters,
            structural_parameters: &selected.structural_parameters,
            result: &selected.result,
            proof: &selected.contract,
            evidence_owner: Some(EvidenceCallableOwner::Machine(selected.id)),
            crash_policy: CallableCrashPolicy::Closed,
        },
    )
}

/// Project the complete logical refinement into the required signature's
/// positional namespace. Both views are genuine published headers; selection
/// and imported-behavior admission remain separate operations.
pub fn contract_refinement_goals(
    module: &TerminalModule,
    required: CallableContractView<'_>,
    selected: CallableContractView<'_>,
) -> Result<Vec<CallableRefinementGoal>, &'static str> {
    // A closed requirement bounds the supplied routes, so they must be
    // published. An open one retains whatever the selection publishes
    // (effects.md, "A contract that omits `reaches` or `crashes` is open"),
    // which lets a wrapper forward its own open callback.
    if required.crash_policy == CallableCrashPolicy::Closed
        && selected.crash_policy != CallableCrashPolicy::Closed
    {
        return Err("supplied implementation has no closed published crash contract");
    }
    let required_result = required.result;
    if required.parameter_order != selected.parameter_order
        || required.scalar_parameters.len() != selected.scalar_parameters.len()
        || required.structural_parameters.len() != selected.structural_parameters.len()
        || required.proof.erased_scalar_formals.len() != selected.proof.erased_scalar_formals.len()
        || required.proof.erased_proof_formals != selected.proof.erased_proof_formals
        || !match (required.result, selected.result) {
            (TerminalMachineResult::Unit, TerminalMachineResult::Unit) => true,
            (TerminalMachineResult::Scalar(expected), TerminalMachineResult::Scalar(actual)) => {
                expected.scalar_type == actual.scalar_type
            }
            (
                TerminalMachineResult::Structural(expected),
                TerminalMachineResult::Structural(actual),
            ) => {
                expected.structural_type == actual.structural_type
                    && expected.multiplicity == actual.multiplicity
            }
            _ => false,
        }
    {
        return Err("refinement callable formal or result shape differs");
    }
    contract_refinement_context(required)?;
    let mut values = Vec::with_capacity(
        selected.scalar_parameters.len()
            + selected.proof.erased_scalar_formals.len()
            + usize::from(selected.result.scalar().is_some()),
    );
    let mut values_strictly_increasing = true;
    for (source, target) in selected
        .scalar_parameters
        .iter()
        .zip(required.scalar_parameters)
        .chain(
            selected
                .proof
                .erased_scalar_formals
                .iter()
                .zip(&required.proof.erased_scalar_formals),
        )
    {
        if source.scalar_type != target.scalar_type {
            return Err("refinement scalar formal has another type or repeated identity");
        }
        if let Some((previous, _)) = values.last()
            && *previous >= source.id
        {
            values_strictly_increasing = false;
        }
        values.push((
            source.id,
            ScalarTerm::Value {
                id: target.id,
                scalar_type: target.scalar_type,
            },
        ));
    }
    if !values_strictly_increasing {
        values.sort_unstable_by_key(|(id, _)| *id);
        if values.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err("refinement scalar formal has another type or repeated identity");
        }
    }
    let mut places = Vec::with_capacity(
        selected.structural_parameters.len() + usize::from(selected.result.structural().is_some()),
    );
    let mut places_strictly_increasing = true;
    for (source, target) in selected
        .structural_parameters
        .iter()
        .zip(required.structural_parameters)
    {
        if source.position != target.position
            || source.structural_type != target.structural_type
            || source.access != target.access
            || source.multiplicity != target.multiplicity
        {
            return Err("refinement structural formal has another carrier, access or identity");
        }
        if let Some((previous, _)) = places.last()
            && *previous >= source.place
        {
            places_strictly_increasing = false;
        }
        places.push((
            source.place,
            (
                target.place,
                Vec::<semantic_vocabulary::CanonicalStructuralPathSegment>::new(),
            ),
        ));
    }
    if !places_strictly_increasing {
        places.sort_unstable_by_key(|(place, _)| *place);
        if places.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err("refinement structural formal has another carrier, access or identity");
        }
    }
    match (selected.result, required_result) {
        (TerminalMachineResult::Unit, TerminalMachineResult::Unit) => {}
        (TerminalMachineResult::Scalar(source), TerminalMachineResult::Scalar(target)) => {
            if source.scalar_type != target.scalar_type {
                return Err("refinement scalar result aliases an input or has another type");
            }
            let mapped = (
                source.id,
                ScalarTerm::Value {
                    id: target.id,
                    scalar_type: target.scalar_type,
                },
            );
            if !values
                .last()
                .is_some_and(|(last_id, _)| *last_id >= source.id)
            {
                values.push(mapped);
            } else {
                let Err(position) = values.binary_search_by_key(&source.id, |(id, _)| *id) else {
                    return Err("refinement scalar result aliases an input or has another type");
                };
                values.insert(position, mapped);
            }
        }
        (TerminalMachineResult::Structural(source), TerminalMachineResult::Structural(target)) => {
            if !places
                .last()
                .is_some_and(|(last_place, _)| *last_place >= source.place)
            {
                places.push((source.place, (target.place, Vec::new())));
            } else {
                let Err(position) = places.binary_search_by_key(&source.place, |(place, _)| *place)
                else {
                    return Err("refinement structural result aliases an input");
                };
                places.insert(position, (source.place, (target.place, Vec::new())));
            }
        }
        _ => return Err("refinement result formal has another role"),
    }
    crate::membership_facts::input_membership_refinement(module, required, selected)?;
    crate::membership_facts::normal_membership_refinement(module, required, selected)?;
    let required_owner = required.evidence_owner;
    let selected_owner = selected.evidence_owner;
    let mut required_lanes = Vec::new();
    let mut selected_lanes = Vec::new();
    if required_owner.is_some() || selected_owner.is_some() {
        for lane in &module.proofs.evidence_contract_lanes {
            let owner = Some(lane.owner);
            if owner == required_owner {
                required_lanes.push(lane);
            }
            if owner == selected_owner {
                selected_lanes.push(lane);
            }
        }
    }
    let mut atoms = AtomCorrespondenceTable::default();
    for source in &selected_lanes {
        for target in &required_lanes {
            if same_evidence_meaning(module, source, target)? {
                let source = lane_proposition(module, source)?;
                let target = lane_proposition(module, target)?;
                atoms.insert_consistent(source, target)?;
            }
        }
    }
    let context = semantic_vocabulary::PropositionContext::from_value_types_and_places(
        selected
            .scalar_parameters
            .iter()
            .chain(&selected.proof.erased_scalar_formals)
            .chain(selected.result.scalar_ref())
            .map(|value| (value.id, value.scalar_type)),
        selected
            .structural_parameters
            .iter()
            .map(|parameter| {
                (
                    parameter.place,
                    semantic_vocabulary::StructuralPlaceKind::Parameter {
                        position: parameter.position,
                    },
                )
            })
            .chain(selected.result.structural().map(|result| {
                (
                    result.place,
                    semantic_vocabulary::StructuralPlaceKind::Result,
                )
            })),
    )
    .map_err(|_| "selected refinement namespace has conflicting declarations")?;
    let substitute = |proposition: &Proposition| {
        context.validate(proposition).map_err(
            |_| "selected refinement predicate escapes its exact formal/result namespace",
        )?;
        let substituted = crate::substitution::substitute_proposition_structural_places_with(
            &crate::substitution::substitute_proposition_values_with(proposition, &|id| {
                values
                    .binary_search_by_key(&id, |(source, _)| *source)
                    .ok()
                    .map(|position| &values[position].1)
            })?,
            &|place| {
                places
                    .binary_search_by_key(&place, |(source, _)| *source)
                    .ok()
                    .map(|position| &places[position].1)
            },
        )?;
        if atoms.is_empty() {
            Ok(substituted)
        } else {
            Ok(remap_atoms(&substituted, &atoms))
        }
    };
    let evidence =
        |lanes: &[&EvidenceContractLane], kind| -> Result<Vec<Proposition>, &'static str> {
            lanes
                .iter()
                .filter(|lane| lane.kind == kind)
                .map(|lane| lane_proposition(module, lane).map(Proposition::Atom))
                .collect()
        };
    let required_inputs = required
        .proof
        .source_checked_requires
        .iter()
        .cloned()
        .chain(required.proof.requires.iter().cloned())
        .chain(evidence(
            &required_lanes,
            EvidenceContractLaneKind::Requires,
        )?)
        .collect::<Vec<_>>();
    let selected_inputs = selected
        .proof
        .source_checked_requires
        .iter()
        .chain(&selected.proof.requires)
        .map(substitute)
        .chain(
            evidence(&selected_lanes, EvidenceContractLaneKind::Requires)?
                .iter()
                .map(substitute),
        )
        .collect::<Result<Vec<_>, _>>()?;
    let selected_outputs = selected
        .proof
        .ensures
        .iter()
        .map(|clause| substitute(&clause.proposition))
        .chain(
            evidence(&selected_lanes, EvidenceContractLaneKind::Ensures)?
                .iter()
                .map(substitute),
        )
        .collect::<Result<Vec<_>, _>>()?;
    let required_outputs = required
        .proof
        .ensures
        .iter()
        .map(|clause| clause.proposition.clone())
        .chain(evidence(
            &required_lanes,
            EvidenceContractLaneKind::Ensures,
        )?);
    let normal_premise = conjunction(required_inputs.iter().cloned().chain(selected_outputs));
    let mut goals = vec![
        CallableRefinementGoal {
            kind: CallableRefinementGoalKind::Input,
            proposition: implication(
                conjunction(required_inputs.iter().cloned()),
                conjunction(selected_inputs),
            ),
        },
        CallableRefinementGoal {
            kind: CallableRefinementGoalKind::NormalOutput,
            proposition: implication(normal_premise.clone(), conjunction(required_outputs)),
        },
    ];
    for guarantee in &required.proof.outcome_specific_ensures {
        let selected_guarantees = selected
            .proof
            .outcome_specific_ensures
            .iter()
            .filter(|candidate| candidate.guard == guarantee.guard)
            .map(|candidate| substitute(&candidate.proposition))
            .collect::<Result<Vec<_>, _>>()?;
        goals.push(CallableRefinementGoal {
            kind: CallableRefinementGoalKind::GuardedOutput {
                guard: guarantee.guard,
                position: guarantee.position,
            },
            proposition: implication(
                conjunction(std::iter::once(normal_premise.clone()).chain(selected_guarantees)),
                guarantee.proposition.clone(),
            ),
        });
    }
    if required.crash_policy == CallableCrashPolicy::Closed {
        let mut causes = selected
            .proof
            .crash_routes
            .iter()
            .map(|bucket| bucket.cause)
            .collect::<Vec<_>>();
        if causes.len() > 1 && causes.windows(2).any(|pair| pair[0] >= pair[1]) {
            causes.sort_unstable();
            causes.dedup();
        }
        for cause in causes {
            let guards = |routes: &[terminal_psi::CrashRouteBucket]| {
                routes
                    .iter()
                    .filter(|bucket| bucket.cause == cause)
                    .flat_map(|bucket| bucket.alternatives.iter())
                    .map(|guard| match guard {
                        CrashRouteGuard::Truth => Proposition::Truth,
                        CrashRouteGuard::Predicate(predicate) => predicate.proposition().clone(),
                    })
                    .collect::<Vec<_>>()
            };
            let selected_guards = guards(&selected.proof.crash_routes)
                .iter()
                .map(substitute)
                .collect::<Result<Vec<_>, _>>()?;
            goals.push(CallableRefinementGoal {
                kind: CallableRefinementGoalKind::Crash { cause },
                proposition: implication(
                    conjunction(
                        required_inputs
                            .iter()
                            .cloned()
                            .chain(std::iter::once(disjunction(selected_guards))),
                    ),
                    disjunction(guards(&required.proof.crash_routes)),
                ),
            });
        }
    }
    if goals.len() > 1 && !goals.is_sorted_by(|left, right| left.kind <= right.kind) {
        goals.sort_by(|left, right| left.kind.cmp(&right.kind));
    }
    if goals.windows(2).any(|pair| pair[0].kind == pair[1].kind) {
        return Err("refinement repeats a contract goal coordinate");
    }
    Ok(goals)
}

pub fn callable_refinement_context(
    module: &TerminalModule,
    contract: CallableContractId,
) -> Result<semantic_vocabulary::PropositionContext, &'static str> {
    let contract = module
        .execution
        .callables
        .contract(contract)
        .ok_or("refinement context has no callable contract")?;
    contract_refinement_context(CallableContractView {
        parameter_order: &contract.parameter_order,
        scalar_parameters: &contract.scalar_parameters,
        structural_parameters: &contract.structural_parameters,
        result: &contract.proof_result,
        proof: &contract.proof,
        evidence_owner: Some(EvidenceCallableOwner::Runtime(contract.id)),
        crash_policy: CallableCrashPolicy::Closed,
    })
}

pub fn contract_refinement_context(
    contract: CallableContractView<'_>,
) -> Result<semantic_vocabulary::PropositionContext, &'static str> {
    let mut scalar_ids = Vec::with_capacity(
        contract.scalar_parameters.len()
            + contract.proof.erased_scalar_formals.len()
            + usize::from(contract.result.scalar().is_some()),
    );
    let mut scalar_ids_strictly_increasing = true;
    for value in contract
        .scalar_parameters
        .iter()
        .chain(&contract.proof.erased_scalar_formals)
        .chain(contract.result.scalar_ref())
    {
        if let Some(previous) = scalar_ids.last()
            && *previous >= value.id
        {
            scalar_ids_strictly_increasing = false;
        }
        scalar_ids.push(value.id);
    }
    if !scalar_ids_strictly_increasing {
        scalar_ids.sort_unstable();
        if scalar_ids.windows(2).any(|pair| pair[0] == pair[1]) {
            return Err("runtime callable refinement context has conflicting declarations");
        }
    }
    let mut structural_places = Vec::with_capacity(
        contract.structural_parameters.len() + usize::from(contract.result.structural().is_some()),
    );
    let mut structural_places_strictly_increasing = true;
    for place in contract
        .structural_parameters
        .iter()
        .map(|parameter| parameter.place)
        .chain(contract.result.structural().map(|result| result.place))
    {
        if let Some(previous) = structural_places.last()
            && *previous >= place
        {
            structural_places_strictly_increasing = false;
        }
        structural_places.push(place);
    }
    if !structural_places_strictly_increasing {
        structural_places.sort_unstable();
        if structural_places.windows(2).any(|pair| pair[0] == pair[1]) {
            return Err("runtime callable refinement context has conflicting declarations");
        }
    }
    semantic_vocabulary::PropositionContext::from_value_types_and_places(
        contract
            .scalar_parameters
            .iter()
            .chain(&contract.proof.erased_scalar_formals)
            .chain(contract.result.scalar_ref())
            .map(|value| (value.id, value.scalar_type)),
        contract
            .structural_parameters
            .iter()
            .map(|parameter| {
                (
                    parameter.place,
                    semantic_vocabulary::StructuralPlaceKind::Parameter {
                        position: parameter.position,
                    },
                )
            })
            .chain(contract.result.structural().map(|result| {
                (
                    result.place,
                    semantic_vocabulary::StructuralPlaceKind::Result,
                )
            })),
    )
    .map_err(|_| "runtime callable refinement context has conflicting declarations")
}

/// Retained IDs name these exact reconstructed questions in this order.
pub fn descriptor_refinement_goals(
    module: &TerminalModule,
    descriptor: semantic_vocabulary::MachineDescriptorId,
) -> Result<Vec<(semantic_vocabulary::ObligationId, CallableRefinementGoal)>, &'static str> {
    let descriptor = module
        .execution
        .callables
        .descriptor(descriptor)
        .ok_or("refinement descriptor is absent")?;
    let expected = module
        .execution
        .callables
        .contract(descriptor.contract)
        .ok_or("descriptor has no callable contract")?
        .requirement;
    if let Some(requirement) = expected
        && (descriptor.origin.requirement != Some(requirement)
            || !module
                .identities
                .text(requirement)
                .is_some_and(|text| !text.is_empty()))
    {
        return Err("descriptor is not bound to the named callable requirement");
    }
    let goals =
        callable_contract_refinement_goals(module, descriptor.contract, descriptor.machine)?;
    if descriptor.refinement_obligations.len() != goals.len() {
        return Err("descriptor refinement IDs do not cover its complete contract");
    }
    if !descriptor
        .refinement_obligations
        .windows(2)
        .all(|pair| pair[0] < pair[1])
    {
        let mut ids = descriptor.refinement_obligations.clone();
        ids.sort_unstable();
        ids.dedup();
        if ids.len() != goals.len() {
            return Err("descriptor refinement repeats an obligation identity");
        }
    }
    Ok(descriptor
        .refinement_obligations
        .iter()
        .copied()
        .zip(goals)
        .collect())
}

/// Receiving admission reconstructs every goal from the current catalog and
/// checks its proof evidence in the ordinary kernel, with no ambient assumptions.
pub fn validate_descriptor_refinement_evidence(
    module: &TerminalModule,
) -> Result<Vec<proof_admission::AcceptedFact>, &'static str> {
    validate_callable_evidence_contracts_in(
        &module.execution.callables,
        &module.proofs.proposition_declarations,
        &module.proofs.proposition_applications,
        &module.proofs.evidence_terms,
        &module.proofs.evidence_contract_lanes,
    )?;
    let mut accepted = Vec::new();
    let mut retained_ids = RetainedObligationSet::default();
    for descriptor in &module.execution.callables.descriptors {
        let goals = descriptor_refinement_goals(module, descriptor.id)?;
        if goals.len() != descriptor.refinement_evidence.len() {
            return Err("descriptor refinement has missing or extra proof evidence records");
        }
        let context = callable_refinement_context(module, descriptor.contract)?;
        for ((id, goal), proof_evidence) in goals.into_iter().zip(&descriptor.refinement_evidence) {
            if !retained_ids.insert(id) {
                return Err("descriptor refinements alias an obligation identity");
            }
            accepted.push(proof_admission::verify_obligation(&context,
                &proof_admission::Obligation { id, proposition: goal.proposition, class: proof_admission::ObligationClass::Derivable },
                &[], &[], proof_admission::EvidenceRoute::ProofEvidenceDerived(proof_evidence.as_ref()))
                .map_err(|_| "descriptor contract refinement proof evidence does not establish its reconstructed goal")?);
        }
    }
    Ok(accepted)
}

fn lookup_unique_row<K: Copy + Ord, T: PartialEq>(rows: &[(K, &T)], key: K, expected: &T) -> bool {
    let start_index = rows.partition_point(|(row_key, _)| *row_key < key);
    let Some((first_key, first_row)) = rows.get(start_index) else {
        return false;
    };
    if *first_key != key || *first_row != expected {
        return false;
    }
    !rows
        .get(start_index + 1)
        .is_some_and(|(next_key, _)| *next_key == key)
}

/// The supplied lane table must rejoin the complete public contract exactly.
/// All consumers, including retained native proof replay, use this operation.
pub fn validate_callable_evidence_contracts_in(
    catalog: &terminal_psi::TerminalCallableCatalog,
    declarations: &[terminal_psi::PropositionDeclaration],
    applications: &[terminal_psi::PropositionApplicationIdentity],
    terms: &[terminal_psi::EvidenceTermDeclaration],
    lanes: &[EvidenceContractLane],
) -> Result<(), &'static str> {
    if catalog.contracts.len() > 1 {
        let mut contract_ids: Vec<_> = catalog
            .contracts
            .iter()
            .map(|contract| contract.id)
            .collect();
        if !contract_ids.windows(2).all(|pair| pair[0] < pair[1]) {
            contract_ids.sort_unstable();
            if contract_ids.windows(2).any(|pair| pair[0] == pair[1]) {
                return Err("runtime callable catalog repeats a contract identity");
            }
        }
    }
    let mut runtime_lanes: Vec<(CallableContractId, &EvidenceContractLane)> = lanes
        .iter()
        .filter_map(|lane| match lane.owner {
            EvidenceCallableOwner::Runtime(contract) => Some((contract, lane)),
            _ => None,
        })
        .collect();
    if runtime_lanes.windows(2).any(|pair| {
        (pair[0].0, pair[0].1.kind, pair[0].1.position)
            > (pair[1].0, pair[1].1.kind, pair[1].1.position)
    }) {
        runtime_lanes
            .sort_unstable_by_key(|(contract, lane)| (*contract, lane.kind, lane.position));
    }
    let has_contract_lanes = !runtime_lanes.is_empty()
        || catalog
            .contracts
            .iter()
            .any(|contract| !contract.evidence_contract.is_empty());
    let (declaration_rows, application_rows, term_rows) = if has_contract_lanes {
        let mut declaration_rows: Vec<_> = declarations.iter().map(|row| (row.id, row)).collect();
        if declaration_rows
            .windows(2)
            .any(|pair| pair[0].0 > pair[1].0)
        {
            declaration_rows.sort_unstable_by_key(|(id, _)| *id);
        }
        let mut application_rows: Vec<_> = applications.iter().map(|row| (row.id, row)).collect();
        if application_rows
            .windows(2)
            .any(|pair| pair[0].0 > pair[1].0)
        {
            application_rows.sort_unstable_by_key(|(id, _)| *id);
        }
        let mut term_rows: Vec<_> = terms.iter().map(|row| (row.id, row)).collect();
        if term_rows.windows(2).any(|pair| pair[0].0 > pair[1].0) {
            term_rows.sort_unstable_by_key(|(id, _)| *id);
        }
        (declaration_rows, application_rows, term_rows)
    } else {
        (Vec::new(), Vec::new(), Vec::new())
    };
    for contract in &catalog.contracts {
        // A normal guarantee's label is scoped to this header. The producer
        // assigns labels in declaration order, as it does for machine ensures.
        if !contract
            .proof
            .ensures
            .windows(2)
            .all(|pair| pair[0].obligation < pair[1].obligation)
        {
            return Err("runtime callable guarantees are not in strict obligation order");
        }
        if runtime_lanes.is_empty() && contract.evidence_contract.is_empty() {
            continue;
        }
        let lane_start = runtime_lanes.partition_point(|(owner, _)| *owner < contract.id);
        let lane_end = lane_start
            + runtime_lanes[lane_start..].partition_point(|(owner, _)| *owner == contract.id);
        let actual_slice = &runtime_lanes[lane_start..lane_end];
        if actual_slice.len() != contract.evidence_contract.len() {
            return Err("runtime callable evidence roster has missing or extra lanes");
        }
        let mut previous: Option<(EvidenceContractLaneKind, u32)> = None;
        for (expected, &(_, actual)) in contract.evidence_contract.iter().zip(actual_slice.iter()) {
            let key = (expected.kind, expected.position);
            let next = match previous {
                Some((kind, position)) if kind == expected.kind => position.checked_add(1),
                _ => Some(0),
            };
            if next != Some(expected.position) || previous.is_some_and(|previous| previous >= key) {
                return Err(
                    "runtime callable evidence contract lanes are repeated, unordered or incomplete",
                );
            }
            previous = Some(key);
            let output_field_matches = match expected.kind {
                EvidenceContractLaneKind::Ensures => {
                    actual.output_field.as_deref()
                        == Some(format!("${}", expected.position).as_str())
                }
                EvidenceContractLaneKind::Requires => actual.output_field.is_none(),
            };
            if (actual.kind, actual.position, actual.term)
                != (expected.kind, expected.position, expected.term.id)
                || !output_field_matches
                || actual.argument_subjects != expected.argument_subjects
                || expected.term.proposition != expected.application.id
                || expected.application.declaration != expected.declaration.id
                || expected.application.evidence_interface.as_ref()
                    != Some(&expected.term.interface)
                || expected.application.arguments.len() != expected.argument_subjects.len()
                || expected
                    .argument_subjects
                    .iter()
                    .enumerate()
                    .any(|(position, subject)| {
                        subject.argument_position() as usize != position
                            || matches!(subject, EvidenceArgumentSubject::Unknown { .. })
                    })
            {
                return Err("runtime callable evidence lane changed its full public meaning");
            }
            if !lookup_unique_row(
                &declaration_rows,
                expected.declaration.id,
                &expected.declaration,
            ) {
                return Err(
                    "runtime callable evidence proposition declaration is missing, ambiguous or changed",
                );
            }
            if !lookup_unique_row(
                &application_rows,
                expected.application.id,
                &expected.application,
            ) {
                return Err(
                    "runtime callable evidence application is missing, ambiguous or changed",
                );
            }
            if !lookup_unique_row(&term_rows, expected.term.id, &expected.term) {
                return Err(
                    "runtime callable evidence witness interface is missing, ambiguous or changed",
                );
            }
        }
    }
    if runtime_lanes
        .iter()
        .any(|(contract, _)| catalog.contract(*contract).is_none())
    {
        return Err("runtime evidence lane has no exact callable owner");
    }
    Ok(())
}

#[cfg(test)]
mod correspondence_and_obligation_tests {
    use super::{AtomCorrespondenceTable, RetainedObligationSet};
    use semantic_vocabulary::{ObligationId, PropositionId};

    #[test]
    fn atom_correspondence_table_promotes_and_detects_ambiguity() {
        let mut table = AtomCorrespondenceTable::default();
        assert!(table.is_empty());
        for step in (1..=36u64).rev() {
            let source = PropositionId::new(step).unwrap();
            let target = PropositionId::new(step + 1000).unwrap();
            assert!(table.insert_consistent(source, target).is_ok());
            assert!(table.insert_consistent(source, target).is_ok());
        }
        assert!(table.slots.is_some());
        for step in 1..=36u64 {
            assert_eq!(
                table.get(PropositionId::new(step).unwrap()),
                Some(PropositionId::new(step + 1000).unwrap())
            );
        }
        assert!(
            table
                .insert_consistent(
                    PropositionId::new(5).unwrap(),
                    PropositionId::new(9999).unwrap()
                )
                .is_err()
        );
        assert_eq!(table.get(PropositionId::new(500).unwrap()), None);
    }

    #[test]
    fn retained_obligation_set_promotes_and_detects_duplicates() {
        let mut retained = RetainedObligationSet::default();
        for step in (1..=40u64).rev() {
            let id = ObligationId::new(step * 7).unwrap();
            assert!(retained.insert(id));
            assert!(!retained.insert(id));
        }
        assert!(retained.slots.is_some());
        assert!(!retained.insert(ObligationId::new(7).unwrap()));
        assert!(retained.insert(ObligationId::new(9999).unwrap()));
    }

    #[test]
    fn same_evidence_meaning_rejects_duplicate_terms_and_applications() {
        use super::{
            EvidenceCallableOwner, EvidenceContractLane, EvidenceContractLaneKind,
            same_evidence_meaning,
        };
        use semantic_vocabulary::EvidenceTermId;
        use terminal_psi::{
            EvidenceInterfaceIdentity, EvidenceTermDeclaration, PropositionApplicationIdentity,
            TerminalIdentityIndex, TerminalModule,
        };

        let term_id = EvidenceTermId::new(1).unwrap();
        let prop_id = PropositionId::new(1).unwrap();
        let decl_id = PropositionId::new(2).unwrap();
        let interface = EvidenceInterfaceIdentity {
            trait_identity: TerminalIdentityIndex::ABSENT,
            arguments: Vec::new(),
            requirements: Vec::new(),
        };
        let term = EvidenceTermDeclaration {
            id: term_id,
            proposition: prop_id,
            interface: interface.clone(),
        };
        let app = PropositionApplicationIdentity {
            id: prop_id,
            declaration: decl_id,
            binder_arguments: Vec::new(),
            arguments: Vec::new(),
            evidence_interface: Some(interface),
        };
        let lane = EvidenceContractLane {
            owner: EvidenceCallableOwner::Runtime(
                semantic_vocabulary::CallableContractId::new(1).unwrap(),
            ),
            kind: EvidenceContractLaneKind::Requires,
            position: 0,
            term: term_id,
            output_field: None,
            argument_subjects: Vec::new(),
        };

        let mut module = TerminalModule::declarations();
        module.proofs.evidence_terms.push(term.clone());
        module.proofs.proposition_applications.push(app.clone());
        assert_eq!(same_evidence_meaning(&module, &lane, &lane), Ok(true));

        let mut dup_term = module.clone();
        dup_term.proofs.evidence_terms.push(term);
        assert_eq!(
            same_evidence_meaning(&dup_term, &lane, &lane),
            Err("refinement evidence term is ambiguous")
        );

        let mut dup_app = module;
        dup_app.proofs.proposition_applications.push(app);
        assert_eq!(
            same_evidence_meaning(&dup_app, &lane, &lane),
            Err("refinement evidence application is ambiguous")
        );
    }

    #[test]
    fn contract_refinement_goals_rejects_colliding_required_namespace() {
        use super::{CallableContractView, CallableCrashPolicy, contract_refinement_goals};
        use semantic_vocabulary::{ContractId, ScalarQualificationSetId, ScalarType, ValueId};
        use terminal_psi::{
            BoundaryParameterKind, MachineContract, TerminalMachineResult, TerminalModule,
            ValueDeclaration,
        };

        let module = TerminalModule::declarations();
        let param_order = [BoundaryParameterKind::Scalar];
        let v1 = ValueDeclaration {
            id: ValueId::new(1).unwrap(),
            scalar_type: ScalarType::Boolean,
            qualifications: ScalarQualificationSetId::ZERO,
        };
        let v2 = ValueDeclaration {
            id: ValueId::new(2).unwrap(),
            scalar_type: ScalarType::Boolean,
            qualifications: ScalarQualificationSetId::ZERO,
        };
        let proof = MachineContract::empty(ContractId::new(1).unwrap());
        let selected_params = [v1];
        let selected_result = TerminalMachineResult::Scalar(v2);
        let selected = CallableContractView {
            parameter_order: &param_order,
            scalar_parameters: &selected_params,
            structural_parameters: &[],
            result: &selected_result,
            proof: &proof,
            evidence_owner: None,
            crash_policy: CallableCrashPolicy::Closed,
        };

        let valid_required_params = [v1];
        let valid_required_result = TerminalMachineResult::Scalar(v2);
        let valid_required = CallableContractView {
            parameter_order: &param_order,
            scalar_parameters: &valid_required_params,
            structural_parameters: &[],
            result: &valid_required_result,
            proof: &proof,
            evidence_owner: None,
            crash_policy: CallableCrashPolicy::Closed,
        };
        assert!(contract_refinement_goals(&module, valid_required, selected).is_ok());

        // Colliding required parameter and result ValueId must fail closed.
        let colliding_result = TerminalMachineResult::Scalar(v1);
        let colliding_required = CallableContractView {
            result: &colliding_result,
            ..valid_required
        };
        assert_eq!(
            contract_refinement_goals(&module, colliding_required, selected),
            Err("runtime callable refinement context has conflicting declarations")
        );

        // Colliding required structural parameter PlaceId must also fail closed.
        let p1 = semantic_vocabulary::PlaceId::new(1).unwrap();
        let p2 = semantic_vocabulary::PlaceId::new(2).unwrap();
        let structural_type = semantic_vocabulary::StructuralTypeId::new(1).unwrap();
        let structural_param_order = [
            BoundaryParameterKind::Structural,
            BoundaryParameterKind::Structural,
        ];
        let structural_param = |place, position| terminal_psi::StructuralParameterDeclaration {
            place,
            position,
            structural_type,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            access: terminal_psi::StructuralAccess::SharedBorrow,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
            additional_input_qualifications: Vec::new(),
        };
        let selected_structural = [structural_param(p1, 0), structural_param(p2, 1)];
        let colliding_structural = [structural_param(p1, 0), structural_param(p1, 0)];
        let unit_result = TerminalMachineResult::Unit;
        let selected_structural_view = CallableContractView {
            parameter_order: &structural_param_order,
            scalar_parameters: &[],
            structural_parameters: &selected_structural,
            result: &unit_result,
            proof: &proof,
            evidence_owner: None,
            crash_policy: CallableCrashPolicy::Closed,
        };
        let colliding_structural_view = CallableContractView {
            structural_parameters: &colliding_structural,
            ..selected_structural_view
        };
        assert_eq!(
            contract_refinement_goals(&module, colliding_structural_view, selected_structural_view),
            Err("runtime callable refinement context has conflicting declarations")
        );
    }

    #[test]
    fn validate_callable_evidence_contracts_in_rejects_duplicate_contract_ids() {
        use super::validate_callable_evidence_contracts_in;
        use semantic_vocabulary::{CallableContractId, ContractId};
        use terminal_psi::{
            BoundaryMachineResult, MachineContract, TerminalCallableCatalog,
            TerminalCallableContract, TerminalCallableEnvelope, TerminalCallableTermination,
            TerminalIdentityIndex, TerminalMachineResult,
        };

        let contract = TerminalCallableContract {
            id: CallableContractId::new(1).unwrap(),
            identity: TerminalIdentityIndex(1),
            requirement: None,
            scalar_parameters: Vec::new(),
            parameter_order: Vec::new(),
            structural_parameters: Vec::new(),
            result: BoundaryMachineResult::Unit,
            proof_result: TerminalMachineResult::Unit,
            entry_claim_paths: Vec::new(),
            result_claim_paths: Vec::new(),
            result_reference_regions: Vec::new(),
            proof: MachineContract::empty(ContractId::new(1).unwrap()),
            evidence_contract: Vec::new(),
            envelope: TerminalCallableEnvelope {
                service_reach: Vec::new(),
                invocations: Vec::new(),
                suspends: false,
                blocks: false,
                termination: TerminalCallableTermination::NotGuaranteed,
            },
        };
        let mut catalog = TerminalCallableCatalog::default();
        catalog.contracts.push(contract.clone());
        assert_eq!(
            validate_callable_evidence_contracts_in(&catalog, &[], &[], &[], &[]),
            Ok(())
        );

        catalog.contracts.push(contract);
        assert_eq!(
            validate_callable_evidence_contracts_in(&catalog, &[], &[], &[], &[]),
            Err("runtime callable catalog repeats a contract identity")
        );
    }
}
