// Recomputes from the lowered Terminal Psi form alone every obligation,
// invocation, and edge row each machine owes and verifies that `MachineTables`
// matches them one-to-one at the exact program point that owes each row.
//
// Discharge only decides the rows it is given, so proof evidence for every row
// says nothing about a row that is missing, names the wrong subject, or sits at
// the wrong point. Because the lowered form already carries every identity
// needed, we take nothing on elaboration's word:
//
// - An operation that Terminal semantics gives a safety goal names its
//   obligation (`ProofBearingScalarLeafSemantics::obligation`).
// - A call names one obligation per `requires` clause of its callee
//   (`requirement_obligations`), and the callee's contract says how many there
//   are.
// - An `ensures` clause names its published identity (`ContractClause`), and
//   every normal return owes one guarantee per clause (control_flow.md: "All
//   normal returns, including returns after a cycle, must establish the
//   published guarantees.").
// - A crashing terminator owes coverage for its cause, and a no-normal call or
//   a call that may return and crash owes it per cause among its continuations
//   (calls_and_outcomes.md, "Crash"). An edge that passes scalar or structural
//   arguments owes its destination's predicate (control_flow.md: "one
//   obligation for every actual incoming edge").
//
// Each row must have the exact kind owed and sit at the point of what owes it
// (before the operation, or on the return edge). That point decides which
// knowledge dominates the proof (fact_validity.md), so a row moved past a guard
// or past its own call would be proved from facts that do not hold there. Extra
// unowned rows of these kinds are refused too: they could stand in for owed
// rows or inject unproven callee guarantees.
//
// `DataDomain` rows are counted by `Storage::owed_are_minted` (which needs the
// place walk to know which clauses a write owes); their point is checked here.
// Any disagreement is a route defect, not a program error, so we refuse with
// `ForeignIdentity`.

use arena::{IdTable, NumericId};
use semantic_vocabulary::{
    BlockId, CrashCause, CycleComponentId, EdgeId, InvocationSite, MachineId, ObligationId,
    ScalarType, StructuralTypeId, ValueId,
};
use terminal_check_tables::edges::{Actual, Destination};
use terminal_check_tables::obligations::{CrashSite, ObligationKind};
use terminal_check_tables::values::ValueOrigin;
use terminal_check_tables::{
    Checked, Construct, InvocationId, MachineTables, ProgramPoint, Refusal, RefusalReason,
};
use terminal_psi::{
    BoundaryParameterKind, CrashRouteBucket, OperationKind, TerminalMachine, TerminalMachineResult,
    Terminator, ValueDeclaration,
};

use crate::{call_contracts, refusal, semantics_refusal};

fn index(raw: u64) -> usize {
    usize::try_from(raw - 1).unwrap_or(usize::MAX)
}

/// Static value parameters form a suffix of the authored parameter list;
/// structural parameters occupy places and have no scalar `ValueId`.
fn first_static_scalar(machine: &TerminalMachine, value_binders: usize) -> Option<usize> {
    let authored = machine.parameter_order.len().checked_sub(value_binders)?;
    let static_scalars = machine.parameter_order[authored..]
        .iter()
        .filter(|kind| **kind == BoundaryParameterKind::Scalar)
        .count();
    machine.parameters.len().checked_sub(static_scalars)
}

const OVERFLOW_VISITED_INLINE_THRESHOLD: usize = 16;
const EMPTY_OVERFLOW_VISITED_SLOT: u32 = u32::MAX;

#[derive(Default)]
struct OverflowVisitedIds {
    entries: Vec<StructuralTypeId>,
    slots: Option<std::sync::Arc<[u32]>>, // Open-addressed table allocated once entries exceed `OVERFLOW_VISITED_INLINE_THRESHOLD`.
    dirty_slots: Vec<usize>, // Indices written in `slots` so `clear()` resets only touched entries instead of scanning the table.
}

impl OverflowVisitedIds {
    fn id_hash(id: StructuralTypeId) -> usize {
        use std::hash::BuildHasher;
        arena::BuildIndexHasher.hash_one(id) as usize
    }

    fn place_slot(
        slots: &mut [u32],
        dirty_slots: &mut Vec<usize>,
        id: StructuralTypeId,
        entry_index: usize,
    ) {
        let slot_value = u32::try_from(entry_index)
            .ok()
            .filter(|&slot| slot != EMPTY_OVERFLOW_VISITED_SLOT)
            .expect("OverflowVisitedIds entry index fits in u32 slot");
        let mask = slots.len() - 1;
        let mut slot_position = Self::id_hash(id) & mask;
        loop {
            if slots[slot_position] == EMPTY_OVERFLOW_VISITED_SLOT {
                slots[slot_position] = slot_value;
                dirty_slots.push(slot_position);
                return;
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn clear(&mut self) {
        self.entries.clear();
        if !self.dirty_slots.is_empty()
            && let Some(slots) = self.slots.as_mut()
        {
            let slots =
                std::sync::Arc::get_mut(slots).expect("OverflowVisitedIds slots uniquely owned");
            for slot_position in self.dirty_slots.drain(..) {
                slots[slot_position] = EMPTY_OVERFLOW_VISITED_SLOT;
            }
        }
    }

    fn contains(&self, id: StructuralTypeId) -> bool {
        let Some(slots) = self.slots.as_deref() else {
            return self.entries.contains(&id);
        };
        let mask = slots.len() - 1;
        let mut slot_position = Self::id_hash(id) & mask;
        loop {
            let slot_value = slots[slot_position];
            if slot_value == EMPTY_OVERFLOW_VISITED_SLOT {
                return false;
            }
            if self.entries[slot_value as usize] == id {
                return true;
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn rebuild_slots(&mut self, capacity: usize) {
        let mut slots = vec![EMPTY_OVERFLOW_VISITED_SLOT; capacity];
        self.dirty_slots.clear();
        for (entry_index, &existing) in self.entries.iter().enumerate() {
            Self::place_slot(&mut slots, &mut self.dirty_slots, existing, entry_index);
        }
        self.slots = Some(std::sync::Arc::from(slots));
    }

    fn insert(&mut self, id: StructuralTypeId) -> bool {
        if self.contains(id) {
            return false;
        }
        let entry_index = self.entries.len();
        self.entries.push(id);
        let entry_count = self.entries.len();
        if entry_count > OVERFLOW_VISITED_INLINE_THRESHOLD {
            let rebuild_capacity = match self.slots.as_deref() {
                None => Some(
                    entry_count
                        .saturating_mul(2)
                        .max(OVERFLOW_VISITED_INLINE_THRESHOLD * 2)
                        .next_power_of_two(),
                ),
                Some(slots) if entry_count.saturating_mul(4) >= slots.len().saturating_mul(3) => {
                    Some(slots.len().saturating_mul(2))
                }
                Some(_) => None,
            };
            if let Some(capacity) = rebuild_capacity {
                self.rebuild_slots(capacity);
            } else if let Some(slots) = self.slots.as_mut() {
                let slots = std::sync::Arc::get_mut(slots)
                    .expect("OverflowVisitedIds slots uniquely owned");
                Self::place_slot(slots, &mut self.dirty_slots, id, entry_index);
            }
        } else if let Some(slots) = self.slots.as_mut() {
            let slots =
                std::sync::Arc::get_mut(slots).expect("OverflowVisitedIds slots uniquely owned");
            Self::place_slot(slots, &mut self.dirty_slots, id, entry_index);
        }
        true
    }
}

/// Reused graph traversal state for deciding whether structural types contain
/// a parameter array extent (or an unknown non-opaque referent) across a module.
struct ParameterExtentClassifier<'a> {
    module: &'a terminal_psi::TerminalModule,
    /// `0` = unchecked, `1` = no parameter extent, `2` = parameter extent or unknown non-opaque referent.
    outcomes: Vec<u8>,
    visited: arena::EpochMarks, // Dense type slots visited by the active query.
    pending: Vec<StructuralTypeId>,
    overflow_visited: OverflowVisitedIds,
}

impl<'a> ParameterExtentClassifier<'a> {
    fn new(module: &'a terminal_psi::TerminalModule) -> Self {
        let dense_limit = module
            .types
            .structural_types
            .len()
            .saturating_mul(4)
            .max(64);
        let dense_len = module
            .types
            .structural_types
            .iter()
            .map(|decl| index(decl.id.get()))
            .filter(|&slot| slot < dense_limit)
            .max()
            .map_or(0, |max_slot| max_slot + 1);
        Self {
            module,
            outcomes: vec![0; dense_len],
            visited: arena::EpochMarks::new(dense_len),
            pending: Vec::new(),
            overflow_visited: OverflowVisitedIds::default(),
        }
    }

    /// Checks whether `root` contains a parameter array extent, including extents
    /// nested inside literal dimensions or reference fields.
    fn contains(&mut self, root: StructuralTypeId) -> bool {
        use terminal_psi::StructuralTypeShape as Shape;
        let root_slot = index(root.get());
        if let Some(&outcome) = self.outcomes.get(root_slot)
            && outcome != 0
        {
            return outcome == 2;
        }
        self.visited.clear();
        self.pending.clear();
        self.overflow_visited.clear();
        self.pending.push(root);
        let mut found = false;
        while let Some(id) = self.pending.pop() {
            let slot = index(id.get());
            if let Some(&outcome) = self.outcomes.get(slot)
                && outcome != 0
            {
                if outcome == 2 {
                    found = true;
                    break;
                }
                continue;
            }
            let newly_visited = if slot < self.visited.len() {
                self.visited.mark(slot as u32)
            } else {
                self.overflow_visited.insert(id)
            };
            if !newly_visited {
                continue;
            }
            let Some(declaration) = self.module.structural_type(id) else {
                // An explicit abstract opaque referent has no storage shape or
                // extent; any other missing declaration causes refusal.
                if self
                    .module
                    .types
                    .structural_referents
                    .iter()
                    .any(|referent| referent.id == id && referent.abstract_opaque)
                {
                    continue;
                }
                found = true;
                break;
            };
            self.pending.extend(declaration.quotient_carrier);
            if let Some(restriction) = &declaration.scalar_restriction {
                self.pending.extend(restriction.as_structural());
            }
            match &declaration.shape {
                Shape::FixedArray {
                    length: terminal_psi::ArrayExtent::Parameter { .. },
                    ..
                } => {
                    found = true;
                    break;
                }
                Shape::FixedArray { element, .. } | Shape::ElementView { element, .. } => {
                    self.pending.push(*element)
                }
                Shape::Reference { referent, .. } => self.pending.push(*referent),
                shape @ Shape::Opaque
                | shape @ Shape::BorrowingOpaque { .. }
                | shape @ Shape::PrimitiveScalar(_)
                | shape @ Shape::ByteSequence(_)
                | shape @ Shape::Record { .. }
                | shape @ Shape::Sum { .. }
                | shape @ Shape::Mixed { .. }
                | shape @ Shape::TargetSum { .. }
                | shape @ Shape::AtomicCell(_)
                | shape @ Shape::TypeParameter => {
                    for (_, field) in shape.fields_with_case() {
                        self.pending.extend(field.inline_carrier);
                        self.pending.extend(field.field_type.as_structural());
                    }
                }
            }
        }
        if let Some(cell) = self.outcomes.get_mut(root_slot) {
            *cell = if found { 2 } else { 1 };
        }
        found
    }
}

#[cfg(test)]
fn contains_parameter_extent(
    module: &terminal_psi::TerminalModule,
    root: StructuralTypeId,
) -> bool {
    ParameterExtentClassifier::new(module).contains(root)
}

/// Verifies all integer-width and array-extent parameter checks before
/// inference uses the module. Width goals still go through the prover and
/// proof kernel.
pub(crate) fn width_questions_are_minted(
    elaboration: &terminal_check_tables::program::Elaboration,
) -> Checked<()> {
    let extents = terminal_check_tables::obligations::array_extent_parameters(&elaboration.module)
        .map_err(|(machine, detail)| {
            refusal(
                RefusalReason::ForeignIdentity,
                machine,
                Construct::Machine,
                detail,
            )
        })?;
    for (owner, values) in extents {
        let lowered = elaboration.module.machine(owner).ok_or_else(|| {
            refusal(
                RefusalReason::ForeignIdentity,
                owner,
                Construct::Machine,
                "array extent owner is absent",
            )
        })?;
        let count = elaboration
            .value_parameters
            .get(owner)
            .copied()
            .unwrap_or(0);
        let start = first_static_scalar(lowered, count).ok_or_else(|| {
            refusal(
                RefusalReason::ForeignIdentity,
                owner,
                Construct::Machine,
                "array extent static input count exceeds the declaration",
            )
        })?;
        if values.iter().any(|value| {
            !lowered.parameters[start..]
                .iter()
                .any(|formal| formal.id == *value)
        }) {
            return Err(refusal(
                RefusalReason::ForeignIdentity,
                owner,
                Construct::Machine,
                "array extent is not an actual proof-static input",
            ));
        }
    }
    // Check dependent structural inputs under the call's concrete scalar
    // arguments; local type IDs alone cannot verify the extent equality.
    let mut extent_classifier: Option<ParameterExtentClassifier<'_>> = None;
    for caller in &elaboration.module.machines {
        for operation in caller.operations() {
            let Some(call) = operation.declared_invocation() else {
                continue;
            };
            if call.structural_arguments.is_empty() {
                continue;
            }
            let semantic_vocabulary::TargetMachineCallable::Machine(callee) = call.callee else {
                continue;
            };
            let Some(callee) = elaboration.module.machine(callee) else {
                continue;
            };
            for (ordinal, (actual, formal)) in call
                .structural_arguments
                .iter()
                .zip(&callee.structural_parameters)
                .enumerate()
            {
                if elaboration
                    .nominal_calls
                    .binary_search_by_key(
                        &(
                            caller.id,
                            terminal_psi::CallSite::Operation(operation.id),
                            terminal_psi::generic_calls::CallTypePosition::Parameter(
                                ordinal as u32,
                            ),
                        ),
                        |row| row.key(),
                    )
                    .is_ok()
                {
                    continue;
                }
                let classifier = extent_classifier
                    .get_or_insert_with(|| ParameterExtentClassifier::new(&elaboration.module));
                if !classifier.contains(formal.structural_type) {
                    continue;
                }
                let selected = caller.structural_place_type(actual.place).and_then(|root| {
                    terminal_semantics::runtime_structural_path_tip(
                        elaboration.module.types.structural_types.iter(),
                        root,
                        &actual.path,
                    )
                });
                if !selected.is_some_and(|selected| {
                    terminal_semantics::calls::const_array_argument_matches(
                        &elaboration.module,
                        caller,
                        callee,
                        call.arguments,
                        selected.id,
                        formal.structural_type,
                    )
                }) {
                    return Err(refusal(
                        RefusalReason::ForeignIdentity,
                        caller.id,
                        Construct::Operation(operation.id),
                        "array call input does not correspond under its actual const inputs",
                    ));
                }
            }
        }
    }
    let inventory = terminal_check_tables::obligations::integer_width_parameters(
        &elaboration.module,
    )
    .map_err(|(machine, detail)| {
        refusal(
            RefusalReason::ForeignIdentity,
            machine,
            Construct::Machine,
            detail,
        )
    })?;
    if inventory.len() != elaboration.module.machines.len() {
        let machine = elaboration
            .module
            .machines
            .first()
            .map(|machine| machine.id)
            .or_else(|| inventory.first().map(|(machine, _)| *machine))
            .unwrap_or_else(|| MachineId::new(1).expect("one is a machine identity"));
        return Err(refusal(
            RefusalReason::ForeignIdentity,
            machine,
            Construct::Machine,
            "width subjects do not cover the module's actual machine roster",
        ));
    }
    let u64_type = ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
            .expect("u64 is a supported carrier"),
    );
    for (lowered, (machine, mut parameters)) in elaboration.module.machines.iter().zip(inventory) {
        if lowered.id != machine {
            return Err(refusal(
                RefusalReason::ForeignIdentity,
                machine,
                Construct::Machine,
                "width subjects do not follow the module's actual machine roster",
            ));
        }
        let foreign =
            |concerns, detail| refusal(RefusalReason::ForeignIdentity, machine, concerns, detail);
        let tables =
            elaboration.tables.machines.get(machine).ok_or_else(|| {
                foreign(Construct::Machine, "width subjects have no machine tables")
            })?;
        let mut questions = tables
            .obligations
            .iter()
            .filter_map(|(obligation, row)| {
                let ObligationKind::IntegerWidthPositive { parameter } = row.kind else {
                    return None;
                };
                Some((parameter, obligation, row.created_at))
            })
            .collect::<Vec<_>>();
        if questions.len() != parameters.len() {
            return Err(foreign(
                Construct::Machine,
                "integer width questions do not match the exact used width parameters",
            ));
        }
        if questions.len() > 1 && !questions.is_sorted_by_key(|(parameter, _, _)| *parameter) {
            questions.sort_unstable_by_key(|(parameter, _, _)| *parameter);
        }
        if parameters.len() > 1 && !parameters.is_sorted() {
            parameters.sort_unstable();
        }
        let formals = if questions.is_empty() {
            Vec::new()
        } else {
            scalar_formals_with_origins(machine, lowered, tables)?
        };
        for (parameter, (question_parameter, obligation, point)) in
            parameters.into_iter().zip(questions)
        {
            let concerns = Construct::Obligation(obligation);
            if question_parameter != parameter || point != ProgramPoint::BlockEntry(lowered.entry) {
                return Err(foreign(
                    concerns,
                    "an integer width question has a foreign subject or entry point",
                ));
            }
            let count = elaboration
                .value_parameters
                .get(machine)
                .copied()
                .unwrap_or(0);
            let Some(start) = first_static_scalar(lowered, count) else {
                return Err(foreign(
                    concerns,
                    "static value parameter count exceeds the actual scalar inputs",
                ));
            };
            let mut inputs = lowered
                .parameters
                .iter()
                .enumerate()
                .filter(|(_, input)| input.id == parameter);
            let (Some((position, input)), None) = (inputs.next(), inputs.next()) else {
                return Err(foreign(
                    concerns,
                    "a width does not name one actual machine input",
                ));
            };
            let row = tables.values.get(parameter).ok_or_else(|| {
                foreign(
                    Construct::Value(parameter),
                    "a width parameter has no value row",
                )
            })?;
            if position < start
                || input.scalar_type != u64_type
                || row.scalar_type != u64_type
                || row.rigid.is_some()
                || !matches!(formals.iter().find(|(formal, _)| formal.id == parameter),
                    Some((_, origin)) if *origin == row.origin)
            {
                return Err(foreign(
                    concerns,
                    "a width parameter is not an actual proof-static u64 input",
                ));
            }
        }
    }
    let mut owners: Option<Vec<MachineId>> = None;
    // Reject width checks attached to machines outside the module without
    // allocating a table sized to the largest raw machine ID.
    for (machine, tables) in elaboration.tables.machines.iter() {
        if tables
            .obligations
            .iter()
            .any(|(_, row)| matches!(row.kind, ObligationKind::IntegerWidthPositive { .. }))
        {
            let known_owners = owners.get_or_insert_with(|| {
                let mut known = elaboration
                    .module
                    .machines
                    .iter()
                    .map(|row| row.id)
                    .collect::<Vec<_>>();
                if known.len() > 1 && !known.is_sorted() {
                    known.sort_unstable();
                }
                known
            });
            if known_owners.binary_search(&machine).is_err() {
                return Err(refusal(
                    RefusalReason::ForeignIdentity,
                    machine,
                    Construct::Machine,
                    "an integer width question belongs to no actual module machine",
                ));
            }
        }
    }
    Ok(())
}

/// Returns the successor edges and destinations a terminator must declare.
fn successors(terminator: &Terminator) -> Vec<(EdgeId, Destination)> {
    match terminator {
        Terminator::Jump { edge, target, .. } => vec![(*edge, Destination::Block(*target))],
        Terminator::Conditional {
            when_true,
            when_false,
            ..
        } => vec![
            (when_true.edge, Destination::Block(when_true.target)),
            (when_false.edge, Destination::Block(when_false.target)),
        ],
        Terminator::StructuralCase { cases, .. } => cases
            .iter()
            .map(|case| (case.edge, Destination::Block(case.target)))
            .collect(),
        Terminator::Return { edge, .. }
        | Terminator::ReturnUnit { edge, .. }
        | Terminator::ReturnStructural { edge, .. } => vec![(*edge, Destination::Return)],
        Terminator::InvokeNoNormal { edge, .. }
        | Terminator::ExternalCompletion { edge, .. }
        | Terminator::EliminateEmpty { edge, .. }
        | Terminator::Crash { edge, .. }
        | Terminator::PrivilegeExit { edge, .. } => vec![(*edge, Destination::NoNormal)],
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum OwedKey {
    CrashCoverage {
        site: CrashSite,
        cause: CrashCause,
    },
    AssemblyInstructionContract {
        site: terminal_check_tables::obligations::ExecutionSite,
        check: terminal_check_tables::obligations::AssemblyInstructionCheck,
    },
    ArrivalInvariant {
        edge: EdgeId,
    },
    WellFoundedness {
        component: CycleComponentId,
    },
    RankComparison {
        component: CycleComponentId,
        edge: EdgeId,
    },
}

impl OwedKey {
    fn from_kind(kind: ObligationKind) -> Option<Self> {
        match kind {
            ObligationKind::CrashCoverage { site, cause } => {
                Some(Self::CrashCoverage { site, cause })
            }
            ObligationKind::AssemblyInstructionContract { site, check } => {
                Some(Self::AssemblyInstructionContract { site, check })
            }
            ObligationKind::ArrivalInvariant { edge } => Some(Self::ArrivalInvariant { edge }),
            ObligationKind::WellFoundedness { component } => {
                Some(Self::WellFoundedness { component })
            }
            ObligationKind::RankComparison { component, edge } => {
                Some(Self::RankComparison { component, edge })
            }
            ObligationKind::Claim { .. }
            | ObligationKind::Loan { .. }
            | ObligationKind::RestorationWindow { .. }
            | ObligationKind::DomainDebt { .. }
            | ObligationKind::EstablishmentDebt { .. }
            | ObligationKind::ExecutableMembership { .. }
            | ObligationKind::IrrefutableCase { .. }
            | ObligationKind::IntegerWidthPositive { .. }
            | ObligationKind::RecordIndexCompatibility { .. }
            | ObligationKind::TheoremRequirement { .. }
            | ObligationKind::CallRequirement { .. }
            | ObligationKind::CollectionRequirement { .. }
            | ObligationKind::OperationSafety { .. }
            | ObligationKind::DataDomain { .. }
            | ObligationKind::NormalGuarantee { .. }
            | ObligationKind::PublishedGuarantee { .. } => None,
        }
    }
}

type ReturnClause = (EdgeId, u32, ObligationId);

#[derive(Default)]
pub(crate) struct NormalGuarantees {
    rows: Vec<(ReturnClause, ObligationId)>,
}

impl NormalGuarantees {
    pub(crate) fn get(
        &self,
        exit: EdgeId,
        clause: u32,
        published: ObligationId,
    ) -> Option<ObligationId> {
        self.rows
            .binary_search_by_key(&(exit, clause, published), |(key, _)| *key)
            .ok()
            .map(|position| self.rows[position].1)
    }
}

struct Minted<'a> {
    machine: MachineId,
    module: &'a terminal_psi::TerminalModule,
    lowered: &'a TerminalMachine,
    cleanup_catalog: &'a crate::owned_cleanup::Catalog<'a>,
    /// `None` during inference (`ClaimRows::Deferred`).
    claims: Option<&'a terminal_semantics::plain_affine::ClaimsPlan>,
    tables: &'a MachineTables,
    /// Tracks which requirement rows the lowered form claimed, by index.
    obligations: Vec<bool>,
    /// Tracks which collection contract rows the lowered form claimed, by index.
    collection_contracts: Vec<bool>,
    /// Invocation rows and claim flags, sorted once by source site.
    invocations: Vec<(InvocationSite, InvocationId, bool)>,
    /// Expected requirement kinds sorted by key, keeping the first row on duplicates.
    owed_index: Vec<(OwedKey, ObligationId)>,
    normal_guarantees: NormalGuarantees,
}

impl Minted<'_> {
    /// Finds and claims an unnamed requirement row by exact kind at `point`.
    /// Duplicate rows remain unclaimed and are rejected later.
    fn owed(
        &mut self,
        kind: ObligationKind,
        point: ProgramPoint,
        concerns: Construct,
    ) -> Checked<()> {
        let obligation = OwedKey::from_kind(kind)
            .and_then(|key| {
                self.owed_index
                    .binary_search_by_key(&key, |(indexed, _)| *indexed)
                    .ok()
                    .map(|position| self.owed_index[position].1)
            })
            .ok_or_else(|| self.foreign(concerns, "a site owes an obligation with no row"))?;
        self.claim(obligation, kind, point)
    }

    /// Walks parent links to find the root place containing `place`.
    fn root_of(
        &self,
        place: terminal_check_tables::ExactPlaceId,
    ) -> Option<semantic_vocabulary::PlaceId> {
        let mut at = place;
        // Parents are created before projections, bounding the walk to table length.
        for _ in 0..=self.tables.places.len() {
            match self.tables.places.get(at)?.origin {
                terminal_check_tables::bindings::PlaceOrigin::Root(root) => return Some(root),
                terminal_check_tables::bindings::PlaceOrigin::Projection { parent, .. } => {
                    at = parent;
                }
            }
        }
        None
    }

    fn foreign(&self, concerns: Construct, detail: &str) -> Refusal {
        refusal(
            RefusalReason::ForeignIdentity,
            self.machine,
            concerns,
            detail,
        )
    }

    /// Verifies that `obligation` has `kind`, sits at `point`, and is claimed once.
    fn claim(
        &mut self,
        obligation: ObligationId,
        kind: ObligationKind,
        point: ProgramPoint,
    ) -> Checked<()> {
        let concerns = Construct::Obligation(obligation);
        let row = self.tables.obligations.get(obligation).ok_or_else(|| {
            self.foreign(
                concerns,
                "internal compiler error: lowered program has a proof check with no table entry",
            )
        })?;
        if row.kind != kind {
            return Err(self.foreign(
                concerns,
                "an obligation row is not what the lowered form owes under its identity",
            ));
        }
        if row.created_at != point {
            return Err(self.foreign(
                concerns,
                "an obligation is not created at the point of what owes it",
            ));
        }
        let machine = self.machine;
        let claimed = self
            .obligations
            .get_mut(index(obligation.get()))
            .ok_or_else(|| {
                refusal(
                    RefusalReason::ForeignIdentity,
                    machine,
                    concerns,
                    "internal compiler error: lowered program has a proof check with no table entry",
                )
            })?;
        if std::mem::replace(claimed, true) {
            return Err(self.foreign(concerns, "two constructs owe one obligation row"));
        }
        Ok(())
    }

    /// Claims the unique `CollectionOperationContract` backing a Terminal Psi
    /// indexing or range check (`terminal_obligation == Some(obligation)`) and
    /// each of its `CollectionRequirement` clauses at `point`. Refuses with
    /// `ForeignIdentity` if no contract backs the operation.
    fn collection_obligation(
        &mut self,
        obligation: ObligationId,
        site: terminal_check_tables::obligations::ExecutionSite,
        point: ProgramPoint,
    ) -> Checked<()> {
        let concerns = Construct::Obligation(obligation);
        let mut matches = self
            .tables
            .collection_contracts
            .iter()
            .filter(|(_, row)| row.terminal_obligation == Some(obligation));
        let (Some((contract_id, row)), None) = (matches.next(), matches.next()) else {
            return Err(self.foreign(
                concerns,
                "an indexing or range operation has no unique collection contract row",
            ));
        };
        if row.site != site
            || row.point != point
            || row.requires.is_empty()
            || row.requirement_obligations.len() != row.requires.len()
            || row.requirement_obligations.first() != Some(&obligation)
        {
            return Err(self.foreign(
                concerns,
                "a collection contract row disagrees with its operation site, point, or clauses",
            ));
        }
        let machine = self.machine;
        let claimed = self
            .collection_contracts
            .get_mut(index(contract_id.get()))
            .ok_or_else(|| {
                refusal(
                    RefusalReason::ForeignIdentity,
                    machine,
                    concerns,
                    "collection contract index out of range",
                )
            })?;
        if std::mem::replace(claimed, true) {
            return Err(self.foreign(concerns, "two operations claim one collection contract row"));
        }
        for (clause, req_obligation) in row.requirement_obligations.iter().enumerate() {
            let clause = crate::position(clause, self.machine)?;
            self.claim(
                *req_obligation,
                ObligationKind::CollectionRequirement {
                    contract: contract_id,
                    clause,
                },
                point,
            )?;
        }
        Ok(())
    }

    /// Claims a `WholeCollection` array-view contract (`view` / `view_mut`) on
    /// `operation`, if present.
    fn collection_view_contract(
        &mut self,
        operation: semantic_vocabulary::OperationId,
        point: ProgramPoint,
    ) -> Checked<()> {
        let site = terminal_check_tables::obligations::ExecutionSite::Operation(operation);
        let concerns = Construct::Operation(operation);
        let mut matches = self
            .tables
            .collection_contracts
            .iter()
            .filter(|(_, row)| row.site == site && row.terminal_obligation.is_none());
        let Some((contract_id, row)) = matches.next() else {
            return Ok(());
        };
        if matches.next().is_some() {
            return Err(self.foreign(
                concerns,
                "two collection contract rows attach to one array view formation",
            ));
        }
        if row.point != point || row.requirement_obligations.len() != row.requires.len() {
            return Err(self.foreign(
                concerns,
                "an array view collection contract disagrees with its formation point or clauses",
            ));
        }
        let machine = self.machine;
        let claimed = self
            .collection_contracts
            .get_mut(index(contract_id.get()))
            .ok_or_else(|| {
                refusal(
                    RefusalReason::ForeignIdentity,
                    machine,
                    concerns,
                    "collection contract index out of range",
                )
            })?;
        if std::mem::replace(claimed, true) {
            return Err(self.foreign(concerns, "two operations claim one collection contract row"));
        }
        for (clause, req_obligation) in row.requirement_obligations.iter().enumerate() {
            let clause = crate::position(clause, self.machine)?;
            self.claim(
                *req_obligation,
                ObligationKind::CollectionRequirement {
                    contract: contract_id,
                    clause,
                },
                point,
            )?;
        }
        Ok(())
    }

    /// Claims a `CrashCoverage` check at `before` for each crash cause the callee can trigger.
    fn call_owing_crashes(
        &mut self,
        site: InvocationSite,
        inputs: call_contracts::Inputs<'_>,
        before: ProgramPoint,
        concerns: Construct,
        crash: CrashSite,
    ) -> Checked<()> {
        for bucket in self.call(site, inputs, before, concerns)? {
            let kind = ObligationKind::CrashCoverage {
                site: crash,
                cause: bucket.cause,
            };
            self.owed(kind, before, concerns)?;
        }
        Ok(())
    }

    /// Verifies that a call's invocation row matches its callee and arguments,
    /// and claims one `CallRequirement` per callee `requires` clause at `before`.
    fn call(
        &mut self,
        site: InvocationSite,
        inputs: call_contracts::Inputs<'_>,
        before: ProgramPoint,
        concerns: Construct,
    ) -> Checked<Vec<CrashRouteBucket>> {
        let position = self
            .invocations
            .binary_search_by_key(&site, |(site, _, _)| *site)
            .map_err(|_| {
                self.foreign(concerns, "a call does not have exactly one invocation row")
            })?;
        let (_, invocation, claimed) = self.invocations[position];
        if claimed {
            return Err(self.foreign(concerns, "two constructs claim the same invocation row"));
        }
        let row = terminal_check_tables::row(
            &self.tables.invocations,
            invocation,
            self.machine,
            Construct::Invocation(invocation),
        )?;
        let concerns = Construct::Invocation(invocation);
        if row.callee != inputs.callee || row.required_contract != inputs.required_contract {
            return Err(self.foreign(concerns, "an invocation row names another callee"));
        }
        // Check scalar and record arguments in order.
        let mut scalars = inputs.arguments.iter();
        let mut records = inputs.structural_arguments.iter();
        for actual in &row.actuals {
            let restated = match actual {
                Actual::Value(value) => scalars.next() == Some(value),
                // Owned record arguments pass a whole root. Borrowed arguments
                // pass a sub-place; `places::loans` checks the full path.
                Actual::Place(place) => records.next().is_some_and(|argument| {
                    if argument.access == terminal_psi::StructuralAccess::Owned {
                        if matches!(site, InvocationSite::Cleanup { .. }) {
                            crate::owned_cleanup::exact_place(
                                self.module,
                                self.lowered,
                                self.tables,
                                argument,
                            )
                            .ok()
                            .as_ref()
                                == Some(place)
                        } else {
                            argument.path.is_empty()
                                && self.tables.roots.get(argument.place) == Some(place)
                        }
                    } else {
                        self.root_of(*place) == Some(argument.place)
                    }
                }),
            };
            if !restated {
                return Err(self.foreign(
                    concerns,
                    "an invocation row's actuals are not the call's arguments",
                ));
            }
        }
        if scalars.next().is_some() || records.next().is_some() {
            return Err(self.foreign(
                concerns,
                "an invocation row's actuals are not the call's arguments",
            ));
        }
        let call = call_contracts::invocation_with_inputs(
            self.module,
            self.lowered,
            self.tables,
            invocation,
            row,
            inputs,
        )?;
        // Reconstruct live claim identities at this exact call site; a root's
        // current storage changes after construction, extraction, stores, or
        // block arrival. Inference defers this check to the final module.
        if let Some(claims) = self.claims {
            if let Some(frontier) = claims.call_frontier(site) {
                let held = frontier
                    .iter()
                    .map(|claim| (claim.identity, claim.place, claim.path.as_slice()));
                let boundary = matches!(
                    inputs.callee,
                    terminal_check_tables::edges::Callee::Declared(
                        semantic_vocabulary::TargetMachineCallable::Boundary(_)
                    )
                );
                let matched = if boundary {
                    if !inputs.claim_transfers.is_empty() {
                        return Err(self.foreign(
                            concerns,
                            "a boundary call carries internal claim transfers",
                        ));
                    }
                    terminal_semantics::owned_structure::validate_claim_transfers(
                        inputs.structural_arguments,
                        held,
                        inputs.completion_receipts.iter().map(|receipt| {
                            (
                                receipt.claim,
                                receipt.argument_index,
                                receipt.path.as_slice(),
                            )
                        }),
                    )
                } else {
                    if !inputs.completion_receipts.is_empty() {
                        return Err(self.foreign(
                            concerns,
                            "an internal call carries boundary completion receipts",
                        ));
                    }
                    terminal_semantics::owned_structure::validate_claim_transfers(
                        inputs.structural_arguments,
                        held,
                        inputs.claim_transfers.iter().map(|transfer| {
                            (
                                transfer.claim,
                                transfer.argument_index,
                                transfer.path.as_slice(),
                            )
                        }),
                    )
                };
                matched.map_err(|detail| self.foreign(concerns, detail))?;
            } else if !claims.call_is_unreachable(site) {
                return Err(self.foreign(concerns, "a call has no reconstructed claim frontier"));
            }
        }
        crate::erased_actuals(
            self.module,
            &call.contract,
            inputs,
            self.machine,
            invocation,
        )?;
        if inputs.arguments.len() != call.contract.scalar_parameters.len()
            || inputs.structural_arguments.len() != call.contract.structural_parameters.len()
            || row.actuals.len() != call.contract.parameter_order.len()
        {
            return Err(self.foreign(
                concerns,
                "call arguments do not cover the complete public signature",
            ));
        }
        for (actual, kind) in row.actuals.iter().zip(call.contract.parameter_order) {
            if !matches!(
                (actual, kind),
                (Actual::Value(_), BoundaryParameterKind::Scalar)
                    | (Actual::Place(_), BoundaryParameterKind::Structural)
            ) {
                return Err(self.foreign(
                    concerns,
                    "invocation actual order differs from its public signature",
                ));
            }
        }
        for (position, actual) in inputs.arguments.iter().enumerate() {
            if self
                .tables
                .values
                .get(*actual)
                .map(|value| value.scalar_type)
                != call.contract.scalar_parameters.scalar_type(position)
            {
                return Err(self.foreign(
                    concerns,
                    "call argument type differs from its public formal",
                ));
            }
        }
        for (actual, formal) in inputs
            .structural_arguments
            .iter()
            .zip(call.contract.structural_parameters)
        {
            if actual.access != formal.access {
                return Err(self.foreign(
                    concerns,
                    "call structural access differs from its public formal",
                ));
            }
        }
        let places = terminal_codec::contract_forms::call_storage(
            &self.module.types.structural_types,
            |place| self.lowered.structural_place_type(place),
            |value| self.tables.values.get(value).map(|row| row.scalar_type),
            inputs.structural_arguments,
        );
        let crash_routes = terminal_codec::contract_forms::substituted_routes(
            call.contract.crash_routes,
            inputs.arguments,
            &places,
        )
        .map_err(|detail| self.foreign(concerns, &detail))?;
        if let Some(retained) = inputs.crash_continuations
            && retained != crash_routes.as_slice()
        {
            return Err(self.foreign(
                concerns,
                "call crash continuations differ from its public contract",
            ));
        }
        // Bodyless declarations keep crash routes on their header; substituted
        // routes still require coverage at each call site.
        let clauses = call.contract.requires.len();
        if inputs.requirements.len() != clauses || row.requirements != inputs.requirements {
            return Err(self.foreign(
                concerns,
                "a call does not owe one requirement per requires clause of its callee",
            ));
        }
        for (clause, obligation) in inputs.requirements.iter().enumerate() {
            let clause = crate::position(clause, self.machine)?;
            self.claim(
                *obligation,
                ObligationKind::CallRequirement { invocation, clause },
                before,
            )?;
        }
        self.invocations[position].2 = true;
        Ok(crash_routes)
    }
}

/// Claim plan reconstructed by `MachineAffine::verify_claims`, or its refusal.
pub(crate) type ReceivedClaims = Result<terminal_semantics::plain_affine::ClaimsPlan, Refusal>;

/// Converts an affine-check error into a `Refusal` for `machine`.
pub(crate) fn affine_refusal(
    machine: MachineId,
    error: terminal_semantics::plain_affine::Error,
) -> Refusal {
    use terminal_semantics::plain_affine::{Error, Site};
    let concerns = match error.site() {
        Some(Site::Operation(operation)) => Construct::Operation(operation),
        Some(Site::Edge(edge)) => Construct::Edge(edge),
        None => Construct::Machine,
    };
    let (reason, detail) = match error {
        Error::Unavailable(unavailable) => (RefusalReason::Unestablished, unavailable.message()),
        Error::LinearReplacement(_) => (
            RefusalReason::Violation,
            Error::linear_replacement_message(),
        ),
        Error::Unconsumed { at_join, .. } => {
            (RefusalReason::Violation, Error::unconsumed_message(at_join))
        }
        Error::MissingActiveCase { .. } => (
            RefusalReason::Unsupported,
            Error::missing_active_case_message(),
        ),
        Error::Unsupported { detail, .. } => (RefusalReason::Unsupported, detail),
        Error::Violation { detail, .. } => (RefusalReason::Violation, detail),
        Error::Malformed { detail, .. } => (RefusalReason::ForeignIdentity, detail),
    };
    refusal(reason, machine, concerns, detail)
}

/// Selects how `follow_the_lowered_form` obtains a machine's claim rows.
#[derive(Clone, Copy)]
pub(crate) enum ClaimRows<'s, 'r, 'm> {
    /// Reuse claims from the module's affine check, or walk shared module analyses.
    Module(&'s crate::ModuleCheckContext<'r, 'm>),
    /// Walk claims for a single standalone machine (`crate::prepare` or crash-route narrowing).
    Alone,
}

impl<'s, 'r, 'm> ClaimRows<'s, 'r, 'm> {
    pub(crate) fn module_checks(self) -> Option<&'s crate::ModuleCheckContext<'r, 'm>> {
        match self {
            Self::Module(module_checks) => Some(module_checks),
            Self::Alone => None,
        }
    }
}

/// Refuses `tables` unless its requirement, invocation, and edge rows match `lowered`.
pub(crate) fn follow_the_lowered_form(
    id: MachineId,
    formed: crate::formation::FormedModule<'_>,
    lowered: &TerminalMachine,
    tables: &MachineTables,
    types: &IdTable<ValueId, ScalarType>,
    inhabitation: &terminal_semantics::inhabitation::Inhabitation,
    rows: ClaimRows<'_, '_, '_>,
) -> Checked<NormalGuarantees> {
    let module = formed.source();
    let module_checks = rows.module_checks();
    values_are_declared(id, lowered, tables)?;
    let returned =
        terminal_semantics::normal_completion::ReturnSources::new(lowered).map_err(|detail| {
            refusal(
                RefusalReason::ForeignIdentity,
                id,
                Construct::Machine,
                detail,
            )
        })?;
    let mut invocations = tables
        .invocations
        .iter()
        .map(|(invocation, row)| (row.site, invocation, false))
        .collect::<Vec<_>>();
    if invocations.len() > 1 && !invocations.is_sorted_by_key(|(site, _, _)| *site) {
        invocations.sort_unstable_by_key(|(site, _, _)| *site);
    }
    if let Some(repeated) = invocations.windows(2).find(|rows| rows[0].0 == rows[1].0) {
        return Err(refusal(
            RefusalReason::ForeignIdentity,
            id,
            Construct::Invocation(repeated[1].1),
            "a call does not have exactly one invocation row",
        ));
    }
    let mut normal_guarantees = NormalGuarantees::default();
    let mut owed_index = Vec::new();
    for (obligation, row) in tables.obligations.iter() {
        if let ObligationKind::NormalGuarantee {
            exit,
            clause,
            published,
        } = row.kind
        {
            normal_guarantees
                .rows
                .push(((exit, clause, published), obligation));
        } else if let Some(key) = OwedKey::from_kind(row.kind) {
            owed_index.push((key, obligation));
        }
    }
    // Keep the first row per key; `claim` checks its point and duplicates fail as unclaimed.
    if normal_guarantees.rows.len() > 1 {
        if !normal_guarantees.rows.is_sorted() {
            normal_guarantees.rows.sort_unstable();
        }
        normal_guarantees.rows.dedup_by_key(|(key, _)| *key);
    }
    if owed_index.len() > 1 {
        if !owed_index.is_sorted_by_key(|(key, _)| *key) {
            owed_index.sort_by_key(|(key, _)| *key);
        }
        owed_index.dedup_by_key(|(key, _)| *key);
    }
    // Share one cleanup catalog and claim plan during module checks; build locally otherwise.
    let own_catalog;
    let cleanup_catalog =
        match module_checks.and_then(|module_checks| module_checks.cleanup_catalog(module)) {
            Some(shared) => shared.as_ref(),
            None => {
                own_catalog = crate::owned_cleanup::Catalog::new(module);
                own_catalog.as_ref()
            }
        }
        .map_err(|detail| {
            refusal(
                RefusalReason::ForeignIdentity,
                id,
                Construct::Machine,
                detail,
            )
        })?;
    let own_claims;
    let received =
        module_checks.and_then(|module_checks| module_checks.received_claims(module, id));
    let claims = match received {
        Some(received) => Some(received.as_ref().map_err(Clone::clone)?),
        None => {
            // Reuse shared module analyses when available; build locally otherwise.
            let walks = match module_checks.and_then(|module_checks| module_checks.analyses(module))
            {
                Some(analyses) => analyses.affine(id),
                None => terminal_semantics::plain_affine::MachineAffine::new(module, id),
            };
            own_claims = walks
                .and_then(|walks| {
                    walks
                        .with_nominal_calls(formed.nominal_calls())
                        .verify_claims()
                })
                .map_err(|error| affine_refusal(id, error))?;
            Some(&own_claims)
        }
    };
    let mut minted = Minted {
        machine: id,
        module,
        lowered,
        cleanup_catalog,
        claims,
        tables,
        obligations: vec![false; tables.obligations.len()],
        collection_contracts: vec![false; tables.collection_contracts.len()],
        invocations,
        owed_index,
        normal_guarantees,
    };

    // Claim each theorem premise once on its application edge.
    for application in module
        .proofs
        .theorem_applications
        .iter()
        .filter(|row| row.machine == id)
    {
        let contract = terminal_semantics::theorems::application(module, lowered, application)
            .map_err(|reason| minted.foreign(Construct::Edge(application.edge), reason))?;
        if application.requirements.len() != contract.requires.len() {
            return Err(minted.foreign(
                Construct::Edge(application.edge),
                "logical use lost a premise obligation",
            ));
        }
        for (clause, obligation) in application.requirements.iter().enumerate() {
            minted.claim(
                *obligation,
                ObligationKind::TheoremRequirement {
                    edge: application.edge,
                    clause: u32::try_from(clause).map_err(|_| {
                        minted.foreign(
                            Construct::Edge(application.edge),
                            "logical premise position overflow",
                        )
                    })?,
                },
                ProgramPoint::Edge(application.edge),
            )?;
        }
    }

    // `width_questions_are_minted` already checked width subjects and static
    // parameters before inference. Claim those rows here to pin their entry point.
    for (obligation, row) in tables.obligations.iter() {
        if matches!(row.kind, ObligationKind::IntegerWidthPositive { .. }) {
            minted.claim(
                obligation,
                row.kind,
                ProgramPoint::BlockEntry(lowered.entry),
            )?;
        } else if let ObligationKind::RecordIndexCompatibility { index } = row.kind {
            let concerns = Construct::Obligation(obligation);
            let Some(
                semantic_vocabulary::Proposition::Equal(..)
                | semantic_vocabulary::Proposition::DeclarationIdentity(..),
            ) = tables.record_index_equalities.get(index as usize)
            else {
                return Err(minted.foreign(
                    concerns,
                    "record index compatibility obligation lost its equality proposition",
                ));
            };
            minted.claim(obligation, row.kind, row.created_at)?;
        }
    }

    // Verify each terminator edge matches its table row. Extra unowned edges
    // can only weaken dominance and add backward paths, never prove extra facts.
    let mut edges = vec![false; tables.edges.len()];
    for block in &lowered.blocks {
        let empty_return = returned
            .is_uninhabited_return(&block.terminator, inhabitation)
            .map_err(|detail| minted.foreign(Construct::Block(block.id), detail))?;
        for (edge, destination) in successors(&block.terminator) {
            let destination = if empty_return {
                Destination::NoNormal
            } else {
                destination
            };
            let concerns = Construct::Edge(edge);
            let row = tables
                .edges
                .get(edge)
                .ok_or_else(|| minted.foreign(concerns, "a terminator's edge has no row"))?;
            if row.source != block.id || row.destination != destination {
                return Err(minted.foreign(
                    concerns,
                    "an edge row does not go where its terminator does",
                ));
            }
            if std::mem::replace(&mut edges[index(edge.get())], true) {
                return Err(minted.foreign(concerns, "two terminators own one edge"));
            }
        }
    }

    for (clause, ensures) in lowered.contract.ensures.iter().enumerate() {
        minted.claim(
            ensures.obligation,
            ObligationKind::PublishedGuarantee {
                clause: crate::position(clause, id)?,
            },
            ProgramPoint::BlockEntry(lowered.entry),
        )?;
    }
    // Program point immediately before each operation, indexed by `OperationId - 1`.
    let mut before_operation: Vec<Option<ProgramPoint>> = Vec::new();
    for block in &lowered.blocks {
        let mut before = ProgramPoint::BlockEntry(block.id);
        for operation in &block.operations {
            let slot = index(operation.id.get());
            if before_operation.len() <= slot {
                before_operation.resize(slot + 1, None);
            }
            before_operation[slot] = Some(before);
            if let OperationKind::SelectMachine { descriptor } = operation.kind {
                let descriptor = module
                    .execution
                    .callables
                    .descriptor(descriptor)
                    .ok_or_else(|| {
                        minted.foreign(
                            Construct::Operation(operation.id),
                            "machine construction names no descriptor",
                        )
                    })?;
                if operation
                    .result
                    .as_scalar()
                    .map(|result| result.scalar_type)
                    != Some(ScalarType::Callable(descriptor.contract))
                {
                    return Err(minted.foreign(
                        Construct::Operation(operation.id),
                        "machine construction changes its retained callable type",
                    ));
                }
                if module
                    .execution
                    .callables
                    .contract(descriptor.contract)
                    .is_none()
                    || module.machine(descriptor.machine).is_none()
                {
                    return Err(minted.foreign(
                        Construct::Operation(operation.id),
                        "machine construction lost its contract or selected code",
                    ));
                }
            }
            // Claim operation safety checks at the point before each operation.
            let safety = ObligationKind::OperationSafety {
                site: terminal_check_tables::obligations::ExecutionSite::Operation(operation.id),
            };
            if let Some(semantics) =
                terminal_semantics::proof_bearing_scalar_leaf_semantics(operation, types)
                    .map_err(semantics_refusal(id, operation.id))?
            {
                minted.claim(semantics.obligation(), safety, before)?;
            }
            let op_site =
                terminal_check_tables::obligations::ExecutionSite::Operation(operation.id);
            for projection in operation.kind.structural_projections() {
                for segment in projection.path {
                    if let terminal_psi::StructuralPathSegment::RuntimeIndex {
                        obligation, ..
                    } = segment
                    {
                        minted.collection_obligation(*obligation, op_site, before)?;
                    }
                }
            }
            // Core collection indexing and ranging must claim every `requires`
            // clause of their `core::indexing` contract (no bounds-only bypass).
            // Multi-byte `ByteSequenceRead`/`ByteSequenceWrite` (u32/u64) claim
            // `OperationSafety` directly with `embed(index) + width <= embed(length)`.
            if let terminal_psi::OperationKind::ByteSequenceRead { obligation, .. }
            | terminal_psi::OperationKind::ByteSequenceWrite { obligation, .. } = &operation.kind
            {
                if terminal_semantics::byte_sequence_access_width(operation, types)
                    .is_some_and(|width| width > 1)
                {
                    minted.claim(*obligation, safety, before)?;
                } else {
                    minted.collection_obligation(*obligation, op_site, before)?;
                }
            }
            if let terminal_psi::OperationKind::StructuralByteSequenceFieldRead {
                obligation, ..
            }
            | terminal_psi::OperationKind::ElementViewRead { obligation, .. }
            | terminal_psi::OperationKind::ByteSequenceSubslice { obligation, .. }
            | terminal_psi::OperationKind::ElementViewSubslice { obligation, .. } =
                &operation.kind
            {
                minted.collection_obligation(*obligation, op_site, before)?;
            }
            if let terminal_psi::OperationKind::ElementViewFixedArray { obligation, .. }
            | terminal_psi::OperationKind::EstablishReference {
                storage:
                    Some(terminal_psi::ReferenceStorageView {
                        window_end: Some((_, obligation)),
                        ..
                    }),
                ..
            }
            | terminal_psi::OperationKind::EstablishElementView {
                region: terminal_psi::ElementViewRegion::WholeRepresentation { obligation, .. },
                ..
            }
            | terminal_psi::OperationKind::WriteOnlyPrimitiveStore {
                range_obligation: Some(obligation),
                ..
            } = &operation.kind
            {
                minted.claim(*obligation, safety, before)?;
            }
            if matches!(
                operation.kind,
                terminal_psi::OperationKind::EstablishElementView {
                    region: terminal_psi::ElementViewRegion::WholeCollection,
                    ..
                } | terminal_psi::OperationKind::EstablishMutableElementView {
                    region: terminal_psi::ElementViewRegion::WholeCollection,
                    ..
                }
            ) {
                minted.collection_view_contract(operation.id, before)?;
            }
            // Trapping primitives require Trap crash coverage independently of call contracts.
            if matches!(operation.kind, OperationKind::TrappingInteger { .. })
                || tables
                    .cpu_obligations
                    .iter()
                    .any(|(site, _, _)| *site == operation.id)
            {
                minted.owed(
                    ObligationKind::CrashCoverage {
                        site: CrashSite::Operation(operation.id),
                        cause: CrashCause::Trap,
                    },
                    before,
                    Construct::Operation(operation.id),
                )?;
            }
            if matches!(
                operation.kind,
                OperationKind::RegisterAccess {
                    event: terminal_psi::RegisterAccessEvent::Write {
                        register: terminal_psi::SystemRegister::Control(
                            terminal_psi::ControlRegister::Cr3
                        ),
                        ..
                    },
                    ..
                }
            ) {
                minted.owed(
                    ObligationKind::AssemblyInstructionContract {
                        site: terminal_check_tables::obligations::ExecutionSite::Operation(
                            operation.id,
                        ),
                        check:
                            terminal_check_tables::obligations::AssemblyInstructionCheck::Cr3RootAddress,
                    },
                    before,
                    Construct::Operation(operation.id),
                )?;
            }
            if matches!(
                operation.kind,
                OperationKind::RegisterAccess {
                    event: terminal_psi::RegisterAccessEvent::ModelSpecificEntryWrite { .. },
                    ..
                }
            ) {
                minted.owed(
                    ObligationKind::AssemblyInstructionContract {
                        site: terminal_check_tables::obligations::ExecutionSite::Operation(
                            operation.id,
                        ),
                        check:
                            terminal_check_tables::obligations::AssemblyInstructionCheck::MsrSealedEntryIndex,
                    },
                    before,
                    Construct::Operation(operation.id),
                )?;
            }
            if matches!(operation.kind, OperationKind::FxState { .. }) {
                minted.owed(
                    ObligationKind::AssemblyInstructionContract {
                        site: terminal_check_tables::obligations::ExecutionSite::Operation(
                            operation.id,
                        ),
                        check:
                            terminal_check_tables::obligations::AssemblyInstructionCheck::FxStateBufferAlignment,
                    },
                    before,
                    Construct::Operation(operation.id),
                )?;
            }
            let site = InvocationSite::Operation(operation.id);
            if let Some(inputs) = call_contracts::operation_inputs(operation) {
                minted.call_owing_crashes(
                    site,
                    inputs,
                    before,
                    Construct::Operation(operation.id),
                    CrashSite::Operation(operation.id),
                )?;
            }
            before = ProgramPoint::AfterOperation(operation.id);
        }
        for projection in block.terminator.storage_uses() {
            for segment in projection.path {
                if let terminal_psi::StructuralPathSegment::RuntimeIndex { obligation, .. } =
                    segment
                {
                    minted.collection_obligation(
                        *obligation,
                        terminal_check_tables::obligations::ExecutionSite::Block(block.id),
                        before,
                    )?;
                }
            }
        }
        if let Some((site, inputs)) = block.terminator.declared_invocation() {
            minted.call_owing_crashes(
                site,
                call_contracts::Inputs::declared(inputs),
                before,
                Construct::Block(block.id),
                CrashSite::Block(block.id),
            )?;
        }
        for (edge, actions) in block.terminator.cleanup_rosters() {
            for (ordinal, action) in actions.iter().enumerate() {
                if let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(cleanup) = action {
                    let action_ordinal = crate::position(ordinal, id)?;
                    let target = minted
                        .cleanup_catalog
                        .target(cleanup)
                        .map_err(|detail| minted.foreign(Construct::Edge(edge), detail))?;
                    if !target.erased_scalar_formals.is_empty()
                        || !target.erased_proof_formals.is_empty()
                    {
                        return Err(minted.foreign(
                            Construct::Edge(edge),
                            "owned cleanup has no explicit erased argument correspondence",
                        ));
                    }
                    minted.call(
                        InvocationSite::Cleanup {
                            edge,
                            action_ordinal,
                        },
                        call_contracts::Inputs::declared(crate::owned_cleanup::inputs(cleanup)),
                        ProgramPoint::BeforeCleanup {
                            edge,
                            action_ordinal,
                        },
                        Construct::Edge(edge),
                    )?;
                }
            }
        }
        // Crashing terminators require crash coverage at the point before them.
        let site = CrashSite::Block(block.id);
        let concerns = Construct::Block(block.id);
        if let Terminator::Crash { cause, .. } = &block.terminator {
            let kind = ObligationKind::CrashCoverage {
                site,
                cause: *cause,
            };
            minted.owed(kind, before, concerns)?;
        }
        if let Terminator::PrivilegeExit { kind, .. } = &block.terminator {
            use terminal_check_tables::obligations::AssemblyInstructionCheck as Check;
            let checks: &[Check] = match kind {
                terminal_psi::PrivilegeExitKind::InterruptReturn
                | terminal_psi::PrivilegeExitKind::InterruptReturnFullContext => &[
                    Check::IretCanonicalRip,
                    Check::IretCanonicalRsp,
                    Check::IretSelectors,
                    Check::TrapSafeRflags,
                ],
                terminal_psi::PrivilegeExitKind::SystemReturn => &[
                    Check::SysretCanonicalUserRip,
                    Check::TrapSafeRflags,
                    Check::SysretStarConfiguration,
                    Check::SysretLstarConfiguration,
                ],
                terminal_psi::PrivilegeExitKind::SystemReturnFullContext => &[
                    Check::SysretCanonicalUserRip,
                    Check::SysretCanonicalUserRsp,
                    Check::TrapSafeRflags,
                    Check::SysretStarConfiguration,
                    Check::SysretLstarConfiguration,
                ],
            };
            for &check in checks {
                minted.owed(
                    ObligationKind::AssemblyInstructionContract { site, check },
                    before,
                    concerns,
                )?;
            }
        }
        // Argument-passing edges and non-dispatch edges entering a block
        // invariant require an arrival check at the edge, where incoming values are visible.
        let is_dispatch = matches!(block.terminator, Terminator::StructuralCase { .. });
        for (edge, target) in block.terminator.successor_edges() {
            let has_runtime_args = block
                .terminator
                .successors_with_runtime_arguments()
                .any(|(arg_edge, _)| arg_edge == edge);
            let has_invariant = !is_dispatch
                && module
                    .proofs
                    .scalar_block_invariants
                    .iter()
                    .any(|invariant| invariant.machine == lowered.id && invariant.header == target);
            if !has_runtime_args && !has_invariant {
                continue;
            }
            let kind = ObligationKind::ArrivalInvariant { edge };
            minted.owed(kind, ProgramPoint::Edge(edge), concerns)?;
        }
        if let Terminator::Return { edge, .. }
        | Terminator::ReturnUnit { edge, .. }
        | Terminator::ReturnStructural { edge, .. } = &block.terminator
            && !returned
                .is_uninhabited_return(&block.terminator, inhabitation)
                .map_err(|detail| minted.foreign(Construct::Block(block.id), detail))?
        {
            minted.returns(lowered, block.id, *edge)?;
        }
    }

    // Ranked cycles require one shared well-foundedness check and one rank
    // comparison per internal edge (control_flow.md).
    for (kind, point, concerns) in crate::rankings::owed(lowered) {
        minted.owed(kind, point, concerns)?;
    }

    for (obligation, row) in tables.obligations.iter() {
        let concerns = Construct::Obligation(obligation);
        match row.kind {
            ObligationKind::DataDomain { operation, .. } => {
                let before = before_operation
                    .get(index(operation.get()))
                    .copied()
                    .flatten()
                    .ok_or_else(|| {
                        minted.foreign(concerns, "a data requires obligation names no operation")
                    })?;
                if row.created_at != before {
                    return Err(minted.foreign(
                        concerns,
                        "an obligation is not created at the point of what owes it",
                    ));
                }
            }
            ObligationKind::OperationSafety { .. }
            | ObligationKind::AssemblyInstructionContract { .. }
            | ObligationKind::TheoremRequirement { .. }
            | ObligationKind::CallRequirement { .. }
            | ObligationKind::CollectionRequirement { .. }
            | ObligationKind::NormalGuarantee { .. }
            | ObligationKind::PublishedGuarantee { .. }
            | ObligationKind::ArrivalInvariant { .. }
            | ObligationKind::CrashCoverage { .. }
            | ObligationKind::IntegerWidthPositive { .. }
            | ObligationKind::RecordIndexCompatibility { .. }
            | ObligationKind::WellFoundedness { .. }
            | ObligationKind::RankComparison { .. } => {
                if !minted.obligations[index(obligation.get())] {
                    return Err(minted.foreign(
                        concerns,
                        "an obligation row that nothing in the lowered form owes",
                    ));
                }
            }
            // Membership and irrefutable-case checks introduce no premise;
            // nominal checking validates their place or SSA value directly.
            ObligationKind::ExecutableMembership { .. }
            | ObligationKind::IrrefutableCase { .. } => {}
            // Unsupported kinds are refused when their goals are checked (`goal`).
            ObligationKind::Claim { .. }
            | ObligationKind::Loan { .. }
            | ObligationKind::RestorationWindow { .. }
            | ObligationKind::DomainDebt { .. }
            | ObligationKind::EstablishmentDebt { .. } => {}
        }
    }
    // Invocation rows introduce callee `ensures` facts after calls, so an
    // unclaimed row would inject an unproven premise.
    if let Some((_, invocation, _)) = minted
        .invocations
        .iter()
        .filter(|(_, _, claimed)| !claimed)
        .min_by_key(|(_, invocation, _)| *invocation)
    {
        let concerns = Construct::Invocation(*invocation);
        return Err(minted.foreign(
            concerns,
            "an invocation row restates no call of this machine",
        ));
    }
    if minted.collection_contracts.iter().any(|claimed| !claimed) {
        return Err(minted.foreign(
            Construct::Machine,
            "a collection contract row restates no indexing, range, or view operation of this machine",
        ));
    }
    Ok(minted.normal_guarantees)
}

/// Computes logical parameter positions (including structural and erased
/// parameters) for scalar parameters, shared by width and value validation.
fn scalar_formals_with_origins(
    id: MachineId,
    lowered: &TerminalMachine,
    tables: &MachineTables,
) -> Checked<Vec<(ValueDeclaration, ValueOrigin)>> {
    let foreign = |value: ValueId, detail: &str| {
        refusal(
            RefusalReason::ForeignIdentity,
            id,
            Construct::Value(value),
            detail,
        )
    };
    let mut formals =
        Vec::with_capacity(lowered.parameters.len() + lowered.erased_scalar_formals.len());
    // Parameter positions span all parameters, including erased ones. Since
    // erased scalar parameters have no runtime lane, their table rows supply
    // their positions; verify they strictly increase in bounds, then assign
    // remaining positions to runtime parameters in order.
    let erased = &lowered.contract.erased_scalar_formals;
    let total = lowered.parameter_order.len() + erased.len();
    let mut erased_positions = Vec::with_capacity(erased.len());
    for formal in erased {
        let position = match tables.values.get(formal.id).map(|row| row.origin) {
            Some(ValueOrigin::MachineParameter { position }) => position,
            _ => return Err(foreign(formal.id, "an erased formal's row is not a formal")),
        };
        let increasing = !erased_positions
            .last()
            .is_some_and(|last| *last >= position);
        if !increasing || usize::try_from(position).map_or(true, |position| position >= total) {
            return Err(foreign(
                formal.id,
                "an erased formal's position is out of order or past the formals",
            ));
        }
        erased_positions.push(position);
        formals.push((*formal, ValueOrigin::MachineParameter { position }));
    }
    let mut runtime_positions = (0..total)
        .map(|position| crate::position(position, id))
        .collect::<Checked<Vec<u32>>>()?
        .into_iter()
        .filter(|position| erased_positions.binary_search(position).is_err());
    let mut scalars = lowered.parameters.iter();
    for kind in &lowered.parameter_order {
        let Some(position) = runtime_positions.next() else {
            break;
        };
        if !matches!(kind, BoundaryParameterKind::Scalar) {
            continue;
        }
        let Some(formal) = scalars.next() else {
            break;
        };
        formals.push((*formal, ValueOrigin::MachineParameter { position }));
    }
    if let Some(formal) = scalars.next() {
        return Err(foreign(
            formal.id,
            "a scalar formal has no position among the formals",
        ));
    }
    Ok(formals)
}

/// Verifies that `tables.values` matches every value `lowered` declares
/// (parameters, scalar result, block parameters, and scalar operation results)
/// in ID, type, and origin. Entry storage observations are the only rows not
/// declared by operations (`places` checks them against parameter types).
fn values_are_declared(
    id: MachineId,
    lowered: &TerminalMachine,
    tables: &MachineTables,
) -> Checked<()> {
    let foreign = |value: ValueId, detail: &str| {
        refusal(
            RefusalReason::ForeignIdentity,
            id,
            Construct::Value(value),
            detail,
        )
    };
    let mut seen = vec![0u64; tables.values.len().div_ceil(64)];
    let mut first_mismatch = usize::MAX;
    let mut declare = |value: ValueDeclaration, origin: ValueOrigin| -> Checked<()> {
        let position = index(value.id.get());
        let row = tables
            .values
            .get(value.id)
            .ok_or_else(|| foreign(value.id, "the lowered form declares a value with no row"))?;
        let mask = 1u64 << (position % 64);
        let word = &mut seen[position / 64];
        if *word & mask != 0 {
            return Err(foreign(
                value.id,
                "the lowered form declares one value twice",
            ));
        }
        *word |= mask;
        // Report declaration errors first, then row mismatches in table order.
        if row.scalar_type != value.scalar_type || row.origin != origin {
            first_mismatch = first_mismatch.min(position);
        }
        Ok(())
    };
    for (formal, origin) in scalar_formals_with_origins(id, lowered, tables)? {
        declare(formal, origin)?;
    }
    if let TerminalMachineResult::Scalar(result) = &lowered.result {
        declare(*result, ValueOrigin::MachineResult)?;
    }
    for block in &lowered.blocks {
        for (position, parameter) in block
            .parameters
            .iter()
            .chain(&block.erased_scalar_formals)
            .enumerate()
        {
            declare(
                *parameter,
                ValueOrigin::BlockParameter {
                    block: block.id,
                    position: crate::position(position, id)?,
                },
            )?;
        }
        for operation in &block.operations {
            if let Some(result) = operation.result.as_scalar() {
                declare(result, ValueOrigin::Operation(operation.id))?;
            }
        }
    }
    for (position, (value, row)) in tables.values.iter().enumerate() {
        if position == first_mismatch {
            return Err(foreign(
                value,
                "a value row is not the value the lowered form declares under its identity",
            ));
        }
        if seen[position / 64] & (1u64 << (position % 64)) == 0
            && !row.origin.is_storage_observation()
        {
            return Err(foreign(
                value,
                "a value row that nothing in the lowered form declares",
            ));
        }
    }
    Ok(())
}

impl Minted<'_> {
    /// Claims one `NormalGuarantee` per `ensures` clause on return edge `exit`.
    /// Duplicate rows stay unclaimed and fail later.
    fn returns(&mut self, lowered: &TerminalMachine, block: BlockId, exit: EdgeId) -> Checked<()> {
        for (clause, ensures) in lowered.contract.ensures.iter().enumerate() {
            let clause = crate::position(clause, self.machine)?;
            let kind = ObligationKind::NormalGuarantee {
                exit,
                clause,
                published: ensures.obligation,
            };
            let obligation = self
                .normal_guarantees
                .get(exit, clause, ensures.obligation)
                .ok_or_else(|| {
                    self.foreign(
                        Construct::Block(block),
                        "a normal return owes a guarantee with no row",
                    )
                })?;
            self.claim(obligation, kind, ProgramPoint::Edge(exit))?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod opaque_extent_tests {
    use super::*;

    #[test]
    fn only_an_explicit_abstract_referent_excludes_unknown_storage_from_extent_search() {
        let mut module = terminal_psi::TerminalModule::declarations();
        let mut identities = terminal_psi::TerminalIdentityTableBuilder::default();
        let identity = identities.intern("opaque extent search");
        module.identities = identities.build();
        let id = StructuralTypeId::new(1).unwrap();
        assert!(
            contains_parameter_extent(&module, id),
            "a missing declaration cannot bypass the dependent-call check"
        );
        module
            .types
            .structural_referents
            .push(terminal_psi::StructuralReferentIdentity {
                id,
                identity,
                foreign_descriptor: true,
                abstract_opaque: false,
            });
        assert!(
            contains_parameter_extent(&module, id),
            "a referent row alone grants no opacity authority"
        );
        module.types.structural_referents[0].abstract_opaque = true;
        assert!(!contains_parameter_extent(&module, id));
        module
            .types
            .structural_types
            .push(terminal_psi::StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                quotient_carrier: None,
                id,
                identity,
                owns_linear_claim: false,
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: terminal_psi::StructuralTypeShape::FixedArray {
                    element: StructuralTypeId::new(2).unwrap(),
                    length: terminal_psi::ArrayExtent::Parameter {
                        owner: MachineId::new(1).unwrap(),
                        value: ValueId::new(1).unwrap(),
                    },
                },
                scalar_restriction: None,
                requires: Vec::new(),
            });
        assert!(
            contains_parameter_extent(&module, id),
            "an opaque marker cannot hide a concrete parameter extent"
        );
    }

    #[test]
    fn classifier_handles_cycles_and_reused_lookups() {
        let mut module = terminal_psi::TerminalModule::declarations();
        let mut identities = terminal_psi::TerminalIdentityTableBuilder::default();
        let identity = identities.intern("cycle extent search");
        module.identities = identities.build();
        let make_decl = |raw: u64,
                         quotient_carrier: Option<StructuralTypeId>,
                         shape: terminal_psi::StructuralTypeShape| {
            terminal_psi::StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                quotient_carrier,
                id: StructuralTypeId::new(raw).unwrap(),
                identity,
                owns_linear_claim: false,
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape,
                scalar_restriction: None,
                requires: Vec::new(),
            }
        };
        let t1 = StructuralTypeId::new(1).unwrap();
        let t2 = StructuralTypeId::new(2).unwrap();
        let t3 = StructuralTypeId::new(3).unwrap();
        let t4 = StructuralTypeId::new(4).unwrap();
        let t5 = StructuralTypeId::new(5).unwrap();
        let opaque = StructuralTypeId::new(6).unwrap();
        module
            .types
            .structural_referents
            .push(terminal_psi::StructuralReferentIdentity {
                id: opaque,
                identity,
                foreign_descriptor: true,
                abstract_opaque: true,
            });
        // t1 <-> t2 pure cycle with literal array over abstract opaque element -> false.
        // t3 -> t4 parameter array -> true.
        // t5 -> t1 + literal array of t3 -> true (must not be poisoned by clean t1).
        module.types.structural_types.push(make_decl(
            1,
            Some(t2),
            terminal_psi::StructuralTypeShape::FixedArray {
                element: opaque,
                length: terminal_psi::ArrayExtent::Literal(4),
            },
        ));
        module.types.structural_types.push(make_decl(
            2,
            Some(t1),
            terminal_psi::StructuralTypeShape::FixedArray {
                element: opaque,
                length: terminal_psi::ArrayExtent::Literal(8),
            },
        ));
        module.types.structural_types.push(make_decl(
            3,
            None,
            terminal_psi::StructuralTypeShape::FixedArray {
                element: t4,
                length: terminal_psi::ArrayExtent::Literal(2),
            },
        ));
        module.types.structural_types.push(make_decl(
            4,
            None,
            terminal_psi::StructuralTypeShape::FixedArray {
                element: opaque,
                length: terminal_psi::ArrayExtent::Parameter {
                    owner: MachineId::new(1).unwrap(),
                    value: ValueId::new(1).unwrap(),
                },
            },
        ));
        module.types.structural_types.push(make_decl(
            5,
            Some(t1),
            terminal_psi::StructuralTypeShape::FixedArray {
                element: t3,
                length: terminal_psi::ArrayExtent::Literal(3),
            },
        ));

        let mut classifier = ParameterExtentClassifier::new(&module);
        for _ in 0..3 {
            assert!(!classifier.contains(t1));
            assert!(!classifier.contains(t2));
            assert!(classifier.contains(t3));
            assert!(classifier.contains(t4));
            assert!(classifier.contains(t5));
            assert!(!classifier.contains(opaque));
        }
    }

    #[test]
    fn overflow_visited_ids_handles_inline_spill_and_clear_reuse() {
        let mut visited = OverflowVisitedIds::default();
        for raw in (1000u64..1016u64).rev() {
            let id = StructuralTypeId::new(raw).unwrap();
            assert!(visited.insert(id));
            assert!(!visited.insert(id));
        }
        assert!(visited.slots.is_none());

        for raw in (2000u64..2024u64).rev() {
            let id = StructuralTypeId::new(raw).unwrap();
            assert!(visited.insert(id));
            assert!(!visited.insert(id));
        }
        assert!(visited.slots.is_some());
        assert!(!visited.insert(StructuralTypeId::new(1005).unwrap()));
        assert!(!visited.insert(StructuralTypeId::new(2010).unwrap()));

        // Clearing keeps the allocated slot buffer and resets membership cleanly.
        visited.clear();
        assert!(visited.insert(StructuralTypeId::new(1005).unwrap()));
        assert!(!visited.insert(StructuralTypeId::new(1005).unwrap()));
        assert!(visited.insert(StructuralTypeId::new(2010).unwrap()));
    }
}

#[cfg(test)]
mod dirty_reset_tests {
    use super::*;

    #[test]
    fn overflow_visited_ids_resets_only_dirty_slots_without_stale_leakage() {
        let mut visited = OverflowVisitedIds::default();
        for raw in 1..=60u64 {
            let id = StructuralTypeId::new(raw).expect("nonzero");
            assert!(visited.insert(id));
        }
        let warm_slot_len = visited.slots.as_ref().expect("spilled to slots").len();
        assert!(warm_slot_len >= 64);

        visited.clear();
        assert!(visited.entries.is_empty());
        assert!(visited.dirty_slots.is_empty());
        assert_eq!(visited.slots.as_ref().unwrap().len(), warm_slot_len);
        assert!(
            visited
                .slots
                .as_ref()
                .unwrap()
                .iter()
                .all(|&slot| slot == EMPTY_OVERFLOW_VISITED_SLOT)
        );
        for raw in 1..=60u64 {
            let id = StructuralTypeId::new(raw).expect("nonzero");
            assert!(!visited.contains(id));
        }

        // Subsequent small query touches only 1 dirty slot and clears cleanly.
        let single = StructuralTypeId::new(999).expect("nonzero");
        assert!(visited.insert(single));
        assert_eq!(visited.dirty_slots.len(), 1);
        visited.clear();
        assert!(!visited.contains(single));
        assert!(
            visited
                .slots
                .as_ref()
                .unwrap()
                .iter()
                .all(|&slot| slot == EMPTY_OVERFLOW_VISITED_SLOT)
        );
    }
}
