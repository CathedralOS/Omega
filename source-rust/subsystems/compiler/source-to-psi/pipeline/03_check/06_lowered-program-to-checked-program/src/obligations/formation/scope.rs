// Owns the symbolic `Scope`, logical observation table, and open-addressed
// `ProvedGoals` cache used while forming declaration clauses.

use crate::discharge::Hypotheses;
use proof_admission::ProofEvidenceEnvelope;
use std::borrow::Cow;
use std::collections::VecDeque;

use semantic_vocabulary::{
    CanonicalStructuralPathSegment as Segment, ContentPlaceVersion as Version, MachineId,
    ObligationId, PlaceId, Proposition, PropositionContext, ScalarTerm, ScalarType,
    StructuralTypeId, ValueId,
};
use terminal_check_tables::{Checked, Construct, Refusal, RefusalReason};
use terminal_psi::{StructuralAccess, TerminalModule, ValueDeclaration};
use terminal_semantics::substitution::clauses::{ClauseBindings, substitute_clause};

use super::checking::{owes, roots as parameter_roots};

#[derive(Clone, Copy)]
pub(super) struct Root {
    pub(super) place: PlaceId,
    pub(super) ty: StructuralTypeId,
    pub(super) access: StructuralAccess,
    pub(super) result: bool, // True only for the return root, which stays hidden until `completion` is set.
    pub(super) parameter_position: Option<u32>, // `Some` for signature parameters; `None` for results and data-domain subjects.
}

#[derive(Clone, PartialEq, Eq)]
pub(super) enum Observation {
    Input(ValueId),
    Field(Version, usize, Vec<Segment>),
    Indexed(
        Version,
        usize,
        Vec<semantic_vocabulary::ScalarReadProjection>,
    ),
    Extent(Version, usize, Vec<Segment>),
    BytePredicate(
        Version,
        usize,
        Vec<Segment>,
        semantic_vocabulary::ByteSequencePredicate,
    ),
    Case(
        Version,
        usize,
        Vec<Segment>,
        semantic_vocabulary::StructuralCaseId,
    ),
    Computed(ScalarTerm),
}

#[derive(Clone)]
pub(super) struct Value {
    pub(super) observation: Observation,
    pub(super) ty: ScalarType,
}

const PROVED_GOALS_INLINE_THRESHOLD: usize = 16;
const EMPTY_PROVED_GOAL_SLOT: u32 = u32::MAX;

fn proved_goal_hash(goal: &Proposition) -> u64 {
    use std::hash::BuildHasher;
    arena::BuildIndexHasher.hash_one(goal)
}

fn encode_proved_goal_slot(entry_index: usize) -> u32 {
    u32::try_from(entry_index)
        .ok()
        .filter(|&slot| slot != EMPTY_PROVED_GOAL_SLOT)
        .expect("ProvedGoals entry index fits in u32 slot")
}

fn place_proved_goal_slot(slots: &mut [u32], hash: u64, entry_index: usize) {
    let slot_value = encode_proved_goal_slot(entry_index);
    let mask = slots.len() - 1;
    let mut slot_position = (hash as usize) & mask;
    loop {
        if slots[slot_position] == EMPTY_PROVED_GOAL_SLOT {
            slots[slot_position] = slot_value;
            return;
        }
        slot_position = (slot_position + 1) & mask;
    }
}

// Small-set-optimized cache of proved goals: scans `entries` linearly up to
// `PROVED_GOALS_INLINE_THRESHOLD` (16), then builds a power-of-two open-addressed
// `slots` table using backward-shift deletion and `swap_remove` slot relocation
// so removals never leave tombstones.
#[derive(Clone, Default)]
pub(super) struct ProvedGoals {
    entries: Vec<(u64, Proposition)>,
    slots: Option<std::sync::Arc<[u32]>>,
}

impl ProvedGoals {
    fn find_entry_and_slot(&self, goal: &Proposition, hash: u64) -> Option<(usize, usize)> {
        let Some(slots) = self.slots.as_deref() else {
            return self
                .entries
                .iter()
                .position(|(entry_hash, entry)| *entry_hash == hash && entry == goal)
                .map(|entry_index| (entry_index, 0));
        };
        let mask = slots.len() - 1;
        let mut slot_position = (hash as usize) & mask;
        loop {
            let slot_value = slots[slot_position];
            if slot_value == EMPTY_PROVED_GOAL_SLOT {
                return None;
            }
            let entry_index = slot_value as usize;
            let (entry_hash, entry) = &self.entries[entry_index];
            if *entry_hash == hash && entry == goal {
                return Some((entry_index, slot_position));
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn rebuild_slots(&mut self, capacity: usize) {
        let mut slots = vec![EMPTY_PROVED_GOAL_SLOT; capacity];
        for (entry_index, &(entry_hash, _)) in self.entries.iter().enumerate() {
            place_proved_goal_slot(&mut slots, entry_hash, entry_index);
        }
        self.slots = Some(std::sync::Arc::from(slots));
    }

    pub(super) fn contains(&self, goal: &Proposition) -> bool {
        if self.entries.is_empty() {
            return false;
        }
        let hash = proved_goal_hash(goal);
        self.find_entry_and_slot(goal, hash).is_some()
    }

    pub(super) fn insert(&mut self, goal: Proposition) -> bool {
        let hash = proved_goal_hash(&goal);
        if self.find_entry_and_slot(&goal, hash).is_some() {
            return false;
        }
        let entry_index = self.entries.len();
        self.entries.push((hash, goal));
        let entry_count = self.entries.len();
        if entry_count > PROVED_GOALS_INLINE_THRESHOLD {
            match self.slots.as_mut() {
                None => {
                    let capacity = entry_count
                        .saturating_mul(2)
                        .max(PROVED_GOALS_INLINE_THRESHOLD * 2)
                        .next_power_of_two();
                    self.rebuild_slots(capacity);
                }
                Some(slots) if entry_count.saturating_mul(4) >= slots.len().saturating_mul(3) => {
                    let capacity = slots.len().saturating_mul(2);
                    self.rebuild_slots(capacity);
                }
                Some(slots_arc) => {
                    let capacity = slots_arc.len();
                    if let Some(slots) = std::sync::Arc::get_mut(slots_arc) {
                        place_proved_goal_slot(slots, hash, entry_index);
                    } else {
                        self.rebuild_slots(capacity);
                    }
                }
            }
        }
        true
    }

    pub(super) fn remove(&mut self, goal: &Proposition) -> bool {
        if self.entries.is_empty() {
            return false;
        }
        let hash = proved_goal_hash(goal);
        let Some((entry_index, slot_position)) = self.find_entry_and_slot(goal, hash) else {
            return false;
        };
        if let Some(slots_arc) = self.slots.as_mut() {
            let capacity = slots_arc.len();
            if let Some(slots) = std::sync::Arc::get_mut(slots_arc) {
                let mask = slots.len() - 1;
                let mut empty_slot = slot_position;
                let mut scan_slot = (empty_slot + 1) & mask;
                while slots[scan_slot] != EMPTY_PROVED_GOAL_SLOT {
                    let candidate_slot = slots[scan_slot];
                    let candidate_index = candidate_slot as usize;
                    let natural_slot = (self.entries[candidate_index].0 as usize) & mask;
                    let distance_to_empty = empty_slot.wrapping_sub(natural_slot) & mask;
                    let distance_to_scan = scan_slot.wrapping_sub(natural_slot) & mask;
                    if distance_to_empty < distance_to_scan {
                        slots[empty_slot] = candidate_slot;
                        empty_slot = scan_slot;
                    }
                    scan_slot = (scan_slot + 1) & mask;
                }
                slots[empty_slot] = EMPTY_PROVED_GOAL_SLOT;
                self.entries.swap_remove(entry_index);
                let moved_from = self.entries.len();
                if moved_from == 0 {
                    self.slots = None;
                } else if entry_index < moved_from {
                    let moved_from_slot = encode_proved_goal_slot(moved_from);
                    let entry_slot = encode_proved_goal_slot(entry_index);
                    let moved_hash = self.entries[entry_index].0;
                    let mut probe_slot = (moved_hash as usize) & mask;
                    while slots[probe_slot] != EMPTY_PROVED_GOAL_SLOT {
                        if slots[probe_slot] == moved_from_slot {
                            slots[probe_slot] = entry_slot;
                            break;
                        }
                        probe_slot = (probe_slot + 1) & mask;
                    }
                }
            } else {
                self.entries.swap_remove(entry_index);
                if self.entries.is_empty() {
                    self.slots = None;
                } else {
                    self.rebuild_slots(capacity);
                }
            }
        } else {
            self.entries.swap_remove(entry_index);
        }
        true
    }
}

#[derive(Clone)]
struct FormationProof {
    context: PropositionContext,
    goal: Proposition,
    hypotheses: Hypotheses,
    evidence: ProofEvidenceEnvelope,
}

#[derive(Clone, Default)]
pub(super) struct Facts {
    pub(super) values: Vec<Value>,
    pub(super) value_types: Vec<ScalarType>,
    pub(super) premises: Vec<Proposition>,
    pub(super) equations: Vec<Proposition>,
    // Only active inside clauses_complete. No speculative facts escape that call.
    pending: Option<VecDeque<FormationProof>>,
    /// Goals proved (provisionally during a batch) under an active prefix of this
    /// scope's append-only values, premises, and equations. Each entry records
    /// `premises.len()` when proved so `pop_implication_premise` discards any
    /// goal that could have depended on popped temporary premises.
    pub(super) proved_goals: ProvedGoals,
    pub(super) proved_log: Vec<(usize, Proposition)>,
}

// Clause substitution only appends facts. Keep queued proofs and the goal
// cache on the same prefix when an unformed clause needs another attempt.
struct ClauseCheckpoint {
    values: usize,
    premises: usize,
    equations: usize,
    proved: usize,
    pending: usize,
}

impl Facts {
    fn checkpoint(&self) -> ClauseCheckpoint {
        ClauseCheckpoint {
            values: self.values.len(),
            premises: self.premises.len(),
            equations: self.equations.len(),
            proved: self.proved_log.len(),
            pending: self.pending.as_ref().map_or(0, VecDeque::len),
        }
    }

    /// Drop every fact and keep the allocations. The exhaustive pattern makes
    /// a new field choose how it resets.
    fn clear(&mut self) {
        let Self {
            values,
            value_types,
            premises,
            equations,
            pending,
            proved_goals: ProvedGoals { entries, slots },
            proved_log,
        } = self;
        values.clear();
        value_types.clear();
        premises.clear();
        equations.clear();
        *pending = None;
        entries.clear();
        *slots = None;
        proved_log.clear();
    }

    fn restore(&mut self, checkpoint: ClauseCheckpoint) {
        self.values.truncate(checkpoint.values);
        self.value_types.truncate(checkpoint.values);
        self.premises.truncate(checkpoint.premises);
        self.equations.truncate(checkpoint.equations);
        for (_, goal) in self.proved_log.drain(checkpoint.proved..).rev() {
            self.proved_goals.remove(&goal);
        }
        if let Some(pending) = &mut self.pending {
            pending.truncate(checkpoint.pending);
        }
    }
}

impl<'a> From<&'a Facts> for crate::known::ProofValues<'a> {
    #[inline]
    fn from(facts: &'a Facts) -> Self {
        Self::ScalarTypes(&facts.value_types)
    }
}

pub(super) enum BindingError {
    Malformed(&'static str),
    Violation(&'static str),
    Unsupported(&'static str),
    Unproved {
        error: Refusal,
        requirement: &'static str,
    },
}

impl From<&'static str> for BindingError {
    fn from(value: &'static str) -> Self {
        Self::Unsupported(value)
    }
}

/// Allocations one worker task hands from each contract's scope to the next.
/// Only capacity carries over: a scope empties all three before it starts.
#[derive(Default)]
pub(super) struct FormationScopeScratch {
    roots: Vec<Root>,
    subject_prefix: Vec<Segment>,
    facts: Facts,
}

pub(super) struct Scope<'a, 'activity> {
    pub(super) module: &'a TerminalModule,
    pub(super) type_index: &'a terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'a>,
    pub(super) diagnostic: MachineId,
    pub(super) inputs: &'a [ValueDeclaration],
    pub(super) result: Option<ValueDeclaration>,
    pub(super) roots: Vec<Root>,
    pub(super) subject_root: Option<(PlaceId, usize)>, // Temporary alias mapping a domain predicate's subject place to a contract root index.
    pub(super) subject_prefix: Vec<Segment>, // Path prefix prepended while forming nested inline carrier defaults.
    pub(super) completion: bool, // False during entry/requires formation; true unlocks the result and completion-phase versions.
    pub(super) connective_premises: bool, // False for pure predicate definitions so conjuncts cannot assume earlier conjuncts.
    pub(super) facts: Facts,
    pub(super) activity: &'activity mut crate::ProofSearchActivity,
}

impl<'a, 'activity> Scope<'a, 'activity> {
    pub(super) fn for_signature(
        module: &'a TerminalModule,
        type_index: &'a terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'a>,
        diagnostic: MachineId,
        inputs: &'a [ValueDeclaration],
        structural_parameters: &[terminal_psi::StructuralParameterDeclaration],
        result: &terminal_psi::TerminalMachineResult,
        activity: &'activity mut crate::ProofSearchActivity,
    ) -> Self {
        Self::for_signature_reusing(
            FormationScopeScratch::default(),
            module,
            type_index,
            diagnostic,
            inputs,
            structural_parameters,
            result,
            activity,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn for_signature_reusing(
        scratch: FormationScopeScratch,
        module: &'a TerminalModule,
        type_index: &'a terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'a>,
        diagnostic: MachineId,
        inputs: &'a [ValueDeclaration],
        structural_parameters: &[terminal_psi::StructuralParameterDeclaration],
        result: &terminal_psi::TerminalMachineResult,
        activity: &'activity mut crate::ProofSearchActivity,
    ) -> Self {
        let FormationScopeScratch {
            mut roots,
            mut subject_prefix,
            mut facts,
        } = scratch;
        subject_prefix.clear();
        facts.clear();
        roots.clear();
        roots.extend(parameter_roots(structural_parameters));
        if let Some(result) = result.structural() {
            roots.push(Root {
                place: result.place,
                ty: result.structural_type,
                access: StructuralAccess::Owned,
                result: true,
                parameter_position: None,
            });
        }
        Self {
            module,
            type_index,
            diagnostic,
            inputs,
            result: result.scalar(),
            roots,
            subject_root: None,
            subject_prefix,
            completion: false,
            connective_premises: true,
            facts,
            activity,
        }
    }

    pub(super) fn into_scratch(self) -> FormationScopeScratch {
        FormationScopeScratch {
            roots: self.roots,
            subject_prefix: self.subject_prefix,
            facts: self.facts,
        }
    }

    pub(super) fn data_subject(
        module: &'a TerminalModule,
        type_index: &'a terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'a>,
        diagnostic: MachineId,
        subject: PlaceId,
        carrier: StructuralTypeId,
        activity: &'activity mut crate::ProofSearchActivity,
    ) -> Self {
        Self {
            module,
            type_index,
            diagnostic,
            inputs: &[],
            result: None,
            roots: vec![Root {
                place: subject,
                ty: carrier,
                access: StructuralAccess::Owned,
                result: false,
                parameter_position: None,
            }],
            subject_root: None,
            subject_prefix: Vec::new(),
            completion: false,
            connective_premises: true,
            facts: Facts::default(),
            activity,
        }
    }
}

impl Scope<'_, '_> {
    pub(super) fn subject_path<'path>(&self, path: &'path [Segment]) -> Cow<'path, [Segment]> {
        if self.subject_prefix.is_empty() {
            Cow::Borrowed(path)
        } else {
            Cow::Owned([self.subject_prefix.as_slice(), path].concat())
        }
    }

    pub(super) fn descriptor_extent(
        &mut self,
        version: Version,
        index: usize,
        root: Root,
        path: Vec<Segment>,
        value_type: semantic_vocabulary::IntegerType,
    ) -> Result<ScalarTerm, BindingError> {
        let selected =
            terminal_semantics::canonical_structural_path_tip(self.type_index, root.ty, &path)
                .ok_or(BindingError::Malformed(
                    "contract extent has no exact declared descriptor",
                ))?;
        // A borrowed byte view is a descriptor with a count, exactly as an
        // element view is (byte_views.md, "Collection view establishment"):
        // `out.length` of a `@mutable [u8]` formal is that count.
        if !matches!(
            selected.shape,
            terminal_psi::StructuralTypeShape::ElementView { .. }
                | terminal_psi::StructuralTypeShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                )
        ) {
            return Err(BindingError::Malformed(
                "contract extent is not a borrowed view",
            ));
        }
        // A shared loan keeps its descriptor count through completion.
        // A direct borrowed view parameter (empty path) also keeps its
        // descriptor count across the call: element writes mutate only the
        // viewed contents, never the parameter's own descriptor header.
        // A replaceable descriptor behind a mutable container or reference
        // needs a fact about its current count before a completion clause can
        // use it as an index bound.
        let stable = root.access == StructuralAccess::SharedBorrow
            || (root.access == StructuralAccess::Owned && !path.contains(&Segment::Referent))
            || path.is_empty();
        let version = if root.parameter_position.is_some()
            && (!self.completion || stable || version == Version::Entry)
        {
            Version::Entry
        } else {
            Version::Current
        };
        self.observe(
            Observation::Extent(version, index, path),
            ScalarType::Integer(value_type),
        )
    }

    pub(super) fn observe(
        &mut self,
        observation: Observation,
        ty: ScalarType,
    ) -> Result<ScalarTerm, BindingError> {
        if let Some(index) = self
            .facts
            .values
            .iter()
            .position(|value| value.observation == observation)
        {
            if self.facts.values[index].ty != ty {
                return Err(BindingError::Malformed(
                    "contract observation has inconsistent scalar types",
                ));
            }
            return Ok(ScalarTerm::value(
                ValueId::new(index as u64 + 1).expect("nonzero"),
                ty,
            ));
        }
        let id = ValueId::new(self.facts.values.len() as u64 + 1).ok_or(
            BindingError::Malformed("contract logical value identity overflow"),
        )?;
        let subject = ScalarTerm::value(id, ty);
        if let Observation::Indexed(_, root_index, path) = &observation {
            if let Some(bound) = terminal_semantics::structural_observation_bound(path, &subject) {
                self.facts.equations.push(bound);
            }
            if let Some(root) = self.roots.get(*root_index)
                && let Some(upper) = terminal_semantics::structural_observation_upper_bound(
                    &self.module.types.structural_types,
                    root.ty,
                    path,
                    &subject,
                )
            {
                self.facts.equations.push(upper);
            }
        }
        self.facts.values.push(Value { observation, ty });
        self.facts.value_types.push(ty);
        Ok(subject)
    }

    fn verify_formation(&self, mut pending: VecDeque<FormationProof>) -> bool {
        while let Some(mut first) = pending.pop_front() {
            let context = std::mem::take(&mut first.context);
            let identity = first.evidence.identity;
            let proof_system_marker = first.evidence.proof_system_marker;
            let group = pending.iter().take_while(|item| item.context == context);
            let rest = group.clone().count();
            let ambient = first.hypotheses.assumptions.len()
                + group
                    .map(|item| item.hypotheses.assumptions.len())
                    .sum::<usize>();
            let probe = ObligationId::new(1).expect("nonzero");
            if rest == 0 {
                let item = first;
                if crate::verify_proof_evidence(
                    &context,
                    self.diagnostic,
                    probe,
                    &item.goal,
                    &item.hypotheses.assumptions,
                    &item.hypotheses.axioms,
                    &item.evidence,
                )
                .is_err()
                {
                    return false;
                }
                continue;
            }
            let mut union = Hypotheses {
                assumptions: Vec::with_capacity(ambient),
                axioms: Vec::new(),
                assumption_rows: Vec::new(),
                axiom_rows: Vec::new(),
            };
            let mut goals = Vec::with_capacity(rest + 1);
            let mut children = Vec::with_capacity(rest + 1);
            for mut item in std::iter::once(first).chain(pending.drain(..rest)) {
                if item.evidence.proof_system_marker != proof_system_marker
                    || !union.append_formation_proof(
                        item.hypotheses,
                        &mut item.evidence.proof,
                        ambient,
                    )
                {
                    return false;
                }
                goals.push(item.goal);
                children.push(std::sync::Arc::new(item.evidence.proof));
            }
            let goal = Proposition::Conjunction(goals);
            let evidence = ProofEvidenceEnvelope {
                identity,
                proof_system_marker,
                proof: terminal_psi::ProofNode {
                    conclusion: goal.clone(),
                    rule: terminal_psi::ProofRule::ConjunctionIntroduction(children),
                },
            };
            if crate::verify_proof_evidence(
                &context,
                self.diagnostic,
                probe,
                &goal,
                &union.assumptions,
                &union.axioms,
                &evidence,
            )
            .is_err()
            {
                return false;
            }
        }
        true
    }

    pub(super) fn prove(&mut self, goal: &Proposition) -> Result<(), BindingError> {
        self.prove_requirement(
            goal,
            "contract arithmetic is not proved total before its condition",
        )
    }

    pub(super) fn prove_requirement(
        &mut self,
        goal: &Proposition,
        requirement: &'static str,
    ) -> Result<(), BindingError> {
        if self.facts.proved_goals.contains(goal) {
            return Ok(());
        }
        let unproved = |error| BindingError::Unproved { error, requirement };
        let context =
            PropositionContext::from_value_types_and_places(
                self.facts.values.iter().enumerate().map(|(index, value)| {
                    (ValueId::new(index as u64 + 1).expect("nonzero"), value.ty)
                }),
                self.roots.iter().filter_map(|root| {
                    use semantic_vocabulary::StructuralPlaceKind;
                    let kind = if let Some(position) = root.parameter_position {
                        StructuralPlaceKind::Parameter { position }
                    } else if root.result && self.completion {
                        StructuralPlaceKind::Result
                    } else {
                        return None;
                    };
                    Some((root.place, kind))
                }),
            )
            .map_err(|_| {
                BindingError::Malformed(
                    "contract logical inputs have conflicting value or place declarations",
                )
            })?;
        let probe = ObligationId::new(1).expect("nonzero");
        let proof_evidence = crate::search_proof_evidence(
            &context,
            &self.facts,
            self.diagnostic,
            probe,
            goal,
            crate::prove::PropositionSlice::Contiguous(&self.facts.premises),
            crate::prove::PropositionSlice::Contiguous(&self.facts.equations),
            &[],
            self.activity,
            None,
            true,
        )
        .map_err(unproved)?;
        if let Some(pending) = &mut self.facts.pending {
            let mut evidence = proof_evidence;
            pending.push_back(FormationProof {
                context,
                goal: goal.clone(),
                hypotheses: Hypotheses::formation(
                    &self.facts.premises,
                    &self.facts.equations,
                    &mut evidence,
                ),
                evidence,
            });
        } else {
            crate::verify_proof_evidence(
                &context,
                self.diagnostic,
                probe,
                goal,
                &self.facts.premises,
                &self.facts.equations,
                &proof_evidence,
            )
            .map_err(unproved)?;
        }
        if self.facts.proved_goals.insert(goal.clone()) {
            self.facts
                .proved_log
                .push((self.facts.premises.len(), goal.clone()));
        }
        Ok(())
    }

    pub(super) fn root(&self, place: PlaceId) -> Result<(usize, Root), BindingError> {
        if let Some((expected, index)) = self.subject_root
            && place == expected
        {
            let root = *self.roots.get(index).ok_or(BindingError::Malformed(
                "contract field has no declared root",
            ))?;
            if root.result && !self.completion {
                return Err(BindingError::Malformed(
                    "contract field has an ambiguous or unavailable root",
                ));
            }
            return Ok((index, root));
        }
        let mut roots = self
            .roots
            .iter()
            .copied()
            .enumerate()
            .filter(|(_, root)| root.place == place);
        let (index, root) = roots.next().ok_or(BindingError::Malformed(
            "contract field has no declared root",
        ))?;
        if roots.next().is_some() || (root.result && !self.completion) {
            return Err(BindingError::Malformed(
                "contract field has an ambiguous or unavailable root",
            ));
        }
        Ok((index, root))
    }

    pub(super) fn error(&self, error: BindingError, owner: &str) -> Refusal {
        match error {
            BindingError::Malformed(detail) => crate::refusal(
                RefusalReason::ForeignIdentity,
                self.diagnostic,
                Construct::Machine,
                &format!("{owner}: contract term formation: {detail}"),
            ),
            BindingError::Violation(detail) => crate::refusal(
                RefusalReason::Violation,
                self.diagnostic,
                Construct::Machine,
                &format!("{owner}: contract term formation: {detail}"),
            ),
            BindingError::Unsupported(detail) => crate::refusal(
                RefusalReason::Unsupported,
                self.diagnostic,
                Construct::Machine,
                &format!("{owner}: contract term formation: {detail}"),
            ),
            BindingError::Unproved { error, requirement } => {
                let reason = match error.reason {
                    RefusalReason::Unproved(
                        terminal_check_tables::UnprovedCause::NoRuleForGoalForm,
                    ) => RefusalReason::Unsupported,
                    RefusalReason::Unsupported
                    | RefusalReason::Unproved(_)
                    | RefusalReason::Unestablished
                    | RefusalReason::NotConserved
                    | RefusalReason::Conflict
                    | RefusalReason::ConflictingLoan(_)
                    | RefusalReason::ForeignIdentity
                    | RefusalReason::Violation
                    | RefusalReason::ExceededCeiling(_) => RefusalReason::Violation,
                };
                crate::refusal(
                    reason,
                    self.diagnostic,
                    Construct::Machine,
                    &format!("{owner}: {requirement}: {}", error.detail),
                )
            }
        }
    }

    /// A clause joins the premises only after all its terms form. Retrying
    /// pending clauses permits independent bounds in either authored order;
    /// a mutually pending cycle supplies no facts and cannot make progress.
    pub(super) fn clauses<'clause>(
        &mut self,
        clauses: impl IntoIterator<Item = &'clause Proposition>,
        owner: &str,
    ) -> Checked<()> {
        self.clauses_complete(clauses, owner).map(|_| ())
    }

    /// Forms `clauses` into this scope and reports whether every conjunct
    /// bound without skipping an unserved non-owing clause.
    pub(super) fn clauses_complete<'clause>(
        &mut self,
        clauses: impl IntoIterator<Item = &'clause Proposition>,
        owner: &str,
    ) -> Checked<bool> {
        let mut pending = Vec::new();
        for clause in clauses {
            crate::proofs::conjuncts::append(clause, &mut pending);
        }
        if pending.is_empty() {
            return Ok(true);
        }
        let initial = self.facts.checkpoint();
        let exhausted = self.activity.exhausted_steps();
        self.facts.pending = Some(VecDeque::new());
        let result = self.form_clauses(pending.clone(), owner);
        let proofs = self.facts.pending.take().expect("formation batch");
        if self.verify_formation(proofs) {
            return result;
        }
        // Re-run with the original prefixes and individual checks so an invalid
        // proof gets exactly the ordinary retry order and clause diagnostic.
        self.facts.restore(initial);
        self.activity.set_exhausted_steps(exhausted);
        self.form_clauses(pending, owner)
    }

    fn form_clauses(&mut self, mut pending: Vec<&Proposition>, owner: &str) -> Checked<bool> {
        let mut complete = true;
        while !pending.is_empty() {
            let mut rest = Vec::new();
            let mut failure = None;
            let previous = pending.len();
            for clause in pending {
                let checkpoint = self.facts.checkpoint();
                match substitute_clause(clause, self) {
                    Ok(formed) => self.facts.premises.push(formed),
                    Err(error) => {
                        self.facts.restore(checkpoint);
                        // Other total clauses this scalar binding does not
                        // serve supply no premise here. Arithmetic and byte
                        // observations must bind completely in this phase;
                        // byte carrier/path errors cannot be skipped.
                        if owes([clause]) {
                            failure = Some(self.error(error, owner));
                            rest.push(clause);
                        } else {
                            complete = false;
                        }
                    }
                }
            }
            if rest.len() == previous {
                return Err(failure.expect("pending clause has a refusal"));
            }
            pending = rest;
        }
        Ok(complete)
    }

    pub(super) fn remap_integer_type(
        &mut self,
        integer: semantic_vocabulary::IntegerType,
    ) -> Result<semantic_vocabulary::IntegerType, BindingError> {
        let Some(semantic_vocabulary::IntegerWidth::Parameter(mut parameter)) = integer.width()
        else {
            return Ok(integer);
        };
        let width_type = ScalarType::Integer(semantic_vocabulary::IntegerType::width_binder());
        let ScalarTerm::Value { id, .. } = self.value(parameter.value, width_type)? else {
            return Err(BindingError::Malformed(
                "contract width parameter is not a scalar input",
            ));
        };
        parameter.value = id;
        Ok(semantic_vocabulary::IntegerType::parameterized(
            integer.sign(),
            parameter,
        ))
    }

    pub(super) fn remap_scalar_type(
        &mut self,
        value_type: ScalarType,
    ) -> Result<ScalarType, BindingError> {
        match value_type {
            ScalarType::Integer(integer) => {
                Ok(ScalarType::Integer(self.remap_integer_type(integer)?))
            }
            other @ ScalarType::UnsizedBoolean
            | other @ ScalarType::BooleanBits(_)
            | other @ ScalarType::IeeeFloat(_)
            | other @ ScalarType::Callable(_) => Ok(other),
        }
    }
}

#[cfg(test)]
mod proved_goals_tests {
    use super::*;

    fn goal(raw: u64) -> Proposition {
        Proposition::Equal(
            ScalarTerm::value(
                ValueId::new(raw).unwrap(),
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            ),
            ScalarTerm::Boolean(true),
        )
    }

    #[test]
    fn formation_batches_quotient_requirements_and_refuses_zero() {
        use artifacts::compile_timings::counters::compile_work_counters;
        use semantic_vocabulary::{IntegerMathTerm, IntegerValue};
        const CHILD: &str = "OMEGA_FORMATION_BATCH_TEST";
        if std::env::var_os(CHILD).is_none() {
            assert!(
                std::process::Command::new(std::env::current_exe().unwrap())
                    .arg("formation_batches_quotient_requirements_and_refuses_zero")
                    .env(CHILD, "1")
                    .status()
                    .unwrap()
                    .success()
            );
            return;
        }
        let id = MachineId::new(1).unwrap();
        let module = TerminalModule::for_entry(id);
        let types = terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(
            &module.types.structural_types,
        );
        let number = |value| IntegerMathTerm::literal(IntegerValue::Unsigned(value));
        let clause = |divisor| {
            Proposition::IntegerMathLessOrEqual(
                number(0),
                IntegerMathTerm::Quotient(Box::new(number(12)), Box::new(number(divisor))),
            )
        };
        for divisor in [3, 0] {
            let mut activity = crate::ProofSearchActivity::default();
            let mut scope = Scope::for_signature(
                &module,
                &types,
                id,
                &[],
                &[],
                &terminal_psi::TerminalMachineResult::Unit,
                &mut activity,
            );
            let before = compile_work_counters().kernel_verifications;
            let result = scope.clauses(&[clause(2), clause(divisor)], "requires");
            if divisor == 0 {
                let error = result.unwrap_err();
                assert!(
                    error
                        .detail
                        .contains("contract arithmetic is not proved total"),
                    "{error:?}"
                );
            } else {
                result.unwrap();
                assert_eq!(scope.facts.proved_log.len(), 2);
                assert_eq!(compile_work_counters().kernel_verifications - before, 1);
            }
        }
    }

    #[test]
    fn proved_goals_handles_inline_spill_remove_and_reinsert() {
        let mut goals = ProvedGoals::default();
        for raw in 1u64..=16u64 {
            assert!(goals.insert(goal(raw)));
            assert!(!goals.insert(goal(raw)));
        }
        assert!(goals.slots.is_none());
        assert!(goals.remove(&goal(8)));
        assert!(!goals.contains(&goal(8)));
        assert!(goals.insert(goal(8)));

        // Spill past 16 into open-addressed slots.
        for raw in 17u64..=40u64 {
            assert!(goals.insert(goal(raw)));
        }
        assert!(goals.slots.is_some());

        // Remove arbitrary middle entries and a LIFO suffix to exercise
        // backward-shift deletion and swap_remove slot relocation.
        for raw in [1u64, 5, 16, 20, 39, 40] {
            assert!(goals.remove(&goal(raw)));
            assert!(!goals.contains(&goal(raw)));
            assert!(!goals.remove(&goal(raw)));
        }
        for raw in 1u64..=40u64 {
            let removed = matches!(raw, 1 | 5 | 16 | 20 | 39 | 40);
            assert_eq!(goals.contains(&goal(raw)), !removed);
        }
        // Re-inserting removed goals succeeds and preserves all remaining entries.
        for raw in [1u64, 16, 40] {
            assert!(goals.insert(goal(raw)));
            assert!(goals.contains(&goal(raw)));
        }
    }
}
