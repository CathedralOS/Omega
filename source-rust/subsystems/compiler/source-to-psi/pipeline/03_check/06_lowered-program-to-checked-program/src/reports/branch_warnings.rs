// Finds unreachable authored branches via kernel-accepted refutations for advisory warnings, without ever discharging program obligations.

use proof_admission::{
    AcceptedFactRoute, EvidenceRoute, Obligation, ObligationClass, ProofEvidenceEnvelope,
    ProofSystemMarker, verify_obligation,
};
use semantic_vocabulary::{
    BlockId, EvidenceIdentity, MachineId, ObligationId, Proposition, PropositionContext, ScalarTerm,
};
use terminal_check_tables::edges::Destination;
use terminal_check_tables::program::Branch;
use terminal_check_tables::values::Justification;
use terminal_check_tables::{Construct, KnowledgeId, MachineTables, ProgramPoint};
use terminal_psi::TerminalMachine;

use crate::graph::Graph;
use crate::{Hypotheses, ImpossibleArm, KnowledgeIndex, ProofSearchActivity, hypotheses, prove};

/// Keep this machine's lightweight branch-warning context/graph until accepted
/// diagnostics need them, without pinning `MachineStructure` (`rankings`,
/// `join_plan`, `storage_boundaries`, `types`). Repeated requests reuse the
/// warning results and release the retained inputs.
#[derive(Default)]
pub(crate) struct Deferred {
    pending: std::sync::Mutex<Option<std::sync::Arc<crate::discharge::BranchWarningInputs>>>, // Released to `None` once `impossible` is materialized.
    impossible: std::sync::OnceLock<std::sync::Arc<[ImpossibleArm]>>, // Cached advisory results; populated on first `materialize` call.
}

impl std::fmt::Debug for Deferred {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("BranchWarnings")
            .field("materialized", &self.impossible.get())
            .finish_non_exhaustive()
    }
}

impl Deferred {
    pub(crate) fn new(inputs: std::sync::Arc<crate::discharge::BranchWarningInputs>) -> Self {
        Self {
            pending: std::sync::Mutex::new(Some(inputs)),
            impossible: std::sync::OnceLock::new(),
        }
    }

    pub(crate) fn from_materialized(impossible: Vec<ImpossibleArm>) -> Self {
        let cell = std::sync::OnceLock::new();
        let _ = cell.set(std::sync::Arc::from(impossible));
        Self {
            pending: std::sync::Mutex::new(None),
            impossible: cell,
        }
    }

    pub(crate) fn is_materialized(&self) -> bool {
        self.impossible.get().is_some()
    }

    pub(crate) fn materialize(
        &self,
        lowered: &TerminalMachine,
        tables: &MachineTables,
        branches: &[Branch],
        activity: &mut ProofSearchActivity,
    ) -> &[ImpossibleArm] {
        self.impossible.get_or_init(|| {
            // A panic must not consume preparation: a later caller may retry
            // the same immutable inputs after recovering the poisoned lock.
            let mut pending = self
                .pending
                .lock()
                .unwrap_or_else(|error| error.into_inner());
            let Some(prepared) = pending.as_ref() else {
                return std::sync::Arc::from([]);
            };
            let result = Analysis::new(
                &prepared.context,
                &prepared.graph,
                tables,
                lowered,
                lowered.id,
            )
            .run(branches, activity);
            *pending = None;
            std::sync::Arc::from(result)
        })
    }
}

struct PointRefutation {
    point: ProgramPoint, // Sorted unique query coordinate (either a branch entry or decision point).
    rows: Option<Option<Vec<KnowledgeId>>>, // Outer `None` = unqueried; inner `None` = no accepted refutation found.
    full_checked: bool, // True once `rows` was computed from all dominating hypotheses rather than block-entry narrowed ones.
}

/// All queries share one immutable machine/context. Reuse is local to this
/// advisory analysis, never across revisions or proof-obligation allowances.
pub(crate) struct Analysis<'machine> {
    context: &'machine PropositionContext,
    graph: &'machine Graph,
    tables: &'machine MachineTables,
    lowered: &'machine TerminalMachine,
    machine: MachineId,
    points: Vec<PointRefutation>,
    #[cfg(test)]
    pub(crate) searches: usize,
}

impl<'machine> Analysis<'machine> {
    pub(crate) fn new(
        context: &'machine PropositionContext,
        graph: &'machine Graph,
        tables: &'machine MachineTables,
        lowered: &'machine TerminalMachine,
        machine: MachineId,
    ) -> Self {
        Self {
            context,
            graph,
            tables,
            lowered,
            machine,
            points: Vec::new(),
            #[cfg(test)]
            searches: 0,
        }
    }

    fn point(&self, block: BlockId, at_end: bool) -> Option<ProgramPoint> {
        let position = usize::try_from(block.get() - 1).ok()?;
        let lowered = self
            .lowered
            .blocks
            .get(position)
            .filter(|row| row.id == block)?;
        let after = at_end.then(|| lowered.operations.last()).flatten();
        Some(after.map_or(ProgramPoint::BlockEntry(block), |operation| {
            ProgramPoint::AfterOperation(operation.id)
        }))
    }

    fn query(&self, block: BlockId, at_end: bool) -> Option<usize> {
        let point = self.point(block, at_end)?;
        self.points
            .binary_search_by_key(&point, |query| query.point)
            .ok()
    }

    fn refuted_entry(
        &mut self,
        index: usize,
        block: BlockId,
        knowledge: Option<&mut KnowledgeIndex>,
        parent_witness: Option<&ConcreteWitness>,
        activity: &mut ProofSearchActivity,
    ) -> (Option<&[KnowledgeId]>, Option<ConcreteWitness>) {
        let PointRefutation {
            point,
            rows: cached,
            full_checked,
        } = &mut self.points[index];
        let mut new_witness = None;
        if cached.is_none() {
            #[cfg(test)]
            {
                self.searches += 1;
            }
            let (rows, is_full, witness) = refutation_entry(
                self.context,
                self.graph,
                self.tables,
                self.machine,
                block,
                *point,
                knowledge,
                parent_witness,
                activity,
            );
            *cached = Some(rows);
            *full_checked = is_full;
            new_witness = witness;
        }
        (
            cached.as_ref().and_then(|rows| rows.as_deref()),
            new_witness,
        )
    }

    fn refuted_before(
        &mut self,
        index: usize,
        knowledge: Option<&mut KnowledgeIndex>,
        activity: &mut ProofSearchActivity,
    ) -> Option<&[KnowledgeId]> {
        let PointRefutation {
            point,
            rows: cached,
            full_checked,
        } = &mut self.points[index];
        if matches!(cached, Some(Some(_))) {
            return cached.as_ref()?.as_deref();
        }
        if cached.is_none() || !*full_checked {
            #[cfg(test)]
            {
                self.searches += 1;
            }
            *cached = Some(refutation_full(
                self.context,
                self.graph,
                self.tables,
                self.machine,
                *point,
                knowledge,
                activity,
            ));
            *full_checked = true;
        }
        cached.as_ref()?.as_deref()
    }

    /// Warn only at the first contradictory branch, not at later arms whose
    /// incoming context is already impossible. Missing/refused evidence stays
    /// quiet: failed search does not prove that an arrival is impossible.
    pub(crate) fn run(
        &mut self,
        branches: &[Branch],
        activity: &mut ProofSearchActivity,
    ) -> Vec<ImpossibleArm> {
        self.run_with_knowledge(branches, None, activity)
    }

    pub(crate) fn run_with_knowledge(
        &mut self,
        branches: &[Branch],
        mut warm_knowledge: Option<&mut KnowledgeIndex>,
        activity: &mut ProofSearchActivity,
    ) -> Vec<ImpossibleArm> {
        if branches.is_empty() {
            return Vec::new();
        }
        // A machine can contain many blocks but only a few authored arms.
        // Prepare only their exact query points, not a table spanning all its
        // blocks or operations. Empty branch lists allocate nothing.
        self.points = branches
            .iter()
            .flat_map(|branch| {
                [
                    self.point(branch.decided_in, true),
                    self.point(branch.block, false),
                ]
            })
            .flatten()
            .map(|point| PointRefutation {
                point,
                rows: None,
                full_checked: false,
            })
            .collect();
        if self.points.is_empty() {
            return Vec::new();
        }
        if self.points.len() > 1 {
            if !self.points.is_sorted_by_key(|query| query.point) {
                self.points.sort_unstable_by_key(|query| query.point);
            }
            self.points.dedup_by_key(|query| query.point);
        }
        let mut owned_index = if warm_knowledge.is_some() {
            None
        } else {
            KnowledgeIndex::checkout_from(&mut activity.scratch, self.graph, self.tables).ok()
        };
        let mut witness_cache =
            (branches.len() >= 2).then(|| WitnessCache::new(self.graph.block_count()));
        // Probe authored arms in dominator preorder so parent blocks cache
        // validated concrete witnesses before their dominated children run,
        // then restore original branch order before returning.
        let mut ordered_indices: Vec<usize> = (0..branches.len()).collect();
        if ordered_indices.len() > 1 {
            let graph = self.graph;
            ordered_indices.sort_unstable_by_key(|&branch_index| {
                let preorder = graph
                    .dominance_of(branches[branch_index].block)
                    .map_or(usize::MAX, |dom| dom.traversal_start());
                (preorder, branch_index)
            });
        }
        let mut impossible: Vec<(usize, ImpossibleArm)> = Vec::new();
        let tables = self.tables;
        for original_index in ordered_indices {
            let branch = &branches[original_index];
            let Some(before) = self.query(branch.decided_in, true) else {
                continue;
            };
            // Only an impossible arm can warrant a warning. A previously
            // refuted decision already rules it out, otherwise start at the arm.
            if matches!(self.points[before].rows, Some(Some(_))) {
                continue;
            }
            let Some(entry) = self.query(branch.block, false) else {
                continue;
            };
            let knowledge_ref = match warm_knowledge.as_deref_mut() {
                Some(index) => Some(index),
                None => owned_index.as_mut(),
            };
            let parent_witness = witness_cache
                .as_ref()
                .and_then(|cache| cache.lookup_dominating(self.graph, branch.decided_in));
            let (refuted_rows, found_witness) =
                self.refuted_entry(entry, branch.block, knowledge_ref, parent_witness, activity);
            if let (Some(cache), Some(witness)) = (witness_cache.as_mut(), found_witness) {
                cache.record(branch.block, branch.decided_in, witness);
            }
            let Some(rows) = refuted_rows else {
                continue;
            };
            let premises: std::sync::Arc<[_]> = rows
                .iter()
                .filter_map(|row| tables.knowledge.get(*row))
                .map(|row| row.justification)
                .filter(|justification| match justification {
                    Justification::BranchCondition { edge, .. } => !tables
                        .edges
                        .get(*edge)
                        .is_some_and(|row| row.destination == Destination::Block(branch.block)),
                    Justification::OperationSemantics(_)
                    | Justification::EntryRequirement { .. }
                    | Justification::FormalType
                    | Justification::TheoremGuarantee { .. }
                    | Justification::CalleeGuarantee { .. }
                    | Justification::CallCongruence { .. }
                    | Justification::RealizationGuarantee { .. }
                    | Justification::DispatchBinding { .. }
                    | Justification::ExcludedDispatchCase { .. }
                    | Justification::BlockInvariant { .. }
                    | Justification::Derived { .. } => true,
                })
                .collect();
            let knowledge_ref = match warm_knowledge.as_deref_mut() {
                Some(index) => Some(index),
                None => owned_index.as_mut(),
            };
            if self
                .refuted_before(before, knowledge_ref, activity)
                .is_none()
            {
                impossible.push((
                    original_index,
                    ImpossibleArm {
                        block: branch.block,
                        premises,
                    },
                ));
            }
        }
        if let Some(index) = owned_index {
            activity.scratch.return_knowledge(index);
        }
        if impossible.len() > 1 {
            impossible.sort_unstable_by_key(|(original_index, _)| *original_index);
        }
        impossible.into_iter().map(|(_, arm)| arm).collect()
    }
}

/// Refutation search at a branch arm entry. Narrowing to the connected
/// components of the knowledge rows newly introduced at `block` avoids
/// searching unrelated dominating facts that were already present before the
/// branch: if an unrelated component were already contradictory, `refuted_before`
/// would suppress the warning anyway.
#[allow(clippy::too_many_arguments)]
fn refutation_entry(
    context: &PropositionContext,
    graph: &Graph,
    tables: &MachineTables,
    machine: MachineId,
    block: BlockId,
    point: ProgramPoint,
    knowledge: Option<&mut KnowledgeIndex>,
    parent_witness: Option<&ConcreteWitness>,
    activity: &mut ProofSearchActivity,
) -> (Option<Vec<KnowledgeId>>, bool, Option<ConcreteWitness>) {
    let Some(probe) = ObligationId::new(1) else {
        return (None, false, None);
    };
    if let Some(index) = knowledge {
        let narrowed = index.narrowed_borrowed_for_block_entry(
            graph,
            tables,
            machine,
            Construct::Obligation(probe),
            block,
        );
        match narrowed {
            Ok(Some((known, seed_positions))) => {
                let (rows, witness) = refutation_from_borrowed_hypotheses(
                    context,
                    tables,
                    machine,
                    probe,
                    known,
                    &seed_positions,
                    parent_witness,
                    activity,
                );
                (rows, false, witness)
            }
            Ok(None) => (None, false, None),
            Err(_) => (None, false, None),
        }
    } else {
        let Some(known) = hypotheses(graph, tables, machine, probe, point).ok() else {
            return (None, true, None);
        };
        (
            refutation_from_hypotheses(context, tables, probe, known, activity),
            true,
            None,
        )
    }
}

fn refutation_full(
    context: &PropositionContext,
    graph: &Graph,
    tables: &MachineTables,
    machine: MachineId,
    point: ProgramPoint,
    knowledge: Option<&mut KnowledgeIndex>,
    activity: &mut ProofSearchActivity,
) -> Option<Vec<KnowledgeId>> {
    let probe = ObligationId::new(1)?;
    if let Some(index) = knowledge {
        let known = index
            .full_borrowed(graph, tables, machine, Construct::Obligation(probe), point)
            .ok()?;
        refutation_from_borrowed_hypotheses(
            context,
            tables,
            machine,
            probe,
            known,
            &[],
            None,
            activity,
        )
        .0
    } else {
        let known = hypotheses(graph, tables, machine, probe, point).ok()?;
        refutation_from_hypotheses(context, tables, probe, known, activity)
    }
}

fn is_trivially_satisfiable_branch(
    tables: &MachineTables,
    assumptions: &[&Proposition],
    assumption_rows: &[KnowledgeId],
    axioms: &[&Proposition],
    seed_positions: &[usize],
) -> bool {
    let [seed_position] = seed_positions else {
        return false;
    };
    let Some(&seed_proposition) = assumptions.get(*seed_position) else {
        return false;
    };
    let is_formal_type = |assumption_index: usize| -> bool {
        assumption_rows
            .get(assumption_index)
            .and_then(|row_id| tables.knowledge.get(*row_id))
            .is_some_and(|row| matches!(row.justification, Justification::FormalType))
    };
    let other_assumptions_mention = |target: semantic_vocabulary::ValueId| -> bool {
        assumptions
            .iter()
            .enumerate()
            .any(|(assumption_index, proposition)| {
                assumption_index != *seed_position
                    && !is_formal_type(assumption_index)
                    && proposition.any_value_id(|value| value == target)
            })
    };
    match seed_proposition {
        Proposition::Equal(
            semantic_vocabulary::ScalarTerm::Value {
                id: left_id,
                scalar_type: semantic_vocabulary::ScalarType::Integer(left_type),
            },
            semantic_vocabulary::ScalarTerm::Value {
                id: right_id,
                scalar_type: semantic_vocabulary::ScalarType::Integer(right_type),
            },
        )
        | Proposition::LessOrEqual(
            semantic_vocabulary::ScalarTerm::Value {
                id: left_id,
                scalar_type: semantic_vocabulary::ScalarType::Integer(left_type),
            },
            semantic_vocabulary::ScalarTerm::Value {
                id: right_id,
                scalar_type: semantic_vocabulary::ScalarType::Integer(right_type),
            },
        ) if left_type == right_type && left_id != right_id => {
            return !other_assumptions_mention(*left_id)
                && !other_assumptions_mention(*right_id)
                && !axioms.iter().any(|axiom| {
                    axiom.any_value_id(|other| other == *left_id || other == *right_id)
                });
        }
        Proposition::LessThan(
            semantic_vocabulary::ScalarTerm::Value {
                id: left_id,
                scalar_type: semantic_vocabulary::ScalarType::Integer(left_type),
            },
            semantic_vocabulary::ScalarTerm::Value {
                id: right_id,
                scalar_type: semantic_vocabulary::ScalarType::Integer(right_type),
            },
        ) if left_type == right_type && left_id != right_id => {
            if let (Some(min), Some(max)) = (left_type.minimum_value(), left_type.maximum_value())
                && left_type.compare(min, max) == Some(std::cmp::Ordering::Less)
            {
                return !other_assumptions_mention(*left_id)
                    && !other_assumptions_mention(*right_id)
                    && !axioms.iter().any(|axiom| {
                        axiom.any_value_id(|other| other == *left_id || other == *right_id)
                    });
            }
            return false;
        }
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::Equal(..)
        | Proposition::LessThan(..)
        | Proposition::LessOrEqual(..)
        | Proposition::IntegerMathEqual(..)
        | Proposition::IntegerMathLessThan(..)
        | Proposition::IntegerMathLessOrEqual(..)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::Conjunction(_)
        | Proposition::Disjunction(_)
        | Proposition::Implication { .. }
        | Proposition::ContentConservation(_)
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IeeeFloatIntegerExact { .. }
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::DeclarationIdentity(_)
        | Proposition::IsMere(_)
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::Universal { .. }
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => {}
    }
    let (condition_value, expected_bool) = match seed_proposition {
        Proposition::Equal(
            semantic_vocabulary::ScalarTerm::Value { id, .. },
            semantic_vocabulary::ScalarTerm::Boolean(expected),
        )
        | Proposition::Equal(
            semantic_vocabulary::ScalarTerm::Boolean(expected),
            semantic_vocabulary::ScalarTerm::Value { id, .. },
        ) => (*id, *expected),
        Proposition::Equal(
            semantic_vocabulary::ScalarTerm::Value {
                id,
                scalar_type: semantic_vocabulary::ScalarType::Integer(value_type),
            },
            semantic_vocabulary::ScalarTerm::Integer {
                scalar_type: literal_type,
                ..
            },
        )
        | Proposition::Equal(
            semantic_vocabulary::ScalarTerm::Integer {
                scalar_type: literal_type,
                ..
            },
            semantic_vocabulary::ScalarTerm::Value {
                id,
                scalar_type: semantic_vocabulary::ScalarType::Integer(value_type),
            },
        ) if value_type == literal_type => {
            return !other_assumptions_mention(*id)
                && !axioms
                    .iter()
                    .any(|axiom| axiom.any_value_id(|other| other == *id));
        }
        Proposition::LessThan(
            semantic_vocabulary::ScalarTerm::Value {
                id,
                scalar_type: semantic_vocabulary::ScalarType::Integer(value_type),
            },
            semantic_vocabulary::ScalarTerm::Integer {
                scalar_type: literal_type,
                value: literal,
            },
        ) if value_type == literal_type => {
            if other_assumptions_mention(*id)
                || axioms
                    .iter()
                    .any(|axiom| axiom.any_value_id(|other| other == *id))
            {
                return false;
            }
            return value_type
                .minimum_value()
                .and_then(|min| value_type.compare(*literal, min))
                == Some(std::cmp::Ordering::Greater);
        }
        Proposition::LessOrEqual(
            semantic_vocabulary::ScalarTerm::Value {
                id,
                scalar_type: semantic_vocabulary::ScalarType::Integer(value_type),
            },
            semantic_vocabulary::ScalarTerm::Integer {
                scalar_type: literal_type,
                value: literal,
            },
        ) if value_type == literal_type => {
            if other_assumptions_mention(*id)
                || axioms
                    .iter()
                    .any(|axiom| axiom.any_value_id(|other| other == *id))
            {
                return false;
            }
            return value_type
                .minimum_value()
                .and_then(|min| value_type.compare(*literal, min))
                .is_some_and(|ord| ord != std::cmp::Ordering::Less);
        }
        Proposition::LessThan(
            semantic_vocabulary::ScalarTerm::Integer {
                scalar_type: literal_type,
                value: literal,
            },
            semantic_vocabulary::ScalarTerm::Value {
                id,
                scalar_type: semantic_vocabulary::ScalarType::Integer(value_type),
            },
        ) if value_type == literal_type => {
            if other_assumptions_mention(*id)
                || axioms
                    .iter()
                    .any(|axiom| axiom.any_value_id(|other| other == *id))
            {
                return false;
            }
            return value_type
                .maximum_value()
                .and_then(|max| value_type.compare(*literal, max))
                == Some(std::cmp::Ordering::Less);
        }
        Proposition::LessOrEqual(
            semantic_vocabulary::ScalarTerm::Integer {
                scalar_type: literal_type,
                value: literal,
            },
            semantic_vocabulary::ScalarTerm::Value {
                id,
                scalar_type: semantic_vocabulary::ScalarType::Integer(value_type),
            },
        ) if value_type == literal_type => {
            if other_assumptions_mention(*id)
                || axioms
                    .iter()
                    .any(|axiom| axiom.any_value_id(|other| other == *id))
            {
                return false;
            }
            return value_type
                .maximum_value()
                .and_then(|max| value_type.compare(*literal, max))
                .is_some_and(|ord| ord != std::cmp::Ordering::Greater);
        }
        Proposition::StructuralCaseMembership { .. } => {
            // `StructuralCaseMembership` constrains a structural `StorageSubject`
            // (which carries no `ValueId`s), so another assumption or axiom can
            // contradict its case without sharing a scalar `ValueId`. Only treat
            // it as trivially satisfiable when no other non-formal assumption or
            // axiom is present.
            let has_other = assumptions.iter().enumerate().any(|(assumption_index, _)| {
                assumption_index != *seed_position && !is_formal_type(assumption_index)
            }) || !axioms.is_empty();
            return !has_other;
        }
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::Equal(..)
        | Proposition::LessThan(..)
        | Proposition::LessOrEqual(..)
        | Proposition::IntegerMathEqual(..)
        | Proposition::IntegerMathLessThan(..)
        | Proposition::IntegerMathLessOrEqual(..)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::Conjunction(_)
        | Proposition::Disjunction(_)
        | Proposition::Implication { .. }
        | Proposition::ContentConservation(_)
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IeeeFloatIntegerExact { .. }
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::DeclarationIdentity(_)
        | Proposition::IsMere(_)
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::Universal { .. }
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => return false,
    };
    if other_assumptions_mention(condition_value) {
        return false;
    }
    let mut matching_axiom: Option<&Proposition> = None;
    for &axiom in axioms {
        if axiom.any_value_id(|value| value == condition_value) {
            if matching_axiom.is_some() {
                return false;
            }
            matching_axiom = Some(axiom);
        }
    }
    let Some(definition) = matching_axiom else {
        return true;
    };
    let defined_term = match definition {
        Proposition::Equal(
            semantic_vocabulary::ScalarTerm::Value { id: left_id, .. },
            right_term,
        ) if *left_id == condition_value => right_term,
        Proposition::Equal(
            left_term,
            semantic_vocabulary::ScalarTerm::Value { id: right_id, .. },
        ) if *right_id == condition_value => left_term,
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::Equal(..)
        | Proposition::LessThan(..)
        | Proposition::LessOrEqual(..)
        | Proposition::IntegerMathEqual(..)
        | Proposition::IntegerMathLessThan(..)
        | Proposition::IntegerMathLessOrEqual(..)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::Conjunction(_)
        | Proposition::Disjunction(_)
        | Proposition::Implication { .. }
        | Proposition::ContentConservation(_)
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IeeeFloatIntegerExact { .. }
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::DeclarationIdentity(_)
        | Proposition::IsMere(_)
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::Universal { .. }
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => return false,
    };
    let is_unconstrained = |value: semantic_vocabulary::ValueId| {
        !assumptions
            .iter()
            .enumerate()
            .any(|(assumption_index, proposition)| {
                assumption_index != *seed_position
                    && !is_formal_type(assumption_index)
                    && proposition.any_value_id(|other| other == value)
            })
            && axioms
                .iter()
                .copied()
                .filter(|axiom| !std::ptr::eq(*axiom, definition))
                .all(|axiom| !axiom.any_value_id(|other| other == value))
    };
    use semantic_vocabulary::ScalarTerm;
    let mut current_term = defined_term;
    let mut current_expected = expected_bool;
    for _ in 0..8 {
        match current_term {
            ScalarTerm::BooleanNot { operand } => {
                current_term = operand.as_ref();
                current_expected = !current_expected;
            }
            ScalarTerm::BooleanEqual { left, right } => {
                if let (ScalarTerm::Value { .. }, ScalarTerm::Boolean(flag)) =
                    (left.as_ref(), right.as_ref())
                {
                    current_term = left.as_ref();
                    if !*flag {
                        current_expected = !current_expected;
                    }
                } else if let (ScalarTerm::Boolean(flag), ScalarTerm::Value { .. }) =
                    (left.as_ref(), right.as_ref())
                {
                    current_term = right.as_ref();
                    if !*flag {
                        current_expected = !current_expected;
                    }
                } else {
                    break;
                }
            }
            ScalarTerm::DeclarationApplication { .. }
            | ScalarTerm::Application { .. }
            | ScalarTerm::StructuralRead { .. }
            | ScalarTerm::IeeeFloatLiteral(_)
            | ScalarTerm::Value { .. }
            | ScalarTerm::BooleanField { .. }
            | ScalarTerm::IntegerField { .. }
            | ScalarTerm::IeeeFloatField { .. }
            | ScalarTerm::ViewExtent { .. }
            | ScalarTerm::Boolean(_)
            | ScalarTerm::IntegerEqual { .. }
            | ScalarTerm::IntegerLessThan { .. }
            | ScalarTerm::IntegerLessOrEqual { .. }
            | ScalarTerm::IntegerBitwiseAnd { .. }
            | ScalarTerm::IntegerBitwiseNot { .. }
            | ScalarTerm::IntegerWiden { .. }
            | ScalarTerm::IntegerExactCast { .. }
            | ScalarTerm::IntegerBitwiseOr { .. }
            | ScalarTerm::IntegerBitwiseXor { .. }
            | ScalarTerm::WrappingIntegerShiftLeft { .. }
            | ScalarTerm::WrappingIntegerShiftRight { .. }
            | ScalarTerm::ExactIntegerShiftLeft { .. }
            | ScalarTerm::ExactIntegerShiftRight { .. }
            | ScalarTerm::ExactIntegerAdd { .. }
            | ScalarTerm::ExactIntegerSubtract { .. }
            | ScalarTerm::ExactIntegerMultiply { .. }
            | ScalarTerm::ExactIntegerDivide { .. }
            | ScalarTerm::ExactIntegerRemainder { .. }
            | ScalarTerm::WrappingIntegerDivide { .. }
            | ScalarTerm::WrappingIntegerRemainder { .. }
            | ScalarTerm::SaturatingIntegerDivide { .. }
            | ScalarTerm::SaturatingIntegerRemainder { .. }
            | ScalarTerm::Integer { .. }
            | ScalarTerm::WrappingIntegerAdd { .. }
            | ScalarTerm::SaturatingIntegerAdd { .. }
            | ScalarTerm::WrappingIntegerSubtract { .. }
            | ScalarTerm::SaturatingIntegerSubtract { .. }
            | ScalarTerm::WrappingIntegerMultiply { .. }
            | ScalarTerm::SaturatingIntegerMultiply { .. }
            | ScalarTerm::ByteSequencePredicate { .. }
            | ScalarTerm::WideInteger { .. }
            | ScalarTerm::IeeeFloatBits { .. } => break,
        }
    }
    let defined_term = current_term;
    let expected_bool = current_expected;
    match defined_term {
        ScalarTerm::Value { id: inner_id, .. } => {
            *inner_id != condition_value && is_unconstrained(*inner_id)
        }
        ScalarTerm::BooleanNot { operand } => {
            matches!(
                operand.as_ref(),
                ScalarTerm::Value { id: operand_id, .. }
                    if *operand_id != condition_value && is_unconstrained(*operand_id)
            )
        }
        ScalarTerm::IntegerEqual { left, right, .. } => match (left.as_ref(), right.as_ref()) {
            (ScalarTerm::Value { id: left_id, .. }, ScalarTerm::Value { id: right_id, .. }) => {
                *left_id != *right_id
                    && *left_id != condition_value
                    && *right_id != condition_value
                    && (is_unconstrained(*left_id) || is_unconstrained(*right_id))
            }
            (ScalarTerm::Value { id: operand_id, .. }, ScalarTerm::Integer { .. })
            | (ScalarTerm::Integer { .. }, ScalarTerm::Value { id: operand_id, .. }) => {
                *operand_id != condition_value && is_unconstrained(*operand_id)
            }
            _ => false,
        },
        comparison @ (ScalarTerm::IntegerLessThan { left, right, .. }
        | ScalarTerm::IntegerLessOrEqual { left, right, .. }) => {
            let strict = matches!(comparison, ScalarTerm::IntegerLessThan { .. });
            match (left.as_ref(), right.as_ref()) {
                (ScalarTerm::Value { id: left_id, .. }, ScalarTerm::Value { id: right_id, .. }) => {
                    *left_id != *right_id
                        && *left_id != condition_value
                        && *right_id != condition_value
                        && is_unconstrained(*left_id)
                        && is_unconstrained(*right_id)
                }
                (
                    ScalarTerm::Value {
                        id: operand_id,
                        scalar_type: semantic_vocabulary::ScalarType::Integer(value_type),
                    },
                    ScalarTerm::Integer {
                        scalar_type: literal_type,
                        value: literal,
                    },
                ) if value_type == literal_type
                    && *operand_id != condition_value
                    && is_unconstrained(*operand_id) =>
                {
                    let (Some(min), Some(max)) =
                        (value_type.minimum_value(), value_type.maximum_value())
                    else {
                        return false;
                    };
                    let (Some(cmp_min), Some(cmp_max)) = (
                        value_type.compare(*literal, min),
                        value_type.compare(*literal, max),
                    ) else {
                        return false;
                    };
                    match (strict, expected_bool) {
                        (true, true) => cmp_min == std::cmp::Ordering::Greater,
                        (true, false) => cmp_max != std::cmp::Ordering::Greater,
                        (false, true) => cmp_min != std::cmp::Ordering::Less,
                        (false, false) => cmp_max == std::cmp::Ordering::Less,
                    }
                }
                (
                    ScalarTerm::Integer {
                        scalar_type: literal_type,
                        value: literal,
                    },
                    ScalarTerm::Value {
                        id: operand_id,
                        scalar_type: semantic_vocabulary::ScalarType::Integer(value_type),
                    },
                ) if value_type == literal_type
                    && *operand_id != condition_value
                    && is_unconstrained(*operand_id) =>
                {
                    let (Some(min), Some(max)) =
                        (value_type.minimum_value(), value_type.maximum_value())
                    else {
                        return false;
                    };
                    let (Some(cmp_min), Some(cmp_max)) = (
                        value_type.compare(*literal, min),
                        value_type.compare(*literal, max),
                    ) else {
                        return false;
                    };
                    match (strict, expected_bool) {
                        (true, true) => cmp_max == std::cmp::Ordering::Less,
                        (true, false) => cmp_min != std::cmp::Ordering::Less,
                        (false, true) => cmp_max != std::cmp::Ordering::Greater,
                        (false, false) => cmp_min == std::cmp::Ordering::Greater,
                    }
                }
                _ => false,
            }
        }
        ScalarTerm::DeclarationApplication { .. }
        | ScalarTerm::Application { .. }
        | ScalarTerm::StructuralRead { .. }
        | ScalarTerm::IeeeFloatLiteral(_)
        | ScalarTerm::BooleanField { .. }
        | ScalarTerm::IntegerField { .. }
        | ScalarTerm::IeeeFloatField { .. }
        | ScalarTerm::ViewExtent { .. }
        | ScalarTerm::Boolean(_) => false,
        ScalarTerm::BooleanEqual { left, right } => match (left.as_ref(), right.as_ref()) {
            (ScalarTerm::Value { id: left_id, .. }, ScalarTerm::Value { id: right_id, .. }) => {
                *left_id != *right_id
                    && *left_id != condition_value
                    && *right_id != condition_value
                    && (is_unconstrained(*left_id) || is_unconstrained(*right_id))
            }
            (ScalarTerm::Value { id: operand_id, .. }, ScalarTerm::Boolean(_))
            | (ScalarTerm::Boolean(_), ScalarTerm::Value { id: operand_id, .. }) => {
                *operand_id != condition_value && is_unconstrained(*operand_id)
            }
            _ => false,
        },
        ScalarTerm::IntegerBitwiseAnd { .. }
        | ScalarTerm::IntegerBitwiseNot { .. }
        | ScalarTerm::IntegerWiden { .. }
        | ScalarTerm::IntegerExactCast { .. }
        | ScalarTerm::IntegerBitwiseOr { .. }
        | ScalarTerm::IntegerBitwiseXor { .. }
        | ScalarTerm::WrappingIntegerShiftLeft { .. }
        | ScalarTerm::WrappingIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerShiftLeft { .. }
        | ScalarTerm::ExactIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerAdd { .. }
        | ScalarTerm::ExactIntegerSubtract { .. }
        | ScalarTerm::ExactIntegerMultiply { .. }
        | ScalarTerm::ExactIntegerDivide { .. }
        | ScalarTerm::ExactIntegerRemainder { .. }
        | ScalarTerm::WrappingIntegerDivide { .. }
        | ScalarTerm::WrappingIntegerRemainder { .. }
        | ScalarTerm::SaturatingIntegerDivide { .. }
        | ScalarTerm::SaturatingIntegerRemainder { .. }
        | ScalarTerm::Integer { .. }
        | ScalarTerm::WrappingIntegerAdd { .. }
        | ScalarTerm::SaturatingIntegerAdd { .. }
        | ScalarTerm::WrappingIntegerSubtract { .. }
        | ScalarTerm::SaturatingIntegerSubtract { .. }
        | ScalarTerm::WrappingIntegerMultiply { .. }
        | ScalarTerm::SaturatingIntegerMultiply { .. }
        | ScalarTerm::ByteSequencePredicate { .. }
        | ScalarTerm::WideInteger { .. }
        | ScalarTerm::IeeeFloatBits { .. } => false,
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ConcreteValue {
    Bool(bool),
    Signed(i128),
    Unsigned(u128),
}

/// Owned concrete valuation cached per reachable block for dominator-order
/// witness inheritance. Every inherited candidate is still strictly re-verified
/// through `verify_all` before suppressing a refutation search.
struct ConcreteWitness {
    values: Vec<(semantic_vocabulary::ValueId, ConcreteValue)>,
    cases: Vec<(
        semantic_vocabulary::StructuralCaseSubject,
        semantic_vocabulary::StructuralCaseId,
    )>,
    opaques: Vec<(ScalarTerm, ConcreteValue)>,
}

struct WitnessCache {
    witnesses: Vec<ConcreteWitness>,
    block_witness: Vec<u32>,
}

impl WitnessCache {
    fn new(block_count: usize) -> Self {
        Self {
            witnesses: Vec::new(),
            block_witness: vec![u32::MAX; block_count],
        }
    }

    fn lookup_dominating(&self, graph: &Graph, start_block: BlockId) -> Option<&ConcreteWitness> {
        let mut cursor = Some(start_block);
        for _ in 0..16 {
            let block = cursor?;
            let slot = usize::try_from(block.get() - 1).ok()?;
            let entry = self.block_witness.get(slot).copied().unwrap_or(u32::MAX);
            if entry != u32::MAX {
                return self.witnesses.get(entry as usize);
            }
            cursor = graph.immediate_dominator(block).ok().flatten();
        }
        None
    }

    fn record(&mut self, block: BlockId, decided_in: BlockId, witness: ConcreteWitness) {
        let Ok(witness_index) = u32::try_from(self.witnesses.len()) else {
            return;
        };
        self.witnesses.push(witness);
        if let Ok(slot) = usize::try_from(block.get() - 1)
            && let Some(cell) = self.block_witness.get_mut(slot)
        {
            *cell = witness_index;
        }
        // `decided_in` dominates `block`, so any concrete witness satisfying
        // `block`'s assumptions also satisfies `decided_in`'s assumptions in
        // this component and can seed sibling arms and dominated descendants.
        if let Ok(parent_slot) = usize::try_from(decided_in.get() - 1)
            && let Some(parent_cell) = self.block_witness.get_mut(parent_slot)
            && *parent_cell == u32::MAX
        {
            *parent_cell = witness_index;
        }
    }
}

#[derive(Clone, Copy)]
enum OpaqueAtom<'a> {
    Scalar(&'a ScalarTerm),
    ClauseApp {
        identity: &'a semantic_vocabulary::ClauseIdentity,
        node_index: usize,
    },
}

#[derive(Clone, Copy)]
struct ModelVar<'a> {
    id: Option<semantic_vocabulary::ValueId>,
    opaque: Option<OpaqueAtom<'a>>,
    scalar_type: semantic_vocabulary::ScalarType,
    assigned: Option<ConcreteValue>,
    min_signed: i128,
    max_signed: i128,
    min_unsigned: u128,
    max_unsigned: u128,
}

impl ModelVar<'_> {
    #[inline]
    fn same_state(&self, other: &Self) -> bool {
        self.assigned == other.assigned
            && self.min_signed == other.min_signed
            && self.max_signed == other.max_signed
            && self.min_unsigned == other.min_unsigned
            && self.max_unsigned == other.max_unsigned
    }
}

fn supported_scalar_type(scalar_type: semantic_vocabulary::ScalarType) -> bool {
    match scalar_type {
        semantic_vocabulary::ScalarType::BooleanBits(_) => true,
        semantic_vocabulary::ScalarType::Integer(int_type) => int_type.bits().is_some(),
        semantic_vocabulary::ScalarType::IeeeFloat(_)
        | semantic_vocabulary::ScalarType::Callable(_) => false,
    }
}

fn fixed_int_bounds(
    int_type: semantic_vocabulary::IntegerType,
) -> Option<(Option<(i128, i128)>, Option<(u128, u128)>)> {
    let bits = int_type.bits()?;
    if bits == 0 || bits > 128 {
        return None;
    }
    match int_type.sign() {
        semantic_vocabulary::IntegerSign::Signed => {
            if bits == 128 {
                Some((Some((i128::MIN, i128::MAX)), None))
            } else {
                let limit = 1i128 << (bits - 1);
                Some((Some((-limit, limit - 1)), None))
            }
        }
        semantic_vocabulary::IntegerSign::Unsigned => {
            if bits == 128 {
                Some((None, Some((0, u128::MAX))))
            } else {
                Some((None, Some((0, (1u128 << bits) - 1))))
            }
        }
    }
}

fn find_model_var(vars: &[ModelVar<'_>], id: semantic_vocabulary::ValueId) -> Option<usize> {
    vars.binary_search_by_key(&Some(id), |var| var.id).ok()
}

fn find_opaque_var(vars: &[ModelVar<'_>], term: &ScalarTerm) -> Option<usize> {
    for (idx, var) in vars.iter().enumerate() {
        if var.id.is_some() {
            break;
        }
        if matches!(var.opaque, Some(OpaqueAtom::Scalar(existing)) if existing == term) {
            return Some(idx);
        }
    }
    None
}

fn find_clause_app_var(
    vars: &[ModelVar<'_>],
    identity: &semantic_vocabulary::ClauseIdentity,
    node_index: usize,
) -> Option<usize> {
    for (idx, var) in vars.iter().enumerate() {
        if var.id.is_some() {
            break;
        }
        if matches!(
            var.opaque,
            Some(OpaqueAtom::ClauseApp {
                identity: existing,
                node_index: existing_node,
            }) if std::ptr::eq(existing, identity) && existing_node == node_index
        ) {
            return Some(idx);
        }
    }
    None
}

fn find_clause_atom_var(
    vars: &[ModelVar<'_>],
    identity: &semantic_vocabulary::ClauseIdentity,
    node_index: usize,
) -> Option<usize> {
    let clause_value = identity.values.get(node_index)?;
    match &clause_value.operand {
        semantic_vocabulary::ClauseOperand::Scalar(term) => find_atom_var(vars, term),
        semantic_vocabulary::ClauseOperand::Application { .. } => {
            find_clause_app_var(vars, identity, node_index)
        }
        semantic_vocabulary::ClauseOperand::Input(_)
        | semantic_vocabulary::ClauseOperand::ProjectedInput(_)
        | semantic_vocabulary::ClauseOperand::Formal(_)
        | semantic_vocabulary::ClauseOperand::MathematicalApplication { .. }
        | semantic_vocabulary::ClauseOperand::FloatMeaning(_)
        | semantic_vocabulary::ClauseOperand::Construction { .. }
        | semantic_vocabulary::ClauseOperand::CaseTest { .. } => None,
    }
}

fn clause_literal_value(
    identity: &semantic_vocabulary::ClauseIdentity,
    node_index: usize,
) -> Option<ConcreteValue> {
    let clause_value = identity.values.get(node_index)?;
    match &clause_value.operand {
        semantic_vocabulary::ClauseOperand::Scalar(term) => literal_value(term),
        semantic_vocabulary::ClauseOperand::Input(_)
        | semantic_vocabulary::ClauseOperand::ProjectedInput(_)
        | semantic_vocabulary::ClauseOperand::Formal(_)
        | semantic_vocabulary::ClauseOperand::Application { .. }
        | semantic_vocabulary::ClauseOperand::MathematicalApplication { .. }
        | semantic_vocabulary::ClauseOperand::FloatMeaning(_)
        | semantic_vocabulary::ClauseOperand::Construction { .. }
        | semantic_vocabulary::ClauseOperand::CaseTest { .. } => None,
    }
}

fn eval_clause_value(
    identity: &semantic_vocabulary::ClauseIdentity,
    node_index: usize,
    vars: &[ModelVar<'_>],
) -> Option<ConcreteValue> {
    let clause_value = identity.values.get(node_index)?;
    match &clause_value.operand {
        semantic_vocabulary::ClauseOperand::Scalar(term) => eval_scalar_term(term, vars),
        semantic_vocabulary::ClauseOperand::Application { .. } => {
            vars[find_clause_app_var(vars, identity, node_index)?].assigned
        }
        semantic_vocabulary::ClauseOperand::Input(_)
        | semantic_vocabulary::ClauseOperand::ProjectedInput(_)
        | semantic_vocabulary::ClauseOperand::Formal(_)
        | semantic_vocabulary::ClauseOperand::MathematicalApplication { .. }
        | semantic_vocabulary::ClauseOperand::FloatMeaning(_)
        | semantic_vocabulary::ClauseOperand::Construction { .. }
        | semantic_vocabulary::ClauseOperand::CaseTest { .. } => None,
    }
}

fn is_static_structural_read(path: &[semantic_vocabulary::ScalarReadProjection]) -> bool {
    path.iter()
        .all(|step| !matches!(step, semantic_vocabulary::ScalarReadProjection::Index(_)))
}

fn find_atom_var(vars: &[ModelVar<'_>], term: &ScalarTerm) -> Option<usize> {
    match term {
        ScalarTerm::Value { id, .. } => find_model_var(vars, *id),
        ScalarTerm::Application { .. }
        | ScalarTerm::DeclarationApplication { .. }
        | ScalarTerm::ByteSequencePredicate { .. }
        | ScalarTerm::ViewExtent { .. }
        | ScalarTerm::BooleanField { .. }
        | ScalarTerm::IntegerField { .. }
        | ScalarTerm::StructuralRead { .. } => find_opaque_var(vars, term),
        ScalarTerm::IeeeFloatLiteral(_)
        | ScalarTerm::IeeeFloatField { .. }
        | ScalarTerm::Boolean(_)
        | ScalarTerm::BooleanNot { .. }
        | ScalarTerm::BooleanEqual { .. }
        | ScalarTerm::IntegerEqual { .. }
        | ScalarTerm::IntegerLessThan { .. }
        | ScalarTerm::IntegerLessOrEqual { .. }
        | ScalarTerm::IntegerBitwiseAnd { .. }
        | ScalarTerm::IntegerBitwiseNot { .. }
        | ScalarTerm::IntegerWiden { .. }
        | ScalarTerm::IntegerExactCast { .. }
        | ScalarTerm::IntegerBitwiseOr { .. }
        | ScalarTerm::IntegerBitwiseXor { .. }
        | ScalarTerm::WrappingIntegerShiftLeft { .. }
        | ScalarTerm::WrappingIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerShiftLeft { .. }
        | ScalarTerm::ExactIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerAdd { .. }
        | ScalarTerm::ExactIntegerSubtract { .. }
        | ScalarTerm::ExactIntegerMultiply { .. }
        | ScalarTerm::ExactIntegerDivide { .. }
        | ScalarTerm::ExactIntegerRemainder { .. }
        | ScalarTerm::WrappingIntegerDivide { .. }
        | ScalarTerm::WrappingIntegerRemainder { .. }
        | ScalarTerm::SaturatingIntegerDivide { .. }
        | ScalarTerm::SaturatingIntegerRemainder { .. }
        | ScalarTerm::Integer { .. }
        | ScalarTerm::WrappingIntegerAdd { .. }
        | ScalarTerm::SaturatingIntegerAdd { .. }
        | ScalarTerm::WrappingIntegerSubtract { .. }
        | ScalarTerm::SaturatingIntegerSubtract { .. }
        | ScalarTerm::WrappingIntegerMultiply { .. }
        | ScalarTerm::SaturatingIntegerMultiply { .. }
        | ScalarTerm::WideInteger { .. }
        | ScalarTerm::IeeeFloatBits { .. } => None,
    }
}

fn collect_prop_value_ids<'a>(
    prop: &'a Proposition,
    out: &mut Vec<(
        semantic_vocabulary::ValueId,
        semantic_vocabulary::ScalarType,
    )>,
    opaque_out: &mut Vec<(OpaqueAtom<'a>, semantic_vocabulary::ScalarType)>,
    cases_out: &mut Vec<(
        &'a semantic_vocabulary::StructuralCaseSubject,
        semantic_vocabulary::StructuralCaseId,
    )>,
) -> bool {
    let mut prop_stack = vec![prop];
    let mut scalar_stack: Vec<&'a ScalarTerm> = Vec::new();
    let mut math_stack: Vec<&'a semantic_vocabulary::IntegerMathTerm> = Vec::new();
    while !prop_stack.is_empty() || !scalar_stack.is_empty() || !math_stack.is_empty() {
        if out.len() + opaque_out.len() + cases_out.len() > 8192 {
            return false;
        }
        if let Some(current) = prop_stack.pop() {
            match current {
                Proposition::Truth | Proposition::Falsehood => {}
                Proposition::StructuralCaseMembership { subject, case } => {
                    cases_out.push((subject, *case));
                }
                Proposition::Equal(left, right)
                | Proposition::LessThan(left, right)
                | Proposition::LessOrEqual(left, right) => {
                    scalar_stack.push(left);
                    scalar_stack.push(right);
                }
                Proposition::IntegerMathEqual(left, right)
                | Proposition::IntegerMathLessThan(left, right)
                | Proposition::IntegerMathLessOrEqual(left, right) => {
                    math_stack.push(left);
                    math_stack.push(right);
                }
                Proposition::Conjunction(parts) | Proposition::Disjunction(parts) => {
                    for part in parts {
                        prop_stack.push(part);
                    }
                }
                Proposition::Implication {
                    premise,
                    conclusion,
                } => {
                    prop_stack.push(premise);
                    prop_stack.push(conclusion);
                }
                Proposition::DeclarationIdentity(identity) => {
                    if identity.is_float_meaning()
                        || identity.values.len() > 64
                        || identity.validate().is_err()
                    {
                        return false;
                    }
                    let left_index = identity.left as usize;
                    let right_index = identity.right as usize;
                    let (Some(left_value), Some(right_value)) = (
                        identity.values.get(left_index),
                        identity.values.get(right_index),
                    ) else {
                        return false;
                    };
                    let (
                        semantic_vocabulary::ClauseCarrier::Scalar(left_type),
                        semantic_vocabulary::ClauseCarrier::Scalar(right_type),
                    ) = (left_value.carrier, right_value.carrier)
                    else {
                        return false;
                    };
                    if !supported_scalar_type(left_type) || !supported_scalar_type(right_type) {
                        return false;
                    }
                    let mut visited = [false; 64];
                    let mut node_stack = vec![left_index, right_index];
                    while let Some(node_index) = node_stack.pop() {
                        if visited[node_index] {
                            continue;
                        }
                        visited[node_index] = true;
                        let clause_value = &identity.values[node_index];
                        match &clause_value.operand {
                            semantic_vocabulary::ClauseOperand::Scalar(term) => {
                                let semantic_vocabulary::ClauseCarrier::Scalar(term_type) =
                                    clause_value.carrier
                                else {
                                    return false;
                                };
                                if !supported_scalar_type(term_type) {
                                    return false;
                                }
                                scalar_stack.push(term);
                            }
                            semantic_vocabulary::ClauseOperand::Input(_) => {
                                if !matches!(
                                    clause_value.carrier,
                                    semantic_vocabulary::ClauseCarrier::Structural(_)
                                ) {
                                    return false;
                                }
                            }
                            semantic_vocabulary::ClauseOperand::ProjectedInput(projected) => {
                                if !matches!(
                                    clause_value.carrier,
                                    semantic_vocabulary::ClauseCarrier::Structural(_)
                                ) {
                                    return false;
                                }
                                for index_term in projected.indices() {
                                    scalar_stack.push(index_term);
                                }
                            }
                            semantic_vocabulary::ClauseOperand::Application {
                                arguments, ..
                            } => {
                                let semantic_vocabulary::ClauseCarrier::Scalar(app_type) =
                                    clause_value.carrier
                                else {
                                    return false;
                                };
                                if !supported_scalar_type(app_type) {
                                    return false;
                                }
                                opaque_out.push((
                                    OpaqueAtom::ClauseApp {
                                        identity,
                                        node_index,
                                    },
                                    app_type,
                                ));
                                for &arg_raw in arguments {
                                    let arg_index = arg_raw as usize;
                                    if arg_index >= node_index {
                                        return false;
                                    }
                                    node_stack.push(arg_index);
                                }
                            }
                            semantic_vocabulary::ClauseOperand::Formal(_)
                            | semantic_vocabulary::ClauseOperand::MathematicalApplication {
                                ..
                            }
                            | semantic_vocabulary::ClauseOperand::FloatMeaning(_)
                            | semantic_vocabulary::ClauseOperand::Construction { .. }
                            | semantic_vocabulary::ClauseOperand::CaseTest { .. } => {
                                return false;
                            }
                        }
                    }
                }
                Proposition::Atom(_)
                | Proposition::CpuSupports(_)
                | Proposition::ScalarIeeeFloatComparison { .. }
                | Proposition::IeeeFloatComparison { .. }
                | Proposition::FloatIntegerConversion(_)
                | Proposition::IntegerIeeeFloatExact { .. }
                | Proposition::IeeeFloatIntegerExact { .. }
                | Proposition::ContentConservation(_)
                | Proposition::IsMere(_)
                | Proposition::Squash(_)
                | Proposition::Boxed(_)
                | Proposition::Universal { .. }
                | Proposition::PortWritten { .. }
                | Proposition::ModelSpecificWritten { .. } => {
                    return false;
                }
            }
        } else if let Some(term) = math_stack.pop() {
            use semantic_vocabulary::IntegerMathTerm;
            match term {
                IntegerMathTerm::IntegerLiteral(literal) => {
                    if literal.magnitude() > i128::MAX as u128
                        && !(literal.negative() && literal.magnitude() == (i128::MAX as u128) + 1)
                    {
                        return false;
                    }
                }
                IntegerMathTerm::Embed(scalar) => scalar_stack.push(scalar),
                IntegerMathTerm::Add(left, right)
                | IntegerMathTerm::Subtract(left, right)
                | IntegerMathTerm::Multiply(left, right)
                | IntegerMathTerm::Quotient(left, right)
                | IntegerMathTerm::Remainder(left, right) => {
                    math_stack.push(left);
                    math_stack.push(right);
                }
                IntegerMathTerm::ShiftLeft { value, count } => {
                    math_stack.push(value);
                    math_stack.push(count);
                }
                IntegerMathTerm::MathValue { source_type, value } => {
                    if source_type.bits().is_none() {
                        return false;
                    }
                    out.push((
                        *value,
                        semantic_vocabulary::ScalarType::Integer(*source_type),
                    ));
                }
            }
        } else if let Some(term) = scalar_stack.pop() {
            match term {
                ScalarTerm::Value { id, scalar_type } => {
                    if !matches!(
                        *scalar_type,
                        semantic_vocabulary::ScalarType::BooleanBits(_)
                            | semantic_vocabulary::ScalarType::Integer(_)
                    ) {
                        return false;
                    }
                    out.push((*id, *scalar_type));
                }
                ScalarTerm::Application { scalar_type, .. } => match *scalar_type {
                    semantic_vocabulary::ScalarType::BooleanBits(_) => {
                        opaque_out.push((OpaqueAtom::Scalar(term), *scalar_type));
                    }
                    semantic_vocabulary::ScalarType::Integer(int_type)
                        if int_type.bits().is_some() =>
                    {
                        opaque_out.push((OpaqueAtom::Scalar(term), *scalar_type));
                    }
                    semantic_vocabulary::ScalarType::Integer(_)
                    | semantic_vocabulary::ScalarType::IeeeFloat(_)
                    | semantic_vocabulary::ScalarType::Callable(_) => {
                        return false;
                    }
                },
                ScalarTerm::ViewExtent { scalar_type, .. }
                | ScalarTerm::IntegerField { scalar_type, .. } => {
                    if scalar_type.bits().is_none() {
                        return false;
                    }
                    opaque_out.push((
                        OpaqueAtom::Scalar(term),
                        semantic_vocabulary::ScalarType::Integer(*scalar_type),
                    ));
                }
                ScalarTerm::BooleanField { .. } => {
                    opaque_out.push((
                        OpaqueAtom::Scalar(term),
                        semantic_vocabulary::ScalarType::BooleanBits(
                            semantic_vocabulary::BooleanWidth::BYTE,
                        ),
                    ));
                }
                ScalarTerm::StructuralRead {
                    path, scalar_type, ..
                } => {
                    match *scalar_type {
                        semantic_vocabulary::ScalarType::BooleanBits(_) => {
                            opaque_out.push((OpaqueAtom::Scalar(term), *scalar_type));
                        }
                        semantic_vocabulary::ScalarType::Integer(int_type)
                            if int_type.bits().is_some() =>
                        {
                            opaque_out.push((OpaqueAtom::Scalar(term), *scalar_type));
                        }
                        semantic_vocabulary::ScalarType::Integer(_)
                        | semantic_vocabulary::ScalarType::IeeeFloat(_)
                        | semantic_vocabulary::ScalarType::Callable(_) => {
                            return false;
                        }
                    }
                    for step in path {
                        if let semantic_vocabulary::ScalarReadProjection::Index(idx) = step {
                            scalar_stack.push(idx);
                        }
                    }
                }
                ScalarTerm::Boolean(_) => {}
                ScalarTerm::Integer { scalar_type, .. } => {
                    if scalar_type.bits().is_none() {
                        return false;
                    }
                }
                ScalarTerm::BooleanNot { operand }
                | ScalarTerm::IntegerBitwiseNot { operand, .. }
                | ScalarTerm::IntegerWiden { operand, .. }
                | ScalarTerm::IntegerExactCast { operand, .. } => scalar_stack.push(operand),
                ScalarTerm::BooleanEqual { left, right }
                | ScalarTerm::IntegerEqual { left, right, .. }
                | ScalarTerm::IntegerLessThan { left, right, .. }
                | ScalarTerm::IntegerLessOrEqual { left, right, .. }
                | ScalarTerm::IntegerBitwiseAnd { left, right, .. }
                | ScalarTerm::IntegerBitwiseOr { left, right, .. }
                | ScalarTerm::IntegerBitwiseXor { left, right, .. }
                | ScalarTerm::ExactIntegerAdd { left, right, .. }
                | ScalarTerm::ExactIntegerSubtract { left, right, .. }
                | ScalarTerm::ExactIntegerMultiply { left, right, .. }
                | ScalarTerm::ExactIntegerDivide { left, right, .. }
                | ScalarTerm::ExactIntegerRemainder { left, right, .. }
                | ScalarTerm::WrappingIntegerAdd { left, right, .. }
                | ScalarTerm::WrappingIntegerSubtract { left, right, .. }
                | ScalarTerm::WrappingIntegerMultiply { left, right, .. }
                | ScalarTerm::WrappingIntegerDivide { left, right, .. }
                | ScalarTerm::WrappingIntegerRemainder { left, right, .. }
                | ScalarTerm::SaturatingIntegerAdd { left, right, .. }
                | ScalarTerm::SaturatingIntegerSubtract { left, right, .. }
                | ScalarTerm::SaturatingIntegerMultiply { left, right, .. }
                | ScalarTerm::SaturatingIntegerDivide { left, right, .. }
                | ScalarTerm::SaturatingIntegerRemainder { left, right, .. } => {
                    scalar_stack.push(left);
                    scalar_stack.push(right);
                }
                ScalarTerm::WrappingIntegerShiftLeft { value, count, .. }
                | ScalarTerm::WrappingIntegerShiftRight { value, count, .. }
                | ScalarTerm::ExactIntegerShiftLeft { value, count, .. }
                | ScalarTerm::ExactIntegerShiftRight { value, count, .. } => {
                    scalar_stack.push(value);
                    scalar_stack.push(count);
                }
                ScalarTerm::DeclarationApplication {
                    scalar_type,
                    arguments,
                    ..
                } => {
                    match *scalar_type {
                        semantic_vocabulary::ScalarType::BooleanBits(_) => {
                            opaque_out.push((OpaqueAtom::Scalar(term), *scalar_type));
                        }
                        semantic_vocabulary::ScalarType::Integer(int_type)
                            if int_type.bits().is_some() =>
                        {
                            opaque_out.push((OpaqueAtom::Scalar(term), *scalar_type));
                        }
                        semantic_vocabulary::ScalarType::Integer(_)
                        | semantic_vocabulary::ScalarType::IeeeFloat(_)
                        | semantic_vocabulary::ScalarType::Callable(_) => {
                            return false;
                        }
                    }
                    for arg in arguments {
                        scalar_stack.push(arg);
                    }
                }
                ScalarTerm::ByteSequencePredicate { .. } => {
                    opaque_out.push((
                        OpaqueAtom::Scalar(term),
                        semantic_vocabulary::ScalarType::BooleanBits(
                            semantic_vocabulary::BooleanWidth::BYTE,
                        ),
                    ));
                }
                ScalarTerm::IeeeFloatLiteral(_)
                | ScalarTerm::IeeeFloatField { .. }
                | ScalarTerm::WideInteger { .. }
                | ScalarTerm::IeeeFloatBits { .. } => {
                    return false;
                }
            }
        }
    }
    true
}

fn eval_concrete_int_bin(
    int_type: semantic_vocabulary::IntegerType,
    left: ConcreteValue,
    right: ConcreteValue,
    signed_op: impl FnOnce(i128, i128, u16) -> Option<i128>,
    unsigned_op: impl FnOnce(u128, u128, u16) -> Option<u128>,
) -> Option<ConcreteValue> {
    let bits = int_type.bits()?;
    match (int_type.sign(), left, right) {
        (
            semantic_vocabulary::IntegerSign::Signed,
            ConcreteValue::Signed(l),
            ConcreteValue::Signed(r),
        ) => {
            let value = signed_op(l, r, bits)?;
            let val = semantic_vocabulary::IntegerValue::Signed(value);
            int_type.admits(val).then_some(ConcreteValue::Signed(value))
        }
        (
            semantic_vocabulary::IntegerSign::Unsigned,
            ConcreteValue::Unsigned(l),
            ConcreteValue::Unsigned(r),
        ) => {
            let value = unsigned_op(l, r, bits)?;
            let val = semantic_vocabulary::IntegerValue::Unsigned(value);
            int_type
                .admits(val)
                .then_some(ConcreteValue::Unsigned(value))
        }
        (semantic_vocabulary::IntegerSign::Signed, _, _)
        | (semantic_vocabulary::IntegerSign::Unsigned, _, _) => None,
    }
}

fn wrap_signed(value: i128, bits: u16) -> i128 {
    if bits == 128 {
        value
    } else {
        let shift = 128 - bits;
        (value << shift) >> shift
    }
}

fn wrap_unsigned(value: u128, bits: u16) -> u128 {
    if bits == 128 {
        value
    } else {
        value & ((1u128 << bits) - 1)
    }
}

fn sat_signed(value: i128, bits: u16) -> Option<i128> {
    let (Some((min, max)), None) = fixed_int_bounds(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Signed, bits)
            .ok()?,
    )?
    else {
        return None;
    };
    Some(value.clamp(min, max))
}

fn eval_scalar_term(term: &ScalarTerm, vars: &[ModelVar<'_>]) -> Option<ConcreteValue> {
    use semantic_vocabulary::IntegerValue;
    match term {
        ScalarTerm::Value { id, .. } => vars[find_model_var(vars, *id)?].assigned,
        ScalarTerm::Application { .. }
        | ScalarTerm::DeclarationApplication { .. }
        | ScalarTerm::ByteSequencePredicate { .. }
        | ScalarTerm::ViewExtent { .. }
        | ScalarTerm::BooleanField { .. }
        | ScalarTerm::IntegerField { .. }
        | ScalarTerm::StructuralRead { .. } => vars[find_opaque_var(vars, term)?].assigned,
        ScalarTerm::Boolean(value) => Some(ConcreteValue::Bool(*value)),
        ScalarTerm::Integer { scalar_type, value } => {
            if !scalar_type.admits(*value) {
                return None;
            }
            match value {
                IntegerValue::Signed(v) => Some(ConcreteValue::Signed(*v)),
                IntegerValue::Unsigned(v) => Some(ConcreteValue::Unsigned(*v)),
            }
        }
        ScalarTerm::BooleanNot { operand } => match eval_scalar_term(operand, vars)? {
            ConcreteValue::Bool(v) => Some(ConcreteValue::Bool(!v)),
            ConcreteValue::Signed(_) | ConcreteValue::Unsigned(_) => None,
        },
        ScalarTerm::BooleanEqual { left, right } => {
            match (
                eval_scalar_term(left, vars)?,
                eval_scalar_term(right, vars)?,
            ) {
                (ConcreteValue::Bool(l), ConcreteValue::Bool(r)) => {
                    Some(ConcreteValue::Bool(l == r))
                }
                (ConcreteValue::Bool(_), ConcreteValue::Signed(_) | ConcreteValue::Unsigned(_))
                | (ConcreteValue::Signed(_) | ConcreteValue::Unsigned(_), _) => None,
            }
        }
        ScalarTerm::IntegerEqual {
            scalar_type,
            left,
            right,
        } => {
            let l = eval_scalar_term(left, vars)?;
            let r = eval_scalar_term(right, vars)?;
            let lv = match l {
                ConcreteValue::Signed(v) => IntegerValue::Signed(v),
                ConcreteValue::Unsigned(v) => IntegerValue::Unsigned(v),
                ConcreteValue::Bool(_) => return None,
            };
            let rv = match r {
                ConcreteValue::Signed(v) => IntegerValue::Signed(v),
                ConcreteValue::Unsigned(v) => IntegerValue::Unsigned(v),
                ConcreteValue::Bool(_) => return None,
            };
            Some(ConcreteValue::Bool(
                scalar_type.compare(lv, rv)? == std::cmp::Ordering::Equal,
            ))
        }
        ScalarTerm::IntegerLessThan {
            scalar_type,
            left,
            right,
        } => {
            let lv = match eval_scalar_term(left, vars)? {
                ConcreteValue::Signed(v) => IntegerValue::Signed(v),
                ConcreteValue::Unsigned(v) => IntegerValue::Unsigned(v),
                ConcreteValue::Bool(_) => return None,
            };
            let rv = match eval_scalar_term(right, vars)? {
                ConcreteValue::Signed(v) => IntegerValue::Signed(v),
                ConcreteValue::Unsigned(v) => IntegerValue::Unsigned(v),
                ConcreteValue::Bool(_) => return None,
            };
            Some(ConcreteValue::Bool(
                scalar_type.compare(lv, rv)? == std::cmp::Ordering::Less,
            ))
        }
        ScalarTerm::IntegerLessOrEqual {
            scalar_type,
            left,
            right,
        } => {
            let lv = match eval_scalar_term(left, vars)? {
                ConcreteValue::Signed(v) => IntegerValue::Signed(v),
                ConcreteValue::Unsigned(v) => IntegerValue::Unsigned(v),
                ConcreteValue::Bool(_) => return None,
            };
            let rv = match eval_scalar_term(right, vars)? {
                ConcreteValue::Signed(v) => IntegerValue::Signed(v),
                ConcreteValue::Unsigned(v) => IntegerValue::Unsigned(v),
                ConcreteValue::Bool(_) => return None,
            };
            Some(ConcreteValue::Bool(
                scalar_type.compare(lv, rv)? != std::cmp::Ordering::Greater,
            ))
        }
        ScalarTerm::IntegerBitwiseNot {
            scalar_type,
            operand,
        } => {
            let bits = scalar_type.bits()?;
            match (scalar_type.sign(), eval_scalar_term(operand, vars)?) {
                (semantic_vocabulary::IntegerSign::Signed, ConcreteValue::Signed(v)) => {
                    Some(ConcreteValue::Signed(wrap_signed(!v, bits)))
                }
                (semantic_vocabulary::IntegerSign::Unsigned, ConcreteValue::Unsigned(v)) => {
                    Some(ConcreteValue::Unsigned(wrap_unsigned(!v, bits)))
                }
                (
                    semantic_vocabulary::IntegerSign::Signed,
                    ConcreteValue::Unsigned(_) | ConcreteValue::Bool(_),
                )
                | (
                    semantic_vocabulary::IntegerSign::Unsigned,
                    ConcreteValue::Signed(_) | ConcreteValue::Bool(_),
                ) => None,
            }
        }
        ScalarTerm::IntegerWiden {
            source_type,
            target_type,
            operand,
        }
        | ScalarTerm::IntegerExactCast {
            source_type,
            target_type,
            operand,
        } => {
            let val = match eval_scalar_term(operand, vars)? {
                ConcreteValue::Signed(v) => IntegerValue::Signed(v),
                ConcreteValue::Unsigned(v) => IntegerValue::Unsigned(v),
                ConcreteValue::Bool(_) => return None,
            };
            if !source_type.admits(val) {
                return None;
            }
            let converted = match (target_type.sign(), val) {
                (semantic_vocabulary::IntegerSign::Signed, IntegerValue::Signed(v)) => {
                    IntegerValue::Signed(v)
                }
                (semantic_vocabulary::IntegerSign::Signed, IntegerValue::Unsigned(v)) => {
                    IntegerValue::Signed(i128::try_from(v).ok()?)
                }
                (semantic_vocabulary::IntegerSign::Unsigned, IntegerValue::Unsigned(v)) => {
                    IntegerValue::Unsigned(v)
                }
                (semantic_vocabulary::IntegerSign::Unsigned, IntegerValue::Signed(v)) => {
                    IntegerValue::Unsigned(u128::try_from(v).ok()?)
                }
            };
            if !target_type.admits(converted) {
                return None;
            }
            match converted {
                IntegerValue::Signed(v) => Some(ConcreteValue::Signed(v)),
                IntegerValue::Unsigned(v) => Some(ConcreteValue::Unsigned(v)),
            }
        }
        ScalarTerm::IntegerBitwiseAnd {
            scalar_type,
            left,
            right,
        } => eval_concrete_int_bin(
            *scalar_type,
            eval_scalar_term(left, vars)?,
            eval_scalar_term(right, vars)?,
            |l, r, bits| Some(wrap_signed(l & r, bits)),
            |l, r, bits| Some(wrap_unsigned(l & r, bits)),
        ),
        ScalarTerm::IntegerBitwiseOr {
            scalar_type,
            left,
            right,
        } => eval_concrete_int_bin(
            *scalar_type,
            eval_scalar_term(left, vars)?,
            eval_scalar_term(right, vars)?,
            |l, r, bits| Some(wrap_signed(l | r, bits)),
            |l, r, bits| Some(wrap_unsigned(l | r, bits)),
        ),
        ScalarTerm::IntegerBitwiseXor {
            scalar_type,
            left,
            right,
        } => eval_concrete_int_bin(
            *scalar_type,
            eval_scalar_term(left, vars)?,
            eval_scalar_term(right, vars)?,
            |l, r, bits| Some(wrap_signed(l ^ r, bits)),
            |l, r, bits| Some(wrap_unsigned(l ^ r, bits)),
        ),
        ScalarTerm::ExactIntegerAdd {
            scalar_type,
            left,
            right,
        } => eval_concrete_int_bin(
            *scalar_type,
            eval_scalar_term(left, vars)?,
            eval_scalar_term(right, vars)?,
            |l, r, _| l.checked_add(r),
            |l, r, _| l.checked_add(r),
        ),
        ScalarTerm::ExactIntegerSubtract {
            scalar_type,
            left,
            right,
        } => eval_concrete_int_bin(
            *scalar_type,
            eval_scalar_term(left, vars)?,
            eval_scalar_term(right, vars)?,
            |l, r, _| l.checked_sub(r),
            |l, r, _| l.checked_sub(r),
        ),
        ScalarTerm::ExactIntegerMultiply {
            scalar_type,
            left,
            right,
        } => eval_concrete_int_bin(
            *scalar_type,
            eval_scalar_term(left, vars)?,
            eval_scalar_term(right, vars)?,
            |l, r, _| l.checked_mul(r),
            |l, r, _| l.checked_mul(r),
        ),
        ScalarTerm::ExactIntegerDivide {
            scalar_type,
            left,
            right,
        } => eval_concrete_int_bin(
            *scalar_type,
            eval_scalar_term(left, vars)?,
            eval_scalar_term(right, vars)?,
            |l, r, _| (r != 0).then(|| l.checked_div(r)).flatten(),
            |l, r, _| (r != 0).then(|| l.checked_div(r)).flatten(),
        ),
        ScalarTerm::ExactIntegerRemainder {
            scalar_type,
            left,
            right,
        } => eval_concrete_int_bin(
            *scalar_type,
            eval_scalar_term(left, vars)?,
            eval_scalar_term(right, vars)?,
            |l, r, _| (r != 0).then(|| l.checked_rem(r)).flatten(),
            |l, r, _| (r != 0).then(|| l.checked_rem(r)).flatten(),
        ),
        ScalarTerm::WrappingIntegerAdd {
            scalar_type,
            left,
            right,
        } => eval_concrete_int_bin(
            *scalar_type,
            eval_scalar_term(left, vars)?,
            eval_scalar_term(right, vars)?,
            |l, r, bits| Some(wrap_signed(l.wrapping_add(r), bits)),
            |l, r, bits| Some(wrap_unsigned(l.wrapping_add(r), bits)),
        ),
        ScalarTerm::WrappingIntegerSubtract {
            scalar_type,
            left,
            right,
        } => eval_concrete_int_bin(
            *scalar_type,
            eval_scalar_term(left, vars)?,
            eval_scalar_term(right, vars)?,
            |l, r, bits| Some(wrap_signed(l.wrapping_sub(r), bits)),
            |l, r, bits| Some(wrap_unsigned(l.wrapping_sub(r), bits)),
        ),
        ScalarTerm::WrappingIntegerMultiply {
            scalar_type,
            left,
            right,
        } => eval_concrete_int_bin(
            *scalar_type,
            eval_scalar_term(left, vars)?,
            eval_scalar_term(right, vars)?,
            |l, r, bits| Some(wrap_signed(l.wrapping_mul(r), bits)),
            |l, r, bits| Some(wrap_unsigned(l.wrapping_mul(r), bits)),
        ),
        ScalarTerm::WrappingIntegerDivide {
            scalar_type,
            left,
            right,
        } => eval_concrete_int_bin(
            *scalar_type,
            eval_scalar_term(left, vars)?,
            eval_scalar_term(right, vars)?,
            |l, r, bits| {
                if r == 0 {
                    None
                } else {
                    Some(wrap_signed(l.wrapping_div(r), bits))
                }
            },
            |l, r, bits| {
                if r == 0 {
                    None
                } else {
                    Some(wrap_unsigned(l.wrapping_div(r), bits))
                }
            },
        ),
        ScalarTerm::WrappingIntegerRemainder {
            scalar_type,
            left,
            right,
        } => eval_concrete_int_bin(
            *scalar_type,
            eval_scalar_term(left, vars)?,
            eval_scalar_term(right, vars)?,
            |l, r, bits| {
                if r == 0 {
                    None
                } else {
                    Some(wrap_signed(l.wrapping_rem(r), bits))
                }
            },
            |l, r, bits| {
                if r == 0 {
                    None
                } else {
                    Some(wrap_unsigned(l.wrapping_rem(r), bits))
                }
            },
        ),
        ScalarTerm::SaturatingIntegerAdd {
            scalar_type,
            left,
            right,
        } => eval_concrete_int_bin(
            *scalar_type,
            eval_scalar_term(left, vars)?,
            eval_scalar_term(right, vars)?,
            |l, r, bits| sat_signed(l.saturating_add(r), bits),
            |l, r, bits| {
                let max = if bits == 128 {
                    u128::MAX
                } else {
                    (1u128 << bits) - 1
                };
                Some(l.saturating_add(r).min(max))
            },
        ),
        ScalarTerm::SaturatingIntegerSubtract {
            scalar_type,
            left,
            right,
        } => eval_concrete_int_bin(
            *scalar_type,
            eval_scalar_term(left, vars)?,
            eval_scalar_term(right, vars)?,
            |l, r, bits| sat_signed(l.saturating_sub(r), bits),
            |l, r, _| Some(l.saturating_sub(r)),
        ),
        ScalarTerm::SaturatingIntegerMultiply {
            scalar_type,
            left,
            right,
        } => eval_concrete_int_bin(
            *scalar_type,
            eval_scalar_term(left, vars)?,
            eval_scalar_term(right, vars)?,
            |l, r, bits| sat_signed(l.saturating_mul(r), bits),
            |l, r, bits| {
                let max = if bits == 128 {
                    u128::MAX
                } else {
                    (1u128 << bits) - 1
                };
                Some(l.saturating_mul(r).min(max))
            },
        ),
        ScalarTerm::SaturatingIntegerDivide {
            scalar_type,
            left,
            right,
        } => eval_concrete_int_bin(
            *scalar_type,
            eval_scalar_term(left, vars)?,
            eval_scalar_term(right, vars)?,
            |left_value, right_value, bits| {
                if right_value == 0 {
                    None
                } else {
                    sat_signed(left_value.saturating_div(right_value), bits)
                }
            },
            |left_value, right_value, _| (right_value != 0).then(|| left_value / right_value),
        ),
        ScalarTerm::SaturatingIntegerRemainder {
            scalar_type,
            left,
            right,
        } => eval_concrete_int_bin(
            *scalar_type,
            eval_scalar_term(left, vars)?,
            eval_scalar_term(right, vars)?,
            |left_value, right_value, bits| {
                if right_value == 0 {
                    None
                } else {
                    sat_signed(left_value.wrapping_rem(right_value), bits)
                }
            },
            |left_value, right_value, _| (right_value != 0).then(|| left_value % right_value),
        ),
        ScalarTerm::WrappingIntegerShiftLeft {
            value_type,
            count_type: _,
            value,
            count,
        } => {
            let bits = value_type.bits()?;
            let shift = match eval_scalar_term(count, vars)? {
                ConcreteValue::Unsigned(shift_value) => u32::try_from(shift_value).ok()?,
                ConcreteValue::Signed(shift_value) => u32::try_from(shift_value).ok()?,
                ConcreteValue::Bool(_) => return None,
            };
            let masked = shift % u32::from(bits);
            match (value_type.sign(), eval_scalar_term(value, vars)?) {
                (semantic_vocabulary::IntegerSign::Signed, ConcreteValue::Signed(operand)) => Some(
                    ConcreteValue::Signed(wrap_signed(operand.wrapping_shl(masked), bits)),
                ),
                (semantic_vocabulary::IntegerSign::Unsigned, ConcreteValue::Unsigned(operand)) => {
                    Some(ConcreteValue::Unsigned(wrap_unsigned(
                        operand.wrapping_shl(masked),
                        bits,
                    )))
                }
                (semantic_vocabulary::IntegerSign::Signed, ConcreteValue::Unsigned(_))
                | (semantic_vocabulary::IntegerSign::Signed, ConcreteValue::Bool(_))
                | (semantic_vocabulary::IntegerSign::Unsigned, ConcreteValue::Signed(_))
                | (semantic_vocabulary::IntegerSign::Unsigned, ConcreteValue::Bool(_)) => None,
            }
        }
        ScalarTerm::WrappingIntegerShiftRight {
            value_type,
            count_type: _,
            value,
            count,
        } => {
            let bits = value_type.bits()?;
            let shift = match eval_scalar_term(count, vars)? {
                ConcreteValue::Unsigned(shift_value) => u32::try_from(shift_value).ok()?,
                ConcreteValue::Signed(shift_value) => u32::try_from(shift_value).ok()?,
                ConcreteValue::Bool(_) => return None,
            };
            let masked = shift % u32::from(bits);
            match (value_type.sign(), eval_scalar_term(value, vars)?) {
                (semantic_vocabulary::IntegerSign::Signed, ConcreteValue::Signed(operand)) => Some(
                    ConcreteValue::Signed(wrap_signed(operand.wrapping_shr(masked), bits)),
                ),
                (semantic_vocabulary::IntegerSign::Unsigned, ConcreteValue::Unsigned(operand)) => {
                    Some(ConcreteValue::Unsigned(wrap_unsigned(
                        operand.wrapping_shr(masked),
                        bits,
                    )))
                }
                (semantic_vocabulary::IntegerSign::Signed, ConcreteValue::Unsigned(_))
                | (semantic_vocabulary::IntegerSign::Signed, ConcreteValue::Bool(_))
                | (semantic_vocabulary::IntegerSign::Unsigned, ConcreteValue::Signed(_))
                | (semantic_vocabulary::IntegerSign::Unsigned, ConcreteValue::Bool(_)) => None,
            }
        }
        ScalarTerm::ExactIntegerShiftLeft {
            value_type,
            count_type: _,
            value,
            count,
        } => {
            let bits = value_type.bits()?;
            let shift = match eval_scalar_term(count, vars)? {
                ConcreteValue::Unsigned(shift_value) => u32::try_from(shift_value).ok()?,
                ConcreteValue::Signed(shift_value) => u32::try_from(shift_value).ok()?,
                ConcreteValue::Bool(_) => return None,
            };
            if shift >= u32::from(bits) {
                return None;
            }
            match (value_type.sign(), eval_scalar_term(value, vars)?) {
                (semantic_vocabulary::IntegerSign::Signed, ConcreteValue::Signed(operand)) => {
                    let shifted = operand.checked_mul(1i128.checked_shl(shift)?)?;
                    let integer_value = IntegerValue::Signed(shifted);
                    value_type
                        .admits(integer_value)
                        .then_some(ConcreteValue::Signed(shifted))
                }
                (semantic_vocabulary::IntegerSign::Unsigned, ConcreteValue::Unsigned(operand)) => {
                    let shifted = operand.checked_mul(1u128.checked_shl(shift)?)?;
                    let integer_value = IntegerValue::Unsigned(shifted);
                    value_type
                        .admits(integer_value)
                        .then_some(ConcreteValue::Unsigned(shifted))
                }
                (semantic_vocabulary::IntegerSign::Signed, ConcreteValue::Unsigned(_))
                | (semantic_vocabulary::IntegerSign::Signed, ConcreteValue::Bool(_))
                | (semantic_vocabulary::IntegerSign::Unsigned, ConcreteValue::Signed(_))
                | (semantic_vocabulary::IntegerSign::Unsigned, ConcreteValue::Bool(_)) => None,
            }
        }
        ScalarTerm::ExactIntegerShiftRight {
            value_type,
            count_type: _,
            value,
            count,
        } => {
            let bits = value_type.bits()?;
            let shift = match eval_scalar_term(count, vars)? {
                ConcreteValue::Unsigned(shift_value) => u32::try_from(shift_value).ok()?,
                ConcreteValue::Signed(shift_value) => u32::try_from(shift_value).ok()?,
                ConcreteValue::Bool(_) => return None,
            };
            if shift >= u32::from(bits) {
                return None;
            }
            match (value_type.sign(), eval_scalar_term(value, vars)?) {
                (semantic_vocabulary::IntegerSign::Signed, ConcreteValue::Signed(operand)) => {
                    Some(ConcreteValue::Signed(operand >> shift))
                }
                (semantic_vocabulary::IntegerSign::Unsigned, ConcreteValue::Unsigned(operand)) => {
                    Some(ConcreteValue::Unsigned(operand >> shift))
                }
                (semantic_vocabulary::IntegerSign::Signed, ConcreteValue::Unsigned(_))
                | (semantic_vocabulary::IntegerSign::Signed, ConcreteValue::Bool(_))
                | (semantic_vocabulary::IntegerSign::Unsigned, ConcreteValue::Signed(_))
                | (semantic_vocabulary::IntegerSign::Unsigned, ConcreteValue::Bool(_)) => None,
            }
        }
        ScalarTerm::IeeeFloatLiteral(_)
        | ScalarTerm::IeeeFloatField { .. }
        | ScalarTerm::WideInteger { .. }
        | ScalarTerm::IeeeFloatBits { .. } => None,
    }
}

fn eval_math_term(
    term: &semantic_vocabulary::IntegerMathTerm,
    vars: &[ModelVar<'_>],
) -> Option<i128> {
    use semantic_vocabulary::IntegerMathTerm;
    match term {
        IntegerMathTerm::IntegerLiteral(literal) => {
            if literal.negative() {
                if literal.magnitude() == (i128::MAX as u128) + 1 {
                    Some(i128::MIN)
                } else {
                    Some(-i128::try_from(literal.magnitude()).ok()?)
                }
            } else {
                i128::try_from(literal.magnitude()).ok()
            }
        }
        IntegerMathTerm::Embed(scalar) => match eval_scalar_term(scalar, vars)? {
            ConcreteValue::Signed(v) => Some(v),
            ConcreteValue::Unsigned(v) => i128::try_from(v).ok(),
            ConcreteValue::Bool(_) => None,
        },
        IntegerMathTerm::Add(left, right) => {
            eval_math_term(left, vars)?.checked_add(eval_math_term(right, vars)?)
        }
        IntegerMathTerm::Subtract(left, right) => {
            eval_math_term(left, vars)?.checked_sub(eval_math_term(right, vars)?)
        }
        IntegerMathTerm::Multiply(left, right) => {
            eval_math_term(left, vars)?.checked_mul(eval_math_term(right, vars)?)
        }
        IntegerMathTerm::ShiftLeft { value, count } => {
            let base = eval_math_term(value, vars)?;
            let shift = u32::try_from(eval_math_term(count, vars)?).ok()?;
            if shift >= 127 {
                return None;
            }
            base.checked_mul(1i128.checked_shl(shift)?)
        }
        IntegerMathTerm::Quotient(left, right) => {
            let divisor = eval_math_term(right, vars)?;
            (divisor != 0)
                .then(|| eval_math_term(left, vars)?.checked_div(divisor))
                .flatten()
        }
        IntegerMathTerm::Remainder(left, right) => {
            let divisor = eval_math_term(right, vars)?;
            (divisor != 0)
                .then(|| eval_math_term(left, vars)?.checked_rem(divisor))
                .flatten()
        }
        IntegerMathTerm::MathValue { value, .. } => {
            match vars[find_model_var(vars, *value)?].assigned? {
                ConcreteValue::Signed(v) => Some(v),
                ConcreteValue::Unsigned(v) => i128::try_from(v).ok(),
                ConcreteValue::Bool(_) => None,
            }
        }
    }
}

#[derive(Clone, Copy)]
struct CaseVar<'a> {
    subject: &'a semantic_vocabulary::StructuralCaseSubject,
    assigned: Option<semantic_vocabulary::StructuralCaseId>,
}

fn eval_proposition(
    prop: &Proposition,
    vars: &[ModelVar<'_>],
    cases: &[CaseVar<'_>],
) -> Option<bool> {
    match prop {
        Proposition::Truth => Some(true),
        Proposition::Falsehood => Some(false),
        Proposition::StructuralCaseMembership { subject, case } => cases
            .iter()
            .find(|entry| entry.subject == subject)
            .and_then(|entry| entry.assigned.map(|active| active == *case)),
        Proposition::Equal(left, right) => {
            Some(eval_scalar_term(left, vars)? == eval_scalar_term(right, vars)?)
        }
        Proposition::DeclarationIdentity(identity) => {
            let left_val = eval_clause_value(identity, identity.left as usize, vars)?;
            let right_val = eval_clause_value(identity, identity.right as usize, vars)?;
            Some(left_val == right_val)
        }
        Proposition::LessThan(left, right) => {
            match (
                eval_scalar_term(left, vars)?,
                eval_scalar_term(right, vars)?,
            ) {
                (ConcreteValue::Signed(l), ConcreteValue::Signed(r)) => Some(l < r),
                (ConcreteValue::Unsigned(l), ConcreteValue::Unsigned(r)) => Some(l < r),
                (ConcreteValue::Bool(_), _)
                | (_, ConcreteValue::Bool(_))
                | (ConcreteValue::Signed(_), ConcreteValue::Unsigned(_))
                | (ConcreteValue::Unsigned(_), ConcreteValue::Signed(_)) => None,
            }
        }
        Proposition::LessOrEqual(left, right) => {
            match (
                eval_scalar_term(left, vars)?,
                eval_scalar_term(right, vars)?,
            ) {
                (ConcreteValue::Signed(l), ConcreteValue::Signed(r)) => Some(l <= r),
                (ConcreteValue::Unsigned(l), ConcreteValue::Unsigned(r)) => Some(l <= r),
                (ConcreteValue::Bool(_), _)
                | (_, ConcreteValue::Bool(_))
                | (ConcreteValue::Signed(_), ConcreteValue::Unsigned(_))
                | (ConcreteValue::Unsigned(_), ConcreteValue::Signed(_)) => None,
            }
        }
        Proposition::IntegerMathEqual(left, right) => {
            Some(eval_math_term(left, vars)? == eval_math_term(right, vars)?)
        }
        Proposition::IntegerMathLessThan(left, right) => {
            Some(eval_math_term(left, vars)? < eval_math_term(right, vars)?)
        }
        Proposition::IntegerMathLessOrEqual(left, right) => {
            Some(eval_math_term(left, vars)? <= eval_math_term(right, vars)?)
        }
        Proposition::Conjunction(parts) => {
            let mut all_true = true;
            for part in parts {
                all_true &= eval_proposition(part, vars, cases)?;
            }
            Some(all_true)
        }
        Proposition::Disjunction(parts) => {
            let mut any_true = false;
            for part in parts {
                any_true |= eval_proposition(part, vars, cases)?;
            }
            Some(any_true)
        }
        Proposition::Implication {
            premise,
            conclusion,
        } => {
            let premise_value = eval_proposition(premise, vars, cases)?;
            let conclusion_value = eval_proposition(conclusion, vars, cases)?;
            Some(!premise_value || conclusion_value)
        }
        Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::IeeeFloatIntegerExact { .. }
        | Proposition::ContentConservation(_)
        | Proposition::IsMere(_)
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::Universal { .. }
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => None,
    }
}

/// Three-valued partial evaluator used only during MRV search and unit
/// propagation when some variables are still unassigned. Final witness
/// acceptance always uses strict `eval_proposition` inside `verify_all`.
fn eval_proposition_partial(
    prop: &Proposition,
    vars: &[ModelVar<'_>],
    cases: &[CaseVar<'_>],
) -> Option<bool> {
    match prop {
        Proposition::Conjunction(parts) => {
            let mut all_true = true;
            for part in parts {
                match eval_proposition_partial(part, vars, cases) {
                    Some(false) => return Some(false),
                    Some(true) => {}
                    None => all_true = false,
                }
            }
            all_true.then_some(true)
        }
        Proposition::Disjunction(parts) => {
            let mut all_false = true;
            for part in parts {
                match eval_proposition_partial(part, vars, cases) {
                    Some(true) => return Some(true),
                    Some(false) => {}
                    None => all_false = false,
                }
            }
            all_false.then_some(false)
        }
        Proposition::Implication {
            premise,
            conclusion,
        } => match eval_proposition_partial(premise, vars, cases) {
            Some(false) => Some(true),
            Some(true) => eval_proposition_partial(conclusion, vars, cases),
            None => match eval_proposition_partial(conclusion, vars, cases) {
                Some(true) => Some(true),
                Some(false) | None => None,
            },
        },
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::Equal(..)
        | Proposition::DeclarationIdentity(_)
        | Proposition::LessThan(..)
        | Proposition::LessOrEqual(..)
        | Proposition::IntegerMathEqual(..)
        | Proposition::IntegerMathLessThan(..)
        | Proposition::IntegerMathLessOrEqual(..)
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::IeeeFloatIntegerExact { .. }
        | Proposition::ContentConservation(_)
        | Proposition::IsMere(_)
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::Universal { .. }
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => eval_proposition(prop, vars, cases),
    }
}

#[derive(Clone, Copy)]
enum ArmComparison {
    Equal,
    Less,
    LessOrEqual,
}

// Compare only like domains. Bias signed endpoints so their unsigned keys
// preserve order even at i128::MIN and i128::MAX.
fn scalar_interval(term: &ScalarTerm, vars: &[ModelVar<'_>]) -> Option<(u8, u128, u128)> {
    let signed_key = |value: i128| (value as u128) ^ (1 << 127);
    if let Some(value) = eval_scalar_term(term, vars) {
        let (domain, key) = match value {
            ConcreteValue::Bool(flag) => (0, u128::from(flag)),
            ConcreteValue::Signed(number) => (1, signed_key(number)),
            ConcreteValue::Unsigned(number) => (2, number),
        };
        return Some((domain, key, key));
    }
    let var = &vars[find_atom_var(vars, term)?];
    use semantic_vocabulary::{IntegerSign, ScalarType};
    match var.scalar_type {
        ScalarType::BooleanBits(_) => Some((0, 0, 1)),
        ScalarType::Integer(integer) => match integer.sign() {
            IntegerSign::Signed => {
                Some((1, signed_key(var.min_signed), signed_key(var.max_signed)))
            }
            IntegerSign::Unsigned => Some((2, var.min_unsigned, var.max_unsigned)),
        },
        ScalarType::Callable(_) | ScalarType::IeeeFloat(_) => None,
    }
}

fn compare_intervals(
    left: &ScalarTerm,
    right: &ScalarTerm,
    comparison: ArmComparison,
    vars: &[ModelVar<'_>],
) -> Option<bool> {
    let (domain, low, high) = scalar_interval(left, vars)?;
    let (other, minimum, maximum) = scalar_interval(right, vars)?;
    if domain != other || (domain == 0 && !matches!(comparison, ArmComparison::Equal)) {
        return None;
    }
    let (holds, impossible) = match comparison {
        ArmComparison::Equal => (
            low == high && low == minimum && low == maximum,
            high < minimum || maximum < low,
        ),
        ArmComparison::Less => (high < minimum, low >= maximum),
        ArmComparison::LessOrEqual => (high <= minimum, low > maximum),
    };
    (holds || impossible).then_some(holds)
}

fn forward_equality(prop: &Proposition, vars: &mut [ModelVar<'_>]) -> bool {
    let Proposition::Equal(left, right) = prop else {
        return true;
    };
    for (target, expression) in [(left, right), (right, left)] {
        let Some(index) = find_atom_var(vars, target) else {
            continue;
        };
        let value = eval_scalar_term(expression, vars).or_else(|| {
            let (inner, positive) = unwrap_boolean_term(expression, true);
            let (left, right, comparison) =
                if let ScalarTerm::IntegerEqual { left, right, .. } = inner {
                    (left, right, ArmComparison::Equal)
                } else if let ScalarTerm::IntegerLessThan { left, right, .. } = inner {
                    (left, right, ArmComparison::Less)
                } else if let ScalarTerm::IntegerLessOrEqual { left, right, .. } = inner {
                    (left, right, ArmComparison::LessOrEqual)
                } else {
                    return None;
                };
            Some(ConcreteValue::Bool(
                compare_intervals(left, right, comparison, vars)? == positive,
            ))
        });
        if let Some(value) = value {
            if vars[index]
                .assigned
                .is_some_and(|assigned| assigned != value)
            {
                return false;
            }
            vars[index].assigned = Some(value);
        }
    }
    true
}

fn eval_arm_feasible_partial(
    prop: &Proposition,
    vars: &[ModelVar<'_>],
    cases: &[CaseVar<'_>],
    relations: &[VarRelation],
) -> Option<bool> {
    match prop {
        Proposition::Conjunction(parts) => {
            // Local pins are hints only. Overflow leaves later pins unknown.
            let mut pins = [(usize::MAX, ConcreteValue::Bool(false)); 8];
            let mut used = 0;
            let mut complete = true;
            for part in parts {
                match eval_arm_feasible_partial(part, vars, cases, relations) {
                    Some(false) => return Some(false),
                    Some(true) => continue,
                    None => complete = false,
                }
                if let Proposition::Equal(left, right) = part {
                    for (target, source) in [(left, right), (right, left)] {
                        if let Some(index) = find_atom_var(vars, target)
                            && let Some(value) = eval_scalar_term(source, vars)
                        {
                            if pins[..used]
                                .iter()
                                .any(|&(slot, previous)| slot == index && value != previous)
                            {
                                return Some(false);
                            }
                            if used < pins.len() {
                                pins[used] = (index, value);
                                used += 1;
                            }
                        }
                    }
                }
            }
            complete.then_some(true)
        }
        Proposition::Equal(left, right) => {
            if let Some(result) = compare_intervals(left, right, ArmComparison::Equal, vars) {
                return Some(result);
            }
            let first = find_atom_var(vars, left);
            let second = find_atom_var(vars, right);
            if let (Some(first), Some(second)) = (first, second) {
                for relation in relations {
                    if let VarRelation::Equal { left, right } | VarRelation::NotEqual { left, right } = *relation
                        && ((first, second) == (left, right) || (first, second) == (right, left))
                    {
                        return Some(matches!(relation, VarRelation::Equal { .. }));
                    }
                }
            } else if let Some((index, value)) = first
                .zip(literal_value(right))
                .or_else(|| second.zip(literal_value(left)))
                && relations.iter().any(|relation| {
                    matches!(*relation, VarRelation::NotLiteral { var, literal } if var == index && literal == value)
                })
            {
                return Some(false);
            }
            None
        }
        Proposition::LessThan(left, right) => {
            compare_intervals(left, right, ArmComparison::Less, vars)
        }
        Proposition::LessOrEqual(left, right) => {
            compare_intervals(left, right, ArmComparison::LessOrEqual, vars)
        }
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::DeclarationIdentity(_)
        | Proposition::IntegerMathEqual(..)
        | Proposition::IntegerMathLessThan(..)
        | Proposition::IntegerMathLessOrEqual(..)
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::IeeeFloatIntegerExact { .. }
        | Proposition::ContentConservation(_)
        | Proposition::IsMere(_)
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::Universal { .. }
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. }
        | Proposition::Disjunction(_)
        | Proposition::Implication { .. } => eval_proposition_partial(prop, vars, cases),
    }
}

fn tighten_var_bound(
    var: &mut ModelVar<'_>,
    literal: ConcreteValue,
    is_upper: bool,
    strict: bool,
) -> bool {
    match (literal, var.scalar_type) {
        (ConcreteValue::Signed(lit), semantic_vocabulary::ScalarType::Integer(_)) => {
            if is_upper {
                let bound = if strict {
                    lit.checked_sub(1)
                } else {
                    Some(lit)
                };
                let Some(b) = bound else { return false };
                var.max_signed = var.max_signed.min(b);
            } else {
                let bound = if strict {
                    lit.checked_add(1)
                } else {
                    Some(lit)
                };
                let Some(b) = bound else { return false };
                var.min_signed = var.min_signed.max(b);
            }
            var.min_signed <= var.max_signed
        }
        (ConcreteValue::Unsigned(lit), semantic_vocabulary::ScalarType::Integer(_)) => {
            if is_upper {
                let bound = if strict {
                    lit.checked_sub(1)
                } else {
                    Some(lit)
                };
                let Some(b) = bound else { return false };
                var.max_unsigned = var.max_unsigned.min(b);
            } else {
                let bound = if strict {
                    lit.checked_add(1)
                } else {
                    Some(lit)
                };
                let Some(b) = bound else { return false };
                var.min_unsigned = var.min_unsigned.max(b);
            }
            var.min_unsigned <= var.max_unsigned
        }
        (
            ConcreteValue::Signed(_) | ConcreteValue::Unsigned(_),
            semantic_vocabulary::ScalarType::BooleanBits(_)
            | semantic_vocabulary::ScalarType::IeeeFloat(_)
            | semantic_vocabulary::ScalarType::Callable(_),
        )
        | (
            ConcreteValue::Bool(_),
            semantic_vocabulary::ScalarType::BooleanBits(_)
            | semantic_vocabulary::ScalarType::Integer(_)
            | semantic_vocabulary::ScalarType::IeeeFloat(_)
            | semantic_vocabulary::ScalarType::Callable(_),
        ) => false,
    }
}

fn literal_value(term: &ScalarTerm) -> Option<ConcreteValue> {
    if let ScalarTerm::Boolean(b) = term {
        return Some(ConcreteValue::Bool(*b));
    }
    if let ScalarTerm::Integer { scalar_type, value } = term
        && scalar_type.admits(*value)
    {
        return match value {
            semantic_vocabulary::IntegerValue::Signed(v) => Some(ConcreteValue::Signed(*v)),
            semantic_vocabulary::IntegerValue::Unsigned(v) => Some(ConcreteValue::Unsigned(*v)),
        };
    }
    None
}

#[derive(Clone, Copy)]
enum VarRelation {
    /// `left < right` when `strict`, else `left <= right`.
    Order {
        left: usize,
        right: usize,
        strict: bool,
    },
    /// `left == right`.
    Equal { left: usize, right: usize },
    /// `left != right`.
    NotEqual { left: usize, right: usize },
    /// `var != literal`.
    NotLiteral { var: usize, literal: ConcreteValue },
    /// `def == src + offset` (exact integer arithmetic).
    AffineOffset {
        def: usize,
        src: usize,
        offset: i128,
    },
    /// `def == widen/exact_cast(src)`.
    Cast { def: usize, src: usize },
}

fn unwrap_boolean_term(mut term: &ScalarTerm, mut expected: bool) -> (&ScalarTerm, bool) {
    for _ in 0..8 {
        match term {
            ScalarTerm::BooleanNot { operand } => {
                term = operand.as_ref();
                expected = !expected;
            }
            ScalarTerm::BooleanEqual { left, right } => {
                if let ScalarTerm::Boolean(flag) = right.as_ref() {
                    term = left.as_ref();
                    if !*flag {
                        expected = !expected;
                    }
                } else if let ScalarTerm::Boolean(flag) = left.as_ref() {
                    term = right.as_ref();
                    if !*flag {
                        expected = !expected;
                    }
                } else {
                    break;
                }
            }
            ScalarTerm::Value { .. }
            | ScalarTerm::DeclarationApplication { .. }
            | ScalarTerm::Application { .. }
            | ScalarTerm::StructuralRead { .. }
            | ScalarTerm::IeeeFloatLiteral(_)
            | ScalarTerm::BooleanField { .. }
            | ScalarTerm::IntegerField { .. }
            | ScalarTerm::IeeeFloatField { .. }
            | ScalarTerm::ViewExtent { .. }
            | ScalarTerm::Boolean(_)
            | ScalarTerm::IntegerEqual { .. }
            | ScalarTerm::IntegerLessThan { .. }
            | ScalarTerm::IntegerLessOrEqual { .. }
            | ScalarTerm::IntegerBitwiseAnd { .. }
            | ScalarTerm::IntegerBitwiseNot { .. }
            | ScalarTerm::IntegerWiden { .. }
            | ScalarTerm::IntegerExactCast { .. }
            | ScalarTerm::IntegerBitwiseOr { .. }
            | ScalarTerm::IntegerBitwiseXor { .. }
            | ScalarTerm::WrappingIntegerShiftLeft { .. }
            | ScalarTerm::WrappingIntegerShiftRight { .. }
            | ScalarTerm::ExactIntegerShiftLeft { .. }
            | ScalarTerm::ExactIntegerShiftRight { .. }
            | ScalarTerm::ExactIntegerAdd { .. }
            | ScalarTerm::ExactIntegerSubtract { .. }
            | ScalarTerm::ExactIntegerMultiply { .. }
            | ScalarTerm::ExactIntegerDivide { .. }
            | ScalarTerm::ExactIntegerRemainder { .. }
            | ScalarTerm::WrappingIntegerDivide { .. }
            | ScalarTerm::WrappingIntegerRemainder { .. }
            | ScalarTerm::SaturatingIntegerDivide { .. }
            | ScalarTerm::SaturatingIntegerRemainder { .. }
            | ScalarTerm::Integer { .. }
            | ScalarTerm::WrappingIntegerAdd { .. }
            | ScalarTerm::SaturatingIntegerAdd { .. }
            | ScalarTerm::WrappingIntegerSubtract { .. }
            | ScalarTerm::SaturatingIntegerSubtract { .. }
            | ScalarTerm::WrappingIntegerMultiply { .. }
            | ScalarTerm::SaturatingIntegerMultiply { .. }
            | ScalarTerm::ByteSequencePredicate { .. }
            | ScalarTerm::WideInteger { .. }
            | ScalarTerm::IeeeFloatBits { .. } => break,
        }
    }
    (term, expected)
}

fn record_order_constraint(
    vars: &mut [ModelVar<'_>],
    relations: &mut Vec<VarRelation>,
    lhs: &ScalarTerm,
    rhs: &ScalarTerm,
    strict: bool,
) -> bool {
    if let Some(left_idx) = find_atom_var(vars, lhs) {
        if let Some(lit) = literal_value(rhs) {
            return tighten_var_bound(&mut vars[left_idx], lit, true, strict);
        }
        if let Some(right_idx) = find_atom_var(vars, rhs) {
            if left_idx == right_idx {
                return !strict;
            }
            relations.push(VarRelation::Order {
                left: left_idx,
                right: right_idx,
                strict,
            });
        }
    } else if let Some(right_idx) = find_atom_var(vars, rhs)
        && let Some(lit) = literal_value(lhs)
    {
        return tighten_var_bound(&mut vars[right_idx], lit, false, strict);
    }
    true
}

fn record_equality_constraint(
    vars: &mut [ModelVar<'_>],
    relations: &mut Vec<VarRelation>,
    lhs: &ScalarTerm,
    rhs: &ScalarTerm,
    equal: bool,
) -> bool {
    if equal {
        if let Some(left_idx) = find_atom_var(vars, lhs) {
            if let Some(lit) = literal_value(rhs) {
                if let Some(existing) = vars[left_idx].assigned {
                    if existing != lit {
                        return false;
                    }
                } else {
                    vars[left_idx].assigned = Some(lit);
                }
                return true;
            }
            if let Some(right_idx) = find_atom_var(vars, rhs)
                && left_idx != right_idx
            {
                relations.push(VarRelation::Equal {
                    left: left_idx,
                    right: right_idx,
                });
            }
        } else if let Some(right_idx) = find_atom_var(vars, rhs)
            && let Some(lit) = literal_value(lhs)
        {
            if let Some(existing) = vars[right_idx].assigned {
                if existing != lit {
                    return false;
                }
            } else {
                vars[right_idx].assigned = Some(lit);
            }
        }
        true
    } else {
        if let Some(left_idx) = find_atom_var(vars, lhs) {
            if let Some(lit) = literal_value(rhs) {
                relations.push(VarRelation::NotLiteral {
                    var: left_idx,
                    literal: lit,
                });
                if vars[left_idx].assigned == Some(lit) {
                    return false;
                }
            } else if let Some(right_idx) = find_atom_var(vars, rhs) {
                if left_idx == right_idx {
                    return false;
                }
                relations.push(VarRelation::NotEqual {
                    left: left_idx,
                    right: right_idx,
                });
            }
        } else if let Some(right_idx) = find_atom_var(vars, rhs)
            && let Some(lit) = literal_value(lhs)
        {
            relations.push(VarRelation::NotLiteral {
                var: right_idx,
                literal: lit,
            });
            if vars[right_idx].assigned == Some(lit) {
                return false;
            }
        }
        true
    }
}

/// Sound concrete scalar satisfiability filter: returns `true` only when a
/// single concrete valuation maps every referenced `ValueId` and opaque scalar
/// atom into its declared type domain and makes EVERY assumption and EVERY
/// axiom evaluate strictly to `Some(true)`. Any unsupported proposition,
/// overflow, or unknown value fails closed (`false`) so the full prover runs.
#[cfg(test)]
pub(crate) fn has_concrete_scalar_model(
    tables: &MachineTables,
    assumptions: &[&Proposition],
    axioms: &[&Proposition],
) -> bool {
    find_concrete_scalar_model(tables, assumptions, axioms, &[], None).is_some()
}

// A single dense slot space covers scalar variables followed by case subjects.
// Transposing the input rows gives the dirty worklist its reverse edges.
struct WatchRows {
    offsets: Box<[usize]>,
    entries: Box<[usize]>,
}

impl WatchRows {
    fn new(rows: usize, mut edges: Vec<(usize, usize)>) -> Self {
        edges.sort_unstable();
        edges.dedup();
        let mut offsets = vec![0; rows + 1];
        for &(row, _) in &edges {
            offsets[row + 1] += 1;
        }
        for row in 0..rows {
            offsets[row + 1] += offsets[row];
        }
        Self {
            offsets: offsets.into_boxed_slice(),
            entries: edges.into_iter().map(|(_, entry)| entry).collect(),
        }
    }
    fn row(&self, index: usize) -> &[usize] {
        &self.entries[self.offsets[index]..self.offsets[index + 1]]
    }
}

#[derive(Clone, Copy)]
enum Watch<'a> {
    Relation(VarRelation),
    Conjunct(&'a Proposition),
    Disjunction(usize),
    Arm(usize, usize, &'a Proposition),
}

struct ModelWatches<'a> {
    tasks: Box<[Watch<'a>]>,
    inputs: WatchRows,
    watchers: WatchRows,
    arm_starts: Box<[usize]>,
}

impl<'a> ModelWatches<'a> {
    fn build(
        vars: &[ModelVar<'_>],
        cases: &[CaseVar<'_>],
        relations: &[VarRelation],
        conjuncts: &[&'a Proposition],
        disjunctions: &[Vec<&'a Proposition>],
    ) -> Option<Self> {
        let mut tasks = Vec::new();
        let mut edges = Vec::new();
        let mut arm_starts = Vec::new();
        if !disjunctions.is_empty() {
            for &relation in relations {
                let (first, second) = match relation {
                    VarRelation::Order { left, right, .. }
                    | VarRelation::Equal { left, right }
                    | VarRelation::NotEqual { left, right } => (left, right),
                    VarRelation::NotLiteral { var, .. } => (var, var),
                    VarRelation::AffineOffset { def, src, .. } | VarRelation::Cast { def, src } => {
                        (def, src)
                    }
                };
                edges.extend([(first, tasks.len()), (second, tasks.len())]);
                tasks.push(Watch::Relation(relation));
            }
            let mut add = |task: Watch<'a>, parent: Option<usize>| -> Option<usize> {
                let prop = match task {
                    Watch::Conjunct(prop) | Watch::Arm(_, _, prop) => prop,
                    Watch::Disjunction(_) => {
                        tasks.push(task);
                        return Some(tasks.len() - 1);
                    }
                    Watch::Relation(_) => return None,
                };
                let (mut ids, mut atoms, mut subjects) = (Vec::new(), Vec::new(), Vec::new());
                if !collect_prop_value_ids(prop, &mut ids, &mut atoms, &mut subjects) {
                    return None;
                }
                let mut link = |slot| {
                    edges.push((slot, tasks.len()));
                    if let Some(index) = parent {
                        edges.push((slot, index));
                    }
                };
                for (id, _) in ids {
                    link(find_model_var(vars, id)?);
                }
                for (atom, _) in atoms {
                    link(match atom {
                        OpaqueAtom::Scalar(term) => find_opaque_var(vars, term)?,
                        OpaqueAtom::ClauseApp {
                            identity,
                            node_index,
                        } => find_clause_app_var(vars, identity, node_index)?,
                    });
                }
                for (subject, _) in subjects {
                    link(vars.len() + cases.iter().position(|entry| entry.subject == subject)?);
                }
                tasks.push(task);
                Some(tasks.len() - 1)
            };
            for &prop in conjuncts {
                if matches!(
                    prop,
                    Proposition::Equal(..) | Proposition::Implication { .. }
                ) {
                    add(Watch::Conjunct(prop), None)?;
                }
            }
            for (index, arms) in disjunctions.iter().enumerate() {
                let parent = add(Watch::Disjunction(index), None)?;
                arm_starts.push(parent + 1);
                for (position, &arm) in arms.iter().enumerate() {
                    add(Watch::Arm(index, position, arm), Some(parent))?;
                }
            }
        }
        let inputs = WatchRows::new(
            tasks.len(),
            edges.iter().map(|&(slot, task)| (task, slot)).collect(),
        );
        let watchers = WatchRows::new(vars.len() + cases.len(), edges);
        Some(Self {
            tasks: tasks.into_boxed_slice(),
            inputs,
            watchers,
            arm_starts: arm_starts.into_boxed_slice(),
        })
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ArmState {
    Dormant,
    Open(usize),
    Chosen(usize),
    Satisfied,
}

#[derive(Clone, Copy)]
struct Decision {
    disjunction: usize,
    next: usize,
    scalar_len: usize,
    case_len: usize,
    state_len: usize,
    removed_len: usize,
    published_len: usize,
    relation_len: usize,
    conjunct_len: usize,
}

fn find_concrete_scalar_model(
    tables: &MachineTables,
    assumptions: &[&Proposition],
    axioms: &[&Proposition],
    seed_positions: &[usize],
    parent_witness: Option<&ConcreteWitness>,
) -> Option<ConcreteWitness> {
    scalar_model(
        (&tables.values).into(),
        assumptions,
        axioms,
        seed_positions,
        parent_witness,
        None,
    )
}

pub(crate) fn has_call_counterexample(
    values: crate::known::ProofValues<'_>,
    assumptions: &[&Proposition],
    axioms: &[&Proposition],
    goal: &Proposition,
) -> bool {
    scalar_model(values, assumptions, axioms, &[], None, Some(goal)).is_some()
}

fn scalar_model(
    values: crate::known::ProofValues<'_>,
    assumptions: &[&Proposition],
    axioms: &[&Proposition],
    seed_positions: &[usize],
    parent_witness: Option<&ConcreteWitness>,
    goal: Option<&Proposition>,
) -> Option<ConcreteWitness> {
    let mut raw_vars: Vec<(
        semantic_vocabulary::ValueId,
        semantic_vocabulary::ScalarType,
    )> = Vec::new();
    let mut raw_opaque: Vec<(OpaqueAtom<'_>, semantic_vocabulary::ScalarType)> = Vec::new();
    let mut raw_cases: Vec<(
        &semantic_vocabulary::StructuralCaseSubject,
        semantic_vocabulary::StructuralCaseId,
    )> = Vec::new();
    for &prop in assumptions {
        if !collect_prop_value_ids(prop, &mut raw_vars, &mut raw_opaque, &mut raw_cases) {
            return None;
        }
    }
    for prop in axioms.iter().copied().chain(goal) {
        if !collect_prop_value_ids(prop, &mut raw_vars, &mut raw_opaque, &mut raw_cases) {
            return None;
        }
    }
    let mut case_vars: Vec<CaseVar<'_>> = Vec::new();
    let mut case_observed: Vec<Vec<semantic_vocabulary::StructuralCaseId>> = Vec::new();
    for (subject, case) in raw_cases {
        if let Some(case_index) = case_vars.iter().position(|entry| entry.subject == subject) {
            if !case_observed[case_index].contains(&case) {
                case_observed[case_index].push(case);
            }
        } else {
            case_vars.push(CaseVar {
                subject,
                assigned: None,
            });
            case_observed.push(vec![case]);
        }
    }
    let scalar_types_match = |left: semantic_vocabulary::ScalarType,
                              right: semantic_vocabulary::ScalarType| {
        left == right
            || (matches!(left, semantic_vocabulary::ScalarType::BooleanBits(_))
                && matches!(right, semantic_vocabulary::ScalarType::BooleanBits(_)))
    };
    fn make_var<'a>(
        id: Option<semantic_vocabulary::ValueId>,
        opaque: Option<OpaqueAtom<'a>>,
        prop_type: semantic_vocabulary::ScalarType,
    ) -> Option<ModelVar<'a>> {
        let (min_signed, max_signed, min_unsigned, max_unsigned) = match prop_type {
            semantic_vocabulary::ScalarType::BooleanBits(_) => (0, 0, 0, 0),
            semantic_vocabulary::ScalarType::Integer(int_type) => {
                let (signed_bounds, unsigned_bounds) = fixed_int_bounds(int_type)?;
                match (signed_bounds, unsigned_bounds) {
                    (Some((lo, hi)), None) => (lo, hi, 0, 0),
                    (None, Some((lo, hi))) => (0, 0, lo, hi),
                    (Some(_), Some(_)) | (None, None) => return None,
                }
            }
            semantic_vocabulary::ScalarType::IeeeFloat(_)
            | semantic_vocabulary::ScalarType::Callable(_) => return None,
        };
        Some(ModelVar {
            id,
            opaque,
            scalar_type: prop_type,
            assigned: None,
            min_signed,
            max_signed,
            min_unsigned,
            max_unsigned,
        })
    }
    let mut vars: Vec<ModelVar<'_>> = Vec::with_capacity(raw_vars.len() + raw_opaque.len());
    // Place opaque terms first (`id: None`) so `vars` stays sorted by `var.id` (`None < Some(_)`).
    for (atom, prop_type) in raw_opaque {
        let existing_idx = match atom {
            OpaqueAtom::Scalar(term) => find_opaque_var(&vars, term),
            OpaqueAtom::ClauseApp {
                identity,
                node_index,
            } => find_clause_app_var(&vars, identity, node_index),
        };
        if let Some(existing_idx) = existing_idx {
            if !scalar_types_match(vars[existing_idx].scalar_type, prop_type) {
                return None;
            }
            continue;
        }
        let var = make_var(None, Some(atom), prop_type)?;
        vars.push(var);
    }
    raw_vars.sort_unstable_by_key(|(id, _)| *id);
    for (id, prop_type) in raw_vars {
        if let Some(last) = vars.last()
            && last.id == Some(id)
        {
            if !scalar_types_match(last.scalar_type, prop_type) {
                return None;
            }
            continue;
        }
        if let Some(declared) = values.scalar_type(id)
            && !scalar_types_match(declared, prop_type)
        {
            return None;
        }
        let var = make_var(Some(id), None, prop_type)?;
        vars.push(var);
    }
    if vars.len() + case_vars.len() > 512 {
        return None;
    }
    let extract_witness = |candidate: &[ModelVar<'_>], cases: &[CaseVar<'_>]| -> ConcreteWitness {
        let opaque_end = candidate.partition_point(|var| var.id.is_none());
        let values: Vec<_> = candidate[opaque_end..]
            .iter()
            .filter_map(|var| Some((var.id?, var.assigned?)))
            .collect();
        let captured_cases: Vec<_> = cases
            .iter()
            .filter_map(|entry| Some((entry.subject.clone(), entry.assigned?)))
            .collect();
        let opaques: Vec<_> = if opaque_end <= 32 {
            candidate[..opaque_end]
                .iter()
                .filter_map(|var| match (var.opaque, var.assigned) {
                    (Some(OpaqueAtom::Scalar(term)), Some(val)) => Some((term.clone(), val)),
                    (Some(OpaqueAtom::ClauseApp { .. }) | None, _) | (_, None) => None,
                })
                .collect()
        } else {
            Vec::new()
        };
        ConcreteWitness {
            values,
            cases: captured_cases,
            opaques,
        }
    };
    // Pin direct literal equalities, tighten interval bounds, and record relational constraints.
    let mut is_defined = vec![false; vars.len()];
    let mut relations: Vec<VarRelation> = Vec::new();
    // Equate syntactically identical `ClauseApp` nodes up front so duplicate pure
    // calls automatically share a concrete result on the first seed.
    {
        let opaque_end = vars.partition_point(|var| var.id.is_none());
        for left_index in 0..opaque_end {
            let Some(OpaqueAtom::ClauseApp {
                identity: left_identity,
                node_index: left_node,
            }) = vars[left_index].opaque
            else {
                continue;
            };
            let semantic_vocabulary::ClauseOperand::Application {
                declaration: left_decl,
                arguments: left_args,
            } = &left_identity.values[left_node].operand
            else {
                continue;
            };
            for (right_index, right_var) in vars
                .iter()
                .enumerate()
                .take(opaque_end)
                .skip(left_index + 1)
            {
                let Some(OpaqueAtom::ClauseApp {
                    identity: right_identity,
                    node_index: right_node,
                }) = right_var.opaque
                else {
                    continue;
                };
                let semantic_vocabulary::ClauseOperand::Application {
                    declaration: right_decl,
                    arguments: right_args,
                } = &right_identity.values[right_node].operand
                else {
                    continue;
                };
                if left_decl == right_decl
                    && left_args.len() == right_args.len()
                    && left_args.iter().zip(right_args.iter()).all(|(&la, &ra)| {
                        left_identity.values[la as usize].operand
                            == right_identity.values[ra as usize].operand
                    })
                {
                    relations.push(VarRelation::Equal {
                        left: left_index,
                        right: right_index,
                    });
                }
            }
        }
    }
    let mut flat_conjuncts: Vec<&Proposition> =
        Vec::with_capacity(assumptions.len() + axioms.len());
    let mut prop_stack: Vec<&Proposition> = assumptions
        .iter()
        .copied()
        .chain(axioms.iter().copied())
        .collect();
    while let Some(prop) = prop_stack.pop() {
        if let Proposition::Conjunction(parts) = prop {
            for part in parts {
                prop_stack.push(part);
            }
        } else {
            flat_conjuncts.push(prop);
        }
    }
    let mut disjunctions: Vec<Vec<&Proposition>> = Vec::new();
    let mut implications: Vec<(&Proposition, &Proposition)> = Vec::new();
    let apply_prop_constraints = |prop: &Proposition,
                                  vars: &mut [ModelVar<'_>],
                                  case_vars: &mut [CaseVar<'_>],
                                  relations: &mut Vec<VarRelation>,
                                  is_defined: &mut [bool]|
     -> bool {
        match prop {
            Proposition::StructuralCaseMembership { subject, case } => {
                if let Some(entry) = case_vars.iter_mut().find(|entry| entry.subject == subject) {
                    if let Some(existing) = entry.assigned {
                        if existing != *case {
                            return false;
                        }
                    } else {
                        entry.assigned = Some(*case);
                    }
                }
            }
            Proposition::DeclarationIdentity(identity) => {
                let left_index = identity.left as usize;
                let right_index = identity.right as usize;
                let left_var = find_clause_atom_var(vars, identity, left_index);
                let right_var = find_clause_atom_var(vars, identity, right_index);
                let left_lit = clause_literal_value(identity, left_index);
                let right_lit = clause_literal_value(identity, right_index);
                if let (Some(l_idx), Some(lit)) = (left_var, right_lit) {
                    if let Some(existing) = vars[l_idx].assigned {
                        if existing != lit {
                            return false;
                        }
                    } else {
                        vars[l_idx].assigned = Some(lit);
                    }
                } else if let (Some(r_idx), Some(lit)) = (right_var, left_lit) {
                    if let Some(existing) = vars[r_idx].assigned {
                        if existing != lit {
                            return false;
                        }
                    } else {
                        vars[r_idx].assigned = Some(lit);
                    }
                } else if let (Some(l_idx), Some(r_idx)) = (left_var, right_var) {
                    if l_idx != r_idx {
                        relations.push(VarRelation::Equal {
                            left: l_idx,
                            right: r_idx,
                        });
                    }
                } else if let Some(l_idx) = left_var {
                    is_defined[l_idx] = true;
                } else if let Some(r_idx) = right_var {
                    is_defined[r_idx] = true;
                }
            }
            Proposition::Equal(lhs, rhs) => {
                let record_affine_def =
                    |def_idx: usize,
                     expr: &ScalarTerm,
                     vars: &mut [ModelVar<'_>],
                     relations: &mut Vec<VarRelation>| {
                        match expr {
                            ScalarTerm::IntegerWiden { operand, .. }
                            | ScalarTerm::IntegerExactCast { operand, .. } => {
                                if let Some(src_idx) = find_atom_var(vars, operand)
                                    && src_idx != def_idx
                                {
                                    relations.push(VarRelation::Cast {
                                        def: def_idx,
                                        src: src_idx,
                                    });
                                }
                            }
                            ScalarTerm::SaturatingIntegerAdd {
                                scalar_type,
                                left,
                                right,
                            }
                            | ScalarTerm::SaturatingIntegerSubtract {
                                scalar_type,
                                left,
                                right,
                            }
                            | ScalarTerm::SaturatingIntegerMultiply {
                                scalar_type,
                                left,
                                right,
                            } => {
                                let subtract =
                                    matches!(expr, ScalarTerm::SaturatingIntegerSubtract { .. });
                                let multiply =
                                    matches!(expr, ScalarTerm::SaturatingIntegerMultiply { .. });
                                let unsigned = matches!(
                                    scalar_type.sign(),
                                    semantic_vocabulary::IntegerSign::Unsigned
                                );
                                for (source, operand, reversed) in
                                    [(left, right, false), (right, left, true)]
                                {
                                    if reversed && subtract {
                                        break;
                                    }
                                    let Some(src) = find_atom_var(vars, source) else {
                                        continue;
                                    };
                                    if src == def_idx {
                                        continue;
                                    }
                                    let literal = literal_value(operand);
                                    let nonnegative = unsigned
                                        || matches!(literal, Some(ConcreteValue::Signed(0..)))
                                        || find_atom_var(vars, operand)
                                            .is_some_and(|index| vars[index].min_signed >= 0);
                                    if !multiply && nonnegative {
                                        let (lower, upper) = if subtract {
                                            (def_idx, src)
                                        } else {
                                            (src, def_idx)
                                        };
                                        relations.push(VarRelation::Order {
                                            left: lower,
                                            right: upper,
                                            strict: false,
                                        });
                                    }
                                    let Some(constant) = literal else { continue };
                                    let source_var = vars[src];
                                    let offset = match constant {
                                        ConcreteValue::Unsigned(amount) => {
                                            let Some((_, Some((_, limit)))) =
                                                fixed_int_bounds(*scalar_type)
                                            else {
                                                continue;
                                            };
                                            let endpoint = |value: u128| {
                                                if multiply {
                                                    value.saturating_mul(amount).min(limit)
                                                } else if subtract {
                                                    value.saturating_sub(amount)
                                                } else {
                                                    value.saturating_add(amount).min(limit)
                                                }
                                            };
                                            vars[def_idx].min_unsigned = vars[def_idx]
                                                .min_unsigned
                                                .max(endpoint(source_var.min_unsigned));
                                            vars[def_idx].max_unsigned = vars[def_idx]
                                                .max_unsigned
                                                .min(endpoint(source_var.max_unsigned));
                                            if multiply {
                                                (amount == 1).then_some(0)
                                            } else if subtract {
                                                if vars[def_idx].min_unsigned > 0 {
                                                    vars[src].min_unsigned =
                                                        vars[src].min_unsigned.max(
                                                            vars[def_idx]
                                                                .min_unsigned
                                                                .saturating_add(amount),
                                                        );
                                                }
                                                (vars[src].min_unsigned >= amount)
                                                    .then(|| {
                                                        i128::try_from(amount).ok()?.checked_neg()
                                                    })
                                                    .flatten()
                                            } else {
                                                if vars[def_idx].max_unsigned < limit {
                                                    vars[src].max_unsigned =
                                                        vars[src].max_unsigned.min(
                                                            vars[def_idx]
                                                                .max_unsigned
                                                                .saturating_sub(amount),
                                                        );
                                                }
                                                (vars[src].max_unsigned
                                                    <= limit.saturating_sub(amount))
                                                .then(|| i128::try_from(amount).ok())
                                                .flatten()
                                            }
                                        }
                                        ConcreteValue::Signed(amount) => {
                                            let Some((Some((low, high)), _)) =
                                                fixed_int_bounds(*scalar_type)
                                            else {
                                                continue;
                                            };
                                            let endpoint = |value: i128| {
                                                (if multiply {
                                                    value.saturating_mul(amount)
                                                } else if subtract {
                                                    value.saturating_sub(amount)
                                                } else {
                                                    value.saturating_add(amount)
                                                })
                                                .clamp(low, high)
                                            };
                                            let first = endpoint(source_var.min_signed);
                                            let last = endpoint(source_var.max_signed);
                                            vars[def_idx].min_signed =
                                                vars[def_idx].min_signed.max(first.min(last));
                                            vars[def_idx].max_signed =
                                                vars[def_idx].max_signed.min(first.max(last));
                                            let delta = if multiply {
                                                (amount == 1).then_some(0)
                                            } else if subtract {
                                                amount.checked_neg()
                                            } else {
                                                Some(amount)
                                            };
                                            delta.filter(|offset| {
                                                source_var
                                                    .min_signed
                                                    .checked_add(*offset)
                                                    .is_some_and(|value| value >= low)
                                                    && source_var
                                                        .max_signed
                                                        .checked_add(*offset)
                                                        .is_some_and(|value| value <= high)
                                            })
                                        }
                                        ConcreteValue::Bool(_) => None,
                                    };
                                    if let Some(offset) = offset {
                                        relations.push(VarRelation::AffineOffset {
                                            def: def_idx,
                                            src,
                                            offset,
                                        });
                                    }
                                }
                            }
                            ScalarTerm::ExactIntegerAdd { left, right, .. } => {
                                let pair =
                                    find_atom_var(vars, left).zip(literal_value(right)).or_else(
                                        || find_atom_var(vars, right).zip(literal_value(left)),
                                    );
                                if let Some((src_idx, lit)) = pair {
                                    match lit {
                                        ConcreteValue::Unsigned(offset) => {
                                            let new_src_max =
                                                vars[def_idx].max_unsigned.saturating_sub(offset);
                                            vars[src_idx].max_unsigned =
                                                vars[src_idx].max_unsigned.min(new_src_max);
                                            let new_def_min =
                                                vars[src_idx].min_unsigned.saturating_add(offset);
                                            vars[def_idx].min_unsigned =
                                                vars[def_idx].min_unsigned.max(new_def_min);
                                            if src_idx != def_idx {
                                                if offset == 0 {
                                                    relations.push(VarRelation::Equal {
                                                        left: src_idx,
                                                        right: def_idx,
                                                    });
                                                } else {
                                                    relations.push(VarRelation::Order {
                                                        left: src_idx,
                                                        right: def_idx,
                                                        strict: true,
                                                    });
                                                    if let Ok(signed_off) = i128::try_from(offset) {
                                                        relations.push(VarRelation::AffineOffset {
                                                            def: def_idx,
                                                            src: src_idx,
                                                            offset: signed_off,
                                                        });
                                                    }
                                                }
                                            }
                                        }
                                        ConcreteValue::Signed(offset) => {
                                            if offset > 0 {
                                                if let Some(new_src_max) =
                                                    vars[def_idx].max_signed.checked_sub(offset)
                                                {
                                                    vars[src_idx].max_signed =
                                                        vars[src_idx].max_signed.min(new_src_max);
                                                }
                                                if let Some(new_def_min) =
                                                    vars[src_idx].min_signed.checked_add(offset)
                                                {
                                                    vars[def_idx].min_signed =
                                                        vars[def_idx].min_signed.max(new_def_min);
                                                }
                                                if src_idx != def_idx {
                                                    relations.push(VarRelation::Order {
                                                        left: src_idx,
                                                        right: def_idx,
                                                        strict: true,
                                                    });
                                                }
                                            }
                                            if src_idx != def_idx {
                                                if offset == 0 {
                                                    relations.push(VarRelation::Equal {
                                                        left: src_idx,
                                                        right: def_idx,
                                                    });
                                                } else {
                                                    relations.push(VarRelation::AffineOffset {
                                                        def: def_idx,
                                                        src: src_idx,
                                                        offset,
                                                    });
                                                }
                                            }
                                        }
                                        ConcreteValue::Bool(_) => {}
                                    }
                                }
                            }
                            ScalarTerm::ExactIntegerSubtract { left, right, .. } => {
                                if let Some((src_idx, lit)) =
                                    find_atom_var(vars, left).zip(literal_value(right))
                                {
                                    match lit {
                                        ConcreteValue::Unsigned(offset) => {
                                            let new_src_min =
                                                vars[def_idx].min_unsigned.saturating_add(offset);
                                            vars[src_idx].min_unsigned =
                                                vars[src_idx].min_unsigned.max(new_src_min);
                                            let new_def_max =
                                                vars[src_idx].max_unsigned.saturating_sub(offset);
                                            vars[def_idx].max_unsigned =
                                                vars[def_idx].max_unsigned.min(new_def_max);
                                            if src_idx != def_idx {
                                                if offset == 0 {
                                                    relations.push(VarRelation::Equal {
                                                        left: src_idx,
                                                        right: def_idx,
                                                    });
                                                } else {
                                                    relations.push(VarRelation::Order {
                                                        left: def_idx,
                                                        right: src_idx,
                                                        strict: true,
                                                    });
                                                    if let Ok(signed_off) = i128::try_from(offset)
                                                        && let Some(neg_off) =
                                                            signed_off.checked_neg()
                                                    {
                                                        relations.push(VarRelation::AffineOffset {
                                                            def: def_idx,
                                                            src: src_idx,
                                                            offset: neg_off,
                                                        });
                                                    }
                                                }
                                            }
                                        }
                                        ConcreteValue::Signed(offset) => {
                                            if offset > 0 {
                                                if let Some(new_src_min) =
                                                    vars[def_idx].min_signed.checked_add(offset)
                                                {
                                                    vars[src_idx].min_signed =
                                                        vars[src_idx].min_signed.max(new_src_min);
                                                }
                                                if src_idx != def_idx {
                                                    relations.push(VarRelation::Order {
                                                        left: def_idx,
                                                        right: src_idx,
                                                        strict: true,
                                                    });
                                                }
                                            }
                                            if src_idx != def_idx {
                                                if offset == 0 {
                                                    relations.push(VarRelation::Equal {
                                                        left: src_idx,
                                                        right: def_idx,
                                                    });
                                                } else if let Some(neg_off) = offset.checked_neg() {
                                                    relations.push(VarRelation::AffineOffset {
                                                        def: def_idx,
                                                        src: src_idx,
                                                        offset: neg_off,
                                                    });
                                                }
                                            }
                                        }
                                        ConcreteValue::Bool(_) => {}
                                    }
                                }
                            }
                            ScalarTerm::Value { .. }
                            | ScalarTerm::DeclarationApplication { .. }
                            | ScalarTerm::Application { .. }
                            | ScalarTerm::StructuralRead { .. }
                            | ScalarTerm::IeeeFloatLiteral(_)
                            | ScalarTerm::BooleanField { .. }
                            | ScalarTerm::IntegerField { .. }
                            | ScalarTerm::IeeeFloatField { .. }
                            | ScalarTerm::ViewExtent { .. }
                            | ScalarTerm::Boolean(_)
                            | ScalarTerm::BooleanNot { .. }
                            | ScalarTerm::BooleanEqual { .. }
                            | ScalarTerm::IntegerEqual { .. }
                            | ScalarTerm::IntegerLessThan { .. }
                            | ScalarTerm::IntegerLessOrEqual { .. }
                            | ScalarTerm::IntegerBitwiseAnd { .. }
                            | ScalarTerm::IntegerBitwiseNot { .. }
                            | ScalarTerm::IntegerBitwiseOr { .. }
                            | ScalarTerm::IntegerBitwiseXor { .. }
                            | ScalarTerm::WrappingIntegerShiftLeft { .. }
                            | ScalarTerm::WrappingIntegerShiftRight { .. }
                            | ScalarTerm::ExactIntegerShiftLeft { .. }
                            | ScalarTerm::ExactIntegerShiftRight { .. }
                            | ScalarTerm::ExactIntegerMultiply { .. }
                            | ScalarTerm::ExactIntegerDivide { .. }
                            | ScalarTerm::ExactIntegerRemainder { .. }
                            | ScalarTerm::WrappingIntegerDivide { .. }
                            | ScalarTerm::WrappingIntegerRemainder { .. }
                            | ScalarTerm::SaturatingIntegerDivide { .. }
                            | ScalarTerm::SaturatingIntegerRemainder { .. }
                            | ScalarTerm::Integer { .. }
                            | ScalarTerm::WrappingIntegerAdd { .. }
                            | ScalarTerm::WrappingIntegerSubtract { .. }
                            | ScalarTerm::WrappingIntegerMultiply { .. }
                            | ScalarTerm::ByteSequencePredicate { .. }
                            | ScalarTerm::WideInteger { .. }
                            | ScalarTerm::IeeeFloatBits { .. } => {}
                        }
                    };
                if let Some(left_idx) = find_atom_var(vars, lhs) {
                    if let Some(lit) = literal_value(rhs) {
                        if let Some(existing) = vars[left_idx].assigned {
                            if existing != lit {
                                return false;
                            }
                        } else {
                            vars[left_idx].assigned = Some(lit);
                        }
                    } else if let Some(right_idx) = find_atom_var(vars, rhs) {
                        if left_idx != right_idx {
                            relations.push(VarRelation::Equal {
                                left: left_idx,
                                right: right_idx,
                            });
                        }
                    } else {
                        is_defined[left_idx] = true;
                        record_affine_def(left_idx, rhs, vars, relations);
                    }
                } else if let Some(right_idx) = find_atom_var(vars, rhs) {
                    if let Some(lit) = literal_value(lhs) {
                        if let Some(existing) = vars[right_idx].assigned {
                            if existing != lit {
                                return false;
                            }
                        } else {
                            vars[right_idx].assigned = Some(lit);
                        }
                    } else {
                        is_defined[right_idx] = true;
                        record_affine_def(right_idx, lhs, vars, relations);
                    }
                }
            }
            Proposition::LessThan(lhs, rhs) => {
                if !record_order_constraint(vars, relations, lhs, rhs, true) {
                    return false;
                }
            }
            Proposition::LessOrEqual(lhs, rhs) => {
                if !record_order_constraint(vars, relations, lhs, rhs, false) {
                    return false;
                }
            }
            Proposition::IntegerMathEqual(left, right) => {
                let math_var = |term: &semantic_vocabulary::IntegerMathTerm,
                                vars: &[ModelVar<'_>]|
                 -> Option<usize> {
                    match term {
                        semantic_vocabulary::IntegerMathTerm::Embed(scalar) => {
                            find_atom_var(vars, scalar)
                        }
                        semantic_vocabulary::IntegerMathTerm::MathValue { value, .. } => {
                            find_model_var(vars, *value)
                        }
                        semantic_vocabulary::IntegerMathTerm::IntegerLiteral(_)
                        | semantic_vocabulary::IntegerMathTerm::Add(..)
                        | semantic_vocabulary::IntegerMathTerm::Subtract(..)
                        | semantic_vocabulary::IntegerMathTerm::Multiply(..)
                        | semantic_vocabulary::IntegerMathTerm::ShiftLeft { .. }
                        | semantic_vocabulary::IntegerMathTerm::Quotient(..)
                        | semantic_vocabulary::IntegerMathTerm::Remainder(..) => None,
                    }
                };
                let math_lit = |term: &semantic_vocabulary::IntegerMathTerm| -> Option<i128> {
                    match term {
                        semantic_vocabulary::IntegerMathTerm::IntegerLiteral(lit) => {
                            if lit.negative() {
                                if lit.magnitude() == (i128::MAX as u128) + 1 {
                                    Some(i128::MIN)
                                } else {
                                    Some(-i128::try_from(lit.magnitude()).ok()?)
                                }
                            } else {
                                i128::try_from(lit.magnitude()).ok()
                            }
                        }
                        semantic_vocabulary::IntegerMathTerm::Embed(scalar) => {
                            match literal_value(scalar)? {
                                ConcreteValue::Signed(v) => Some(v),
                                ConcreteValue::Unsigned(v) => i128::try_from(v).ok(),
                                ConcreteValue::Bool(_) => None,
                            }
                        }
                        semantic_vocabulary::IntegerMathTerm::MathValue { .. }
                        | semantic_vocabulary::IntegerMathTerm::Add(..)
                        | semantic_vocabulary::IntegerMathTerm::Subtract(..)
                        | semantic_vocabulary::IntegerMathTerm::Multiply(..)
                        | semantic_vocabulary::IntegerMathTerm::ShiftLeft { .. }
                        | semantic_vocabulary::IntegerMathTerm::Quotient(..)
                        | semantic_vocabulary::IntegerMathTerm::Remainder(..) => None,
                    }
                };
                let pin_math_var = |vars: &mut [ModelVar<'_>], idx: usize, lit_val: i128| -> bool {
                    if let semantic_vocabulary::ScalarType::Integer(int_ty) = vars[idx].scalar_type
                    {
                        let cv = match int_ty.sign() {
                            semantic_vocabulary::IntegerSign::Signed => {
                                ConcreteValue::Signed(lit_val)
                            }
                            semantic_vocabulary::IntegerSign::Unsigned => {
                                let Ok(u) = u128::try_from(lit_val) else {
                                    return false;
                                };
                                ConcreteValue::Unsigned(u)
                            }
                        };
                        if !tighten_var_bound(&mut vars[idx], cv, true, false)
                            || !tighten_var_bound(&mut vars[idx], cv, false, false)
                        {
                            return false;
                        }
                        if let Some(existing) = vars[idx].assigned {
                            if existing != cv {
                                return false;
                            }
                        } else {
                            vars[idx].assigned = Some(cv);
                        }
                    }
                    true
                };
                if let (
                    semantic_vocabulary::IntegerMathTerm::Embed(lhs),
                    semantic_vocabulary::IntegerMathTerm::Embed(rhs),
                ) = (left, right)
                    && !record_equality_constraint(vars, relations, lhs, rhs, true)
                {
                    return false;
                } else if let (Some(li), Some(ri)) = (math_var(left, vars), math_var(right, vars)) {
                    if li != ri {
                        if vars[li].scalar_type == vars[ri].scalar_type {
                            relations.push(VarRelation::Equal {
                                left: li,
                                right: ri,
                            });
                        } else {
                            relations.push(VarRelation::Cast { def: li, src: ri });
                        }
                    }
                } else if let (Some(idx), Some(lit_val)) = (math_var(left, vars), math_lit(right))
                    && !pin_math_var(vars, idx, lit_val)
                {
                    return false;
                } else if let (Some(idx), Some(lit_val)) = (math_var(right, vars), math_lit(left))
                    && !pin_math_var(vars, idx, lit_val)
                {
                    return false;
                }
            }
            Proposition::IntegerMathLessThan(left, right)
            | Proposition::IntegerMathLessOrEqual(left, right) => {
                let strict = matches!(prop, Proposition::IntegerMathLessThan(..));
                let math_var = |term: &semantic_vocabulary::IntegerMathTerm,
                                vars: &[ModelVar<'_>]|
                 -> Option<usize> {
                    match term {
                        semantic_vocabulary::IntegerMathTerm::Embed(scalar) => {
                            find_atom_var(vars, scalar)
                        }
                        semantic_vocabulary::IntegerMathTerm::MathValue { value, .. } => {
                            find_model_var(vars, *value)
                        }
                        semantic_vocabulary::IntegerMathTerm::IntegerLiteral(_)
                        | semantic_vocabulary::IntegerMathTerm::Add(..)
                        | semantic_vocabulary::IntegerMathTerm::Subtract(..)
                        | semantic_vocabulary::IntegerMathTerm::Multiply(..)
                        | semantic_vocabulary::IntegerMathTerm::ShiftLeft { .. }
                        | semantic_vocabulary::IntegerMathTerm::Quotient(..)
                        | semantic_vocabulary::IntegerMathTerm::Remainder(..) => None,
                    }
                };
                let math_lit = |term: &semantic_vocabulary::IntegerMathTerm| -> Option<i128> {
                    match term {
                        semantic_vocabulary::IntegerMathTerm::IntegerLiteral(lit) => {
                            if lit.negative() {
                                if lit.magnitude() == (i128::MAX as u128) + 1 {
                                    Some(i128::MIN)
                                } else {
                                    Some(-i128::try_from(lit.magnitude()).ok()?)
                                }
                            } else {
                                i128::try_from(lit.magnitude()).ok()
                            }
                        }
                        semantic_vocabulary::IntegerMathTerm::Embed(scalar) => {
                            match literal_value(scalar)? {
                                ConcreteValue::Signed(v) => Some(v),
                                ConcreteValue::Unsigned(v) => i128::try_from(v).ok(),
                                ConcreteValue::Bool(_) => None,
                            }
                        }
                        semantic_vocabulary::IntegerMathTerm::MathValue { .. }
                        | semantic_vocabulary::IntegerMathTerm::Add(..)
                        | semantic_vocabulary::IntegerMathTerm::Subtract(..)
                        | semantic_vocabulary::IntegerMathTerm::Multiply(..)
                        | semantic_vocabulary::IntegerMathTerm::ShiftLeft { .. }
                        | semantic_vocabulary::IntegerMathTerm::Quotient(..)
                        | semantic_vocabulary::IntegerMathTerm::Remainder(..) => None,
                    }
                };
                if let (
                    semantic_vocabulary::IntegerMathTerm::Embed(lhs),
                    semantic_vocabulary::IntegerMathTerm::Embed(rhs),
                ) = (left, right)
                {
                    if !record_order_constraint(vars, relations, lhs, rhs, strict) {
                        return false;
                    }
                } else if let (Some(li), Some(ri)) = (math_var(left, vars), math_var(right, vars)) {
                    if li == ri {
                        if strict {
                            return false;
                        }
                    } else if vars[li].scalar_type == vars[ri].scalar_type {
                        relations.push(VarRelation::Order {
                            left: li,
                            right: ri,
                            strict,
                        });
                    }
                } else if let (Some(li), Some(lit_val)) = (math_var(left, vars), math_lit(right)) {
                    if let semantic_vocabulary::ScalarType::Integer(int_ty) = vars[li].scalar_type {
                        match int_ty.sign() {
                            semantic_vocabulary::IntegerSign::Signed => {
                                if !tighten_var_bound(
                                    &mut vars[li],
                                    ConcreteValue::Signed(lit_val),
                                    true,
                                    strict,
                                ) {
                                    return false;
                                }
                            }
                            semantic_vocabulary::IntegerSign::Unsigned => {
                                if lit_val < 0 {
                                    return false;
                                }
                                if !tighten_var_bound(
                                    &mut vars[li],
                                    ConcreteValue::Unsigned(lit_val as u128),
                                    true,
                                    strict,
                                ) {
                                    return false;
                                }
                            }
                        }
                    }
                } else if let (Some(lit_val), Some(ri)) = (math_lit(left), math_var(right, vars)) {
                    if let semantic_vocabulary::ScalarType::Integer(int_ty) = vars[ri].scalar_type {
                        match int_ty.sign() {
                            semantic_vocabulary::IntegerSign::Signed => {
                                if !tighten_var_bound(
                                    &mut vars[ri],
                                    ConcreteValue::Signed(lit_val),
                                    false,
                                    strict,
                                ) {
                                    return false;
                                }
                            }
                            semantic_vocabulary::IntegerSign::Unsigned => {
                                if lit_val >= 0
                                    && !tighten_var_bound(
                                        &mut vars[ri],
                                        ConcreteValue::Unsigned(lit_val as u128),
                                        false,
                                        strict,
                                    )
                                {
                                    return false;
                                }
                            }
                        }
                    }
                } else if let semantic_vocabulary::IntegerMathTerm::Add(a, b) = left
                    && let Some(ri) = math_var(right, vars)
                {
                    if let Some(li) = math_var(a, vars)
                        && let semantic_vocabulary::IntegerMathTerm::IntegerLiteral(lit) =
                            b.as_ref()
                        && !lit.negative()
                        && li != ri
                        && vars[li].scalar_type == vars[ri].scalar_type
                    {
                        relations.push(VarRelation::Order {
                            left: li,
                            right: ri,
                            strict: strict || lit.magnitude() > 0,
                        });
                    } else if let Some(li) = math_var(b, vars)
                        && let semantic_vocabulary::IntegerMathTerm::IntegerLiteral(lit) =
                            a.as_ref()
                        && !lit.negative()
                        && li != ri
                        && vars[li].scalar_type == vars[ri].scalar_type
                    {
                        relations.push(VarRelation::Order {
                            left: li,
                            right: ri,
                            strict: strict || lit.magnitude() > 0,
                        });
                    }
                }
            }
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::ScalarIeeeFloatComparison { .. }
            | Proposition::Conjunction(_)
            | Proposition::Disjunction(_)
            | Proposition::Implication { .. }
            | Proposition::ContentConservation(_)
            | Proposition::FloatIntegerConversion(_)
            | Proposition::IeeeFloatIntegerExact { .. }
            | Proposition::IntegerIeeeFloatExact { .. }
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. }
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => {}
        }
        true
    };
    for &prop in &flat_conjuncts {
        if let Proposition::Disjunction(branches) = prop {
            if branches.is_empty() {
                return None;
            }
            let mut flat_arms: Vec<&Proposition> = Vec::with_capacity(branches.len());
            let mut arm_stack: Vec<&Proposition> = branches.iter().rev().collect();
            while let Some(arm) = arm_stack.pop() {
                if let Proposition::Disjunction(nested) = arm {
                    for part in nested.iter().rev() {
                        arm_stack.push(part);
                    }
                } else {
                    flat_arms.push(arm);
                }
            }
            if flat_arms.is_empty() {
                return None;
            }
            disjunctions.push(flat_arms);
            continue;
        }
        if let Proposition::Implication {
            premise,
            conclusion,
        } = prop
        {
            implications.push((premise.as_ref(), conclusion.as_ref()));
            continue;
        }
        if !apply_prop_constraints(
            prop,
            &mut vars,
            &mut case_vars,
            &mut relations,
            &mut is_defined,
        ) {
            return None;
        }
    }
    // Extract implied relational constraints from pinned boolean definitions
    // (e.g., `cond == true` with `cond == (i < len)` -> `i < len`).
    let extract_boolean_constraints = |conjuncts: &[&Proposition],
                                       vars: &mut [ModelVar<'_>],
                                       relations: &mut Vec<VarRelation>|
     -> bool {
        for _ in 0..3 {
            let mut pinned_new = false;
            for &prop in conjuncts {
                let Proposition::Equal(lhs, rhs) = prop else {
                    continue;
                };
                let Some((def_idx, expr)) = find_atom_var(vars, lhs)
                    .map(|idx| (idx, rhs))
                    .or_else(|| find_atom_var(vars, rhs).map(|idx| (idx, lhs)))
                else {
                    continue;
                };
                let Some(ConcreteValue::Bool(expected)) = vars[def_idx].assigned else {
                    continue;
                };
                let (inner, effective) = unwrap_boolean_term(expr, expected);
                match inner {
                    ScalarTerm::Value { .. } | ScalarTerm::BooleanField { .. } => {
                        if let Some(inner_idx) = find_atom_var(vars, inner) {
                            let val = ConcreteValue::Bool(effective);
                            if let Some(existing) = vars[inner_idx].assigned {
                                if existing != val {
                                    return false;
                                }
                            } else {
                                vars[inner_idx].assigned = Some(val);
                                pinned_new = true;
                            }
                        }
                    }
                    ScalarTerm::IntegerLessThan { left, right, .. } => {
                        let ok = if effective {
                            record_order_constraint(vars, relations, left, right, true)
                        } else {
                            record_order_constraint(vars, relations, right, left, false)
                        };
                        if !ok {
                            return false;
                        }
                    }
                    ScalarTerm::IntegerLessOrEqual { left, right, .. } => {
                        let ok = if effective {
                            record_order_constraint(vars, relations, left, right, false)
                        } else {
                            record_order_constraint(vars, relations, right, left, true)
                        };
                        if !ok {
                            return false;
                        }
                    }
                    ScalarTerm::IntegerEqual { left, right, .. }
                    | ScalarTerm::BooleanEqual { left, right } => {
                        if !record_equality_constraint(vars, relations, left, right, effective) {
                            return false;
                        }
                    }
                    ScalarTerm::DeclarationApplication { .. }
                    | ScalarTerm::Application { .. }
                    | ScalarTerm::StructuralRead { .. }
                    | ScalarTerm::IeeeFloatLiteral(_)
                    | ScalarTerm::IntegerField { .. }
                    | ScalarTerm::IeeeFloatField { .. }
                    | ScalarTerm::ViewExtent { .. }
                    | ScalarTerm::Boolean(_)
                    | ScalarTerm::BooleanNot { .. }
                    | ScalarTerm::IntegerBitwiseAnd { .. }
                    | ScalarTerm::IntegerBitwiseNot { .. }
                    | ScalarTerm::IntegerWiden { .. }
                    | ScalarTerm::IntegerExactCast { .. }
                    | ScalarTerm::IntegerBitwiseOr { .. }
                    | ScalarTerm::IntegerBitwiseXor { .. }
                    | ScalarTerm::WrappingIntegerShiftLeft { .. }
                    | ScalarTerm::WrappingIntegerShiftRight { .. }
                    | ScalarTerm::ExactIntegerShiftLeft { .. }
                    | ScalarTerm::ExactIntegerShiftRight { .. }
                    | ScalarTerm::ExactIntegerAdd { .. }
                    | ScalarTerm::ExactIntegerSubtract { .. }
                    | ScalarTerm::ExactIntegerMultiply { .. }
                    | ScalarTerm::ExactIntegerDivide { .. }
                    | ScalarTerm::ExactIntegerRemainder { .. }
                    | ScalarTerm::WrappingIntegerDivide { .. }
                    | ScalarTerm::WrappingIntegerRemainder { .. }
                    | ScalarTerm::SaturatingIntegerDivide { .. }
                    | ScalarTerm::SaturatingIntegerRemainder { .. }
                    | ScalarTerm::Integer { .. }
                    | ScalarTerm::WrappingIntegerAdd { .. }
                    | ScalarTerm::SaturatingIntegerAdd { .. }
                    | ScalarTerm::WrappingIntegerSubtract { .. }
                    | ScalarTerm::SaturatingIntegerSubtract { .. }
                    | ScalarTerm::WrappingIntegerMultiply { .. }
                    | ScalarTerm::SaturatingIntegerMultiply { .. }
                    | ScalarTerm::ByteSequencePredicate { .. }
                    | ScalarTerm::WideInteger { .. }
                    | ScalarTerm::IeeeFloatBits { .. } => {}
                }
            }
            if !pinned_new {
                break;
            }
        }
        true
    };
    if !extract_boolean_constraints(&flat_conjuncts, &mut vars, &mut relations) {
        return None;
    }
    let propagate_bounds = |vars: &mut [ModelVar<'_>], relations: &[VarRelation]| -> bool {
        for _ in 0..8 {
            let mut changed = false;
            for &rel in relations {
                match rel {
                    VarRelation::Equal { left, right } => {
                        if let Some(val) = vars[left].assigned {
                            if let Some(other) = vars[right].assigned {
                                if other != val {
                                    return false;
                                }
                            } else {
                                vars[right].assigned = Some(val);
                                changed = true;
                            }
                        } else if let Some(val) = vars[right].assigned {
                            vars[left].assigned = Some(val);
                            changed = true;
                        }
                        if matches!(
                            vars[left].scalar_type,
                            semantic_vocabulary::ScalarType::Integer(_)
                        ) && vars[left].scalar_type == vars[right].scalar_type
                        {
                            let lo_s = vars[left].min_signed.max(vars[right].min_signed);
                            let hi_s = vars[left].max_signed.min(vars[right].max_signed);
                            let lo_u = vars[left].min_unsigned.max(vars[right].min_unsigned);
                            let hi_u = vars[left].max_unsigned.min(vars[right].max_unsigned);
                            if lo_s > hi_s || lo_u > hi_u {
                                return false;
                            }
                            if vars[left].min_signed != lo_s
                                || vars[left].max_signed != hi_s
                                || vars[right].min_signed != lo_s
                                || vars[right].max_signed != hi_s
                                || vars[left].min_unsigned != lo_u
                                || vars[left].max_unsigned != hi_u
                                || vars[right].min_unsigned != lo_u
                                || vars[right].max_unsigned != hi_u
                            {
                                vars[left].min_signed = lo_s;
                                vars[left].max_signed = hi_s;
                                vars[right].min_signed = lo_s;
                                vars[right].max_signed = hi_s;
                                vars[left].min_unsigned = lo_u;
                                vars[left].max_unsigned = hi_u;
                                vars[right].min_unsigned = lo_u;
                                vars[right].max_unsigned = hi_u;
                                changed = true;
                            }
                        }
                    }
                    VarRelation::Order {
                        left,
                        right,
                        strict,
                    } => {
                        if let semantic_vocabulary::ScalarType::Integer(int_ty) =
                            vars[left].scalar_type
                            && vars[left].scalar_type == vars[right].scalar_type
                        {
                            match int_ty.sign() {
                                semantic_vocabulary::IntegerSign::Signed => {
                                    let l_min = match vars[left].assigned {
                                        Some(ConcreteValue::Signed(v)) => v,
                                        _ => vars[left].min_signed,
                                    };
                                    let r_max = match vars[right].assigned {
                                        Some(ConcreteValue::Signed(v)) => v,
                                        _ => vars[right].max_signed,
                                    };
                                    let new_r_min = if strict {
                                        let Some(v) = l_min.checked_add(1) else {
                                            return false;
                                        };
                                        vars[right].min_signed.max(v)
                                    } else {
                                        vars[right].min_signed.max(l_min)
                                    };
                                    let new_l_max = if strict {
                                        let Some(v) = r_max.checked_sub(1) else {
                                            return false;
                                        };
                                        vars[left].max_signed.min(v)
                                    } else {
                                        vars[left].max_signed.min(r_max)
                                    };
                                    if new_r_min > vars[right].max_signed
                                        || vars[left].min_signed > new_l_max
                                    {
                                        return false;
                                    }
                                    if new_r_min != vars[right].min_signed {
                                        vars[right].min_signed = new_r_min;
                                        changed = true;
                                    }
                                    if new_l_max != vars[left].max_signed {
                                        vars[left].max_signed = new_l_max;
                                        changed = true;
                                    }
                                }
                                semantic_vocabulary::IntegerSign::Unsigned => {
                                    let l_min = match vars[left].assigned {
                                        Some(ConcreteValue::Unsigned(v)) => v,
                                        _ => vars[left].min_unsigned,
                                    };
                                    let r_max = match vars[right].assigned {
                                        Some(ConcreteValue::Unsigned(v)) => v,
                                        _ => vars[right].max_unsigned,
                                    };
                                    let new_r_min = if strict {
                                        let Some(v) = l_min.checked_add(1) else {
                                            return false;
                                        };
                                        vars[right].min_unsigned.max(v)
                                    } else {
                                        vars[right].min_unsigned.max(l_min)
                                    };
                                    let new_l_max = if strict {
                                        let Some(v) = r_max.checked_sub(1) else {
                                            return false;
                                        };
                                        vars[left].max_unsigned.min(v)
                                    } else {
                                        vars[left].max_unsigned.min(r_max)
                                    };
                                    if new_r_min > vars[right].max_unsigned
                                        || vars[left].min_unsigned > new_l_max
                                    {
                                        return false;
                                    }
                                    if new_r_min != vars[right].min_unsigned {
                                        vars[right].min_unsigned = new_r_min;
                                        changed = true;
                                    }
                                    if new_l_max != vars[left].max_unsigned {
                                        vars[left].max_unsigned = new_l_max;
                                        changed = true;
                                    }
                                }
                            }
                        }
                    }
                    VarRelation::AffineOffset { def, src, offset } => {
                        if let semantic_vocabulary::ScalarType::Integer(int_ty) =
                            vars[def].scalar_type
                            && vars[def].scalar_type == vars[src].scalar_type
                        {
                            match int_ty.sign() {
                                semantic_vocabulary::IntegerSign::Signed => {
                                    let (s_min, s_max) = match vars[src].assigned {
                                        Some(ConcreteValue::Signed(v)) => (v, v),
                                        _ => (vars[src].min_signed, vars[src].max_signed),
                                    };
                                    let (d_min, d_max) = match vars[def].assigned {
                                        Some(ConcreteValue::Signed(v)) => (v, v),
                                        _ => (vars[def].min_signed, vars[def].max_signed),
                                    };
                                    let new_d_min = match s_min.checked_add(offset) {
                                        Some(v) => vars[def].min_signed.max(v),
                                        None if offset > 0 => return false,
                                        None => vars[def].min_signed,
                                    };
                                    let new_d_max = match s_max.checked_add(offset) {
                                        Some(v) => vars[def].max_signed.min(v),
                                        None if offset < 0 => return false,
                                        None => vars[def].max_signed,
                                    };
                                    let new_s_min = match d_min.checked_sub(offset) {
                                        Some(v) => vars[src].min_signed.max(v),
                                        None if offset < 0 => return false,
                                        None => vars[src].min_signed,
                                    };
                                    let new_s_max = match d_max.checked_sub(offset) {
                                        Some(v) => vars[src].max_signed.min(v),
                                        None if offset > 0 => return false,
                                        None => vars[src].max_signed,
                                    };
                                    if new_d_min > new_d_max || new_s_min > new_s_max {
                                        return false;
                                    }
                                    if vars[def].min_signed != new_d_min
                                        || vars[def].max_signed != new_d_max
                                    {
                                        vars[def].min_signed = new_d_min;
                                        vars[def].max_signed = new_d_max;
                                        changed = true;
                                    }
                                    if vars[src].min_signed != new_s_min
                                        || vars[src].max_signed != new_s_max
                                    {
                                        vars[src].min_signed = new_s_min;
                                        vars[src].max_signed = new_s_max;
                                        changed = true;
                                    }
                                    if let Some(ConcreteValue::Signed(v)) = vars[src].assigned {
                                        let Some(expected) = v.checked_add(offset) else {
                                            return false;
                                        };
                                        if expected < vars[def].min_signed
                                            || expected > vars[def].max_signed
                                        {
                                            return false;
                                        }
                                        if let Some(other) = vars[def].assigned {
                                            if other != ConcreteValue::Signed(expected) {
                                                return false;
                                            }
                                        } else {
                                            vars[def].assigned =
                                                Some(ConcreteValue::Signed(expected));
                                            changed = true;
                                        }
                                    } else if let Some(ConcreteValue::Signed(v)) =
                                        vars[def].assigned
                                    {
                                        let Some(expected) = v.checked_sub(offset) else {
                                            return false;
                                        };
                                        if expected < vars[src].min_signed
                                            || expected > vars[src].max_signed
                                        {
                                            return false;
                                        }
                                        vars[src].assigned = Some(ConcreteValue::Signed(expected));
                                        changed = true;
                                    }
                                }
                                semantic_vocabulary::IntegerSign::Unsigned => {
                                    let (s_min, s_max) = match vars[src].assigned {
                                        Some(ConcreteValue::Unsigned(v)) => (v, v),
                                        _ => (vars[src].min_unsigned, vars[src].max_unsigned),
                                    };
                                    let (d_min, d_max) = match vars[def].assigned {
                                        Some(ConcreteValue::Unsigned(v)) => (v, v),
                                        _ => (vars[def].min_unsigned, vars[def].max_unsigned),
                                    };
                                    let (new_d_min, new_d_max, new_s_min, new_s_max) =
                                        if offset >= 0 {
                                            let u = offset as u128;
                                            let Some(dm) = s_min.checked_add(u) else {
                                                return false;
                                            };
                                            let Some(sx) = d_max.checked_sub(u) else {
                                                return false;
                                            };
                                            (
                                                vars[def].min_unsigned.max(dm),
                                                vars[def].max_unsigned.min(s_max.saturating_add(u)),
                                                vars[src].min_unsigned.max(d_min.saturating_sub(u)),
                                                vars[src].max_unsigned.min(sx),
                                            )
                                        } else {
                                            let u = offset.unsigned_abs();
                                            let Some(sm) = d_min.checked_add(u) else {
                                                return false;
                                            };
                                            let Some(dx) = s_max.checked_sub(u) else {
                                                return false;
                                            };
                                            (
                                                vars[def].min_unsigned.max(s_min.saturating_sub(u)),
                                                vars[def].max_unsigned.min(dx),
                                                vars[src].min_unsigned.max(sm),
                                                vars[src].max_unsigned.min(d_max.saturating_add(u)),
                                            )
                                        };
                                    if new_d_min > new_d_max || new_s_min > new_s_max {
                                        return false;
                                    }
                                    if vars[def].min_unsigned != new_d_min
                                        || vars[def].max_unsigned != new_d_max
                                    {
                                        vars[def].min_unsigned = new_d_min;
                                        vars[def].max_unsigned = new_d_max;
                                        changed = true;
                                    }
                                    if vars[src].min_unsigned != new_s_min
                                        || vars[src].max_unsigned != new_s_max
                                    {
                                        vars[src].min_unsigned = new_s_min;
                                        vars[src].max_unsigned = new_s_max;
                                        changed = true;
                                    }
                                    if let Some(ConcreteValue::Unsigned(v)) = vars[src].assigned {
                                        let expected = if offset >= 0 {
                                            v.checked_add(offset as u128)
                                        } else {
                                            v.checked_sub(offset.unsigned_abs())
                                        };
                                        let Some(expected) = expected else {
                                            return false;
                                        };
                                        if expected < vars[def].min_unsigned
                                            || expected > vars[def].max_unsigned
                                        {
                                            return false;
                                        }
                                        if let Some(other) = vars[def].assigned {
                                            if other != ConcreteValue::Unsigned(expected) {
                                                return false;
                                            }
                                        } else {
                                            vars[def].assigned =
                                                Some(ConcreteValue::Unsigned(expected));
                                            changed = true;
                                        }
                                    } else if let Some(ConcreteValue::Unsigned(v)) =
                                        vars[def].assigned
                                    {
                                        let expected = if offset >= 0 {
                                            v.checked_sub(offset as u128)
                                        } else {
                                            v.checked_add(offset.unsigned_abs())
                                        };
                                        let Some(expected) = expected else {
                                            return false;
                                        };
                                        if expected < vars[src].min_unsigned
                                            || expected > vars[src].max_unsigned
                                        {
                                            return false;
                                        }
                                        vars[src].assigned =
                                            Some(ConcreteValue::Unsigned(expected));
                                        changed = true;
                                    }
                                }
                            }
                        }
                    }
                    VarRelation::Cast { def, src } => {
                        let var_bounds_i128 = |var: &ModelVar<'_>| -> Option<(i128, i128)> {
                            let semantic_vocabulary::ScalarType::Integer(int_ty) = var.scalar_type
                            else {
                                return None;
                            };
                            match int_ty.sign() {
                                semantic_vocabulary::IntegerSign::Signed => match var.assigned {
                                    Some(ConcreteValue::Signed(v)) => Some((v, v)),
                                    _ => Some((var.min_signed, var.max_signed)),
                                },
                                semantic_vocabulary::IntegerSign::Unsigned => match var.assigned {
                                    Some(ConcreteValue::Unsigned(v)) => {
                                        let v = i128::try_from(v).ok()?;
                                        Some((v, v))
                                    }
                                    _ => Some((
                                        i128::try_from(var.min_unsigned).ok()?,
                                        i128::try_from(var.max_unsigned).unwrap_or(i128::MAX),
                                    )),
                                },
                            }
                        };
                        if let (Some((d_lo, d_hi)), Some((s_lo, s_hi))) =
                            (var_bounds_i128(&vars[def]), var_bounds_i128(&vars[src]))
                        {
                            let lo = d_lo.max(s_lo);
                            let hi = d_hi.min(s_hi);
                            if lo > hi {
                                return false;
                            }
                            for idx in [def, src] {
                                if let semantic_vocabulary::ScalarType::Integer(int_ty) =
                                    vars[idx].scalar_type
                                {
                                    match int_ty.sign() {
                                        semantic_vocabulary::IntegerSign::Signed => {
                                            let nlo = vars[idx].min_signed.max(lo);
                                            let nhi = vars[idx].max_signed.min(hi);
                                            if nlo > nhi {
                                                return false;
                                            }
                                            if vars[idx].min_signed != nlo
                                                || vars[idx].max_signed != nhi
                                            {
                                                vars[idx].min_signed = nlo;
                                                vars[idx].max_signed = nhi;
                                                changed = true;
                                            }
                                        }
                                        semantic_vocabulary::IntegerSign::Unsigned => {
                                            if hi < 0 {
                                                return false;
                                            }
                                            let nlo = vars[idx].min_unsigned.max(lo.max(0) as u128);
                                            let nhi = vars[idx].max_unsigned.min(hi as u128);
                                            if nlo > nhi {
                                                return false;
                                            }
                                            if vars[idx].min_unsigned != nlo
                                                || vars[idx].max_unsigned != nhi
                                            {
                                                vars[idx].min_unsigned = nlo;
                                                vars[idx].max_unsigned = nhi;
                                                changed = true;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    VarRelation::NotEqual { .. } | VarRelation::NotLiteral { .. } => {}
                }
            }
            if !changed {
                break;
            }
        }
        true
    };
    if !propagate_bounds(&mut vars, &relations) {
        return None;
    }
    let cast_concrete = |val: ConcreteValue,
                         target_type: semantic_vocabulary::ScalarType|
     -> Option<ConcreteValue> {
        let semantic_vocabulary::ScalarType::Integer(int_ty) = target_type else {
            return None;
        };
        let converted = match (int_ty.sign(), val) {
            (semantic_vocabulary::IntegerSign::Signed, ConcreteValue::Signed(v)) => (
                semantic_vocabulary::IntegerValue::Signed(v),
                ConcreteValue::Signed(v),
            ),
            (semantic_vocabulary::IntegerSign::Signed, ConcreteValue::Unsigned(v)) => {
                let s = i128::try_from(v).ok()?;
                (
                    semantic_vocabulary::IntegerValue::Signed(s),
                    ConcreteValue::Signed(s),
                )
            }
            (semantic_vocabulary::IntegerSign::Unsigned, ConcreteValue::Unsigned(v)) => (
                semantic_vocabulary::IntegerValue::Unsigned(v),
                ConcreteValue::Unsigned(v),
            ),
            (semantic_vocabulary::IntegerSign::Unsigned, ConcreteValue::Signed(v)) => {
                let u = u128::try_from(v).ok()?;
                (
                    semantic_vocabulary::IntegerValue::Unsigned(u),
                    ConcreteValue::Unsigned(u),
                )
            }
            (_, ConcreteValue::Bool(_)) => return None,
        };
        int_ty.admits(converted.0).then_some(converted.1)
    };
    let propagate_definitions = |candidate: &mut [ModelVar<'_>],
                                 conjuncts: &[&Proposition],
                                 rels: &[VarRelation]| {
        for _ in 0..8 {
            let mut changed = false;
            for &rel in rels {
                match rel {
                    VarRelation::Equal { left, right } => {
                        if let Some(val) = candidate[left].assigned {
                            if candidate[right].assigned.is_none() {
                                candidate[right].assigned = Some(val);
                                changed = true;
                            }
                        } else if let Some(val) = candidate[right].assigned {
                            candidate[left].assigned = Some(val);
                            changed = true;
                        }
                    }
                    VarRelation::Cast { def, src } => {
                        if let Some(val) = candidate[src].assigned {
                            if candidate[def].assigned.is_none()
                                && let Some(casted) = cast_concrete(val, candidate[def].scalar_type)
                            {
                                candidate[def].assigned = Some(casted);
                                changed = true;
                            }
                        } else if let Some(val) = candidate[def].assigned
                            && let Some(casted) = cast_concrete(val, candidate[src].scalar_type)
                        {
                            candidate[src].assigned = Some(casted);
                            changed = true;
                        }
                    }
                    VarRelation::AffineOffset { def, src, offset } => {
                        if let Some(val) = candidate[src].assigned {
                            if candidate[def].assigned.is_none() {
                                let derived = match val {
                                    ConcreteValue::Signed(v) => {
                                        v.checked_add(offset).map(ConcreteValue::Signed)
                                    }
                                    ConcreteValue::Unsigned(v) => {
                                        if offset >= 0 {
                                            v.checked_add(offset as u128)
                                                .map(ConcreteValue::Unsigned)
                                        } else {
                                            v.checked_sub(offset.unsigned_abs())
                                                .map(ConcreteValue::Unsigned)
                                        }
                                    }
                                    ConcreteValue::Bool(_) => None,
                                };
                                if let Some(derived) = derived {
                                    candidate[def].assigned = Some(derived);
                                    changed = true;
                                }
                            }
                        } else if let Some(val) = candidate[def].assigned {
                            let derived = match val {
                                ConcreteValue::Signed(v) => {
                                    v.checked_sub(offset).map(ConcreteValue::Signed)
                                }
                                ConcreteValue::Unsigned(v) => {
                                    if offset >= 0 {
                                        v.checked_sub(offset as u128).map(ConcreteValue::Unsigned)
                                    } else {
                                        v.checked_add(offset.unsigned_abs())
                                            .map(ConcreteValue::Unsigned)
                                    }
                                }
                                ConcreteValue::Bool(_) => None,
                            };
                            if let Some(derived) = derived {
                                candidate[src].assigned = Some(derived);
                                changed = true;
                            }
                        }
                    }
                    VarRelation::Order { .. }
                    | VarRelation::NotEqual { .. }
                    | VarRelation::NotLiteral { .. } => {}
                }
            }
            for &prop in conjuncts {
                match prop {
                    Proposition::Equal(lhs, rhs) => {
                        if let Some(idx) = find_atom_var(candidate, lhs)
                            && candidate[idx].assigned.is_none()
                            && let Some(val) = eval_scalar_term(rhs, candidate)
                        {
                            candidate[idx].assigned = Some(val);
                            changed = true;
                        } else if let Some(idx) = find_atom_var(candidate, rhs)
                            && candidate[idx].assigned.is_none()
                            && let Some(val) = eval_scalar_term(lhs, candidate)
                        {
                            candidate[idx].assigned = Some(val);
                            changed = true;
                        }
                    }
                    Proposition::DeclarationIdentity(identity) => {
                        let left_index = identity.left as usize;
                        let right_index = identity.right as usize;
                        if let Some(idx) = find_clause_atom_var(candidate, identity, left_index)
                            && candidate[idx].assigned.is_none()
                            && let Some(val) = eval_clause_value(identity, right_index, candidate)
                        {
                            candidate[idx].assigned = Some(val);
                            changed = true;
                        } else if let Some(idx) =
                            find_clause_atom_var(candidate, identity, right_index)
                            && candidate[idx].assigned.is_none()
                            && let Some(val) = eval_clause_value(identity, left_index, candidate)
                        {
                            candidate[idx].assigned = Some(val);
                            changed = true;
                        }
                    }
                    Proposition::Truth
                    | Proposition::Falsehood
                    | Proposition::Atom(_)
                    | Proposition::CpuSupports(_)
                    | Proposition::LessThan(..)
                    | Proposition::LessOrEqual(..)
                    | Proposition::IntegerMathEqual(..)
                    | Proposition::IntegerMathLessThan(..)
                    | Proposition::IntegerMathLessOrEqual(..)
                    | Proposition::IeeeFloatComparison { .. }
                    | Proposition::ScalarIeeeFloatComparison { .. }
                    | Proposition::StructuralCaseMembership { .. }
                    | Proposition::Conjunction(_)
                    | Proposition::Disjunction(_)
                    | Proposition::Implication { .. }
                    | Proposition::ContentConservation(_)
                    | Proposition::FloatIntegerConversion(_)
                    | Proposition::IeeeFloatIntegerExact { .. }
                    | Proposition::IntegerIeeeFloatExact { .. }
                    | Proposition::IsMere(_)
                    | Proposition::Squash(_)
                    | Proposition::Boxed(_)
                    | Proposition::Universal { .. }
                    | Proposition::PortWritten { .. }
                    | Proposition::ModelSpecificWritten { .. } => {}
                }
            }
            if !changed {
                break;
            }
        }
    };
    let assign_neighbor_aware = |candidate: &mut [ModelVar<'_>],
                                 rels: &[VarRelation],
                                 idx: usize,
                                 seed: u8|
     -> bool {
        let scalar_type = candidate[idx].scalar_type;
        // Check if an equality, cast, or affine neighbor is already assigned.
        for &rel in rels {
            match rel {
                VarRelation::Equal { left, right } => {
                    if left == idx
                        && let Some(val) = candidate[right].assigned
                    {
                        candidate[idx].assigned = Some(val);
                        return true;
                    }
                    if right == idx
                        && let Some(val) = candidate[left].assigned
                    {
                        candidate[idx].assigned = Some(val);
                        return true;
                    }
                }
                VarRelation::Cast { def, src } => {
                    if def == idx
                        && let Some(val) = candidate[src].assigned
                        && let Some(casted) = cast_concrete(val, scalar_type)
                    {
                        candidate[idx].assigned = Some(casted);
                        return true;
                    }
                    if src == idx
                        && let Some(val) = candidate[def].assigned
                        && let Some(casted) = cast_concrete(val, scalar_type)
                    {
                        candidate[idx].assigned = Some(casted);
                        return true;
                    }
                }
                VarRelation::AffineOffset { def, src, offset } => {
                    if def == idx
                        && let Some(val) = candidate[src].assigned
                    {
                        let derived = match val {
                            ConcreteValue::Signed(v) => v
                                .checked_add(offset)
                                .filter(|&r| {
                                    r >= candidate[idx].min_signed && r <= candidate[idx].max_signed
                                })
                                .map(ConcreteValue::Signed),
                            ConcreteValue::Unsigned(v) => (if offset >= 0 {
                                v.checked_add(offset as u128)
                            } else {
                                v.checked_sub(offset.unsigned_abs())
                            })
                            .filter(|&r| {
                                r >= candidate[idx].min_unsigned && r <= candidate[idx].max_unsigned
                            })
                            .map(ConcreteValue::Unsigned),
                            ConcreteValue::Bool(_) => None,
                        };
                        if let Some(derived) = derived {
                            candidate[idx].assigned = Some(derived);
                            return true;
                        }
                    } else if src == idx
                        && let Some(val) = candidate[def].assigned
                    {
                        let derived = match val {
                            ConcreteValue::Signed(v) => v
                                .checked_sub(offset)
                                .filter(|&r| {
                                    r >= candidate[idx].min_signed && r <= candidate[idx].max_signed
                                })
                                .map(ConcreteValue::Signed),
                            ConcreteValue::Unsigned(v) => (if offset >= 0 {
                                v.checked_sub(offset as u128)
                            } else {
                                v.checked_add(offset.unsigned_abs())
                            })
                            .filter(|&r| {
                                r >= candidate[idx].min_unsigned && r <= candidate[idx].max_unsigned
                            })
                            .map(ConcreteValue::Unsigned),
                            ConcreteValue::Bool(_) => None,
                        };
                        if let Some(derived) = derived {
                            candidate[idx].assigned = Some(derived);
                            return true;
                        }
                    }
                }
                VarRelation::Order { .. }
                | VarRelation::NotEqual { .. }
                | VarRelation::NotLiteral { .. } => {}
            }
        }
        match scalar_type {
            semantic_vocabulary::ScalarType::BooleanBits(_) => {
                let mut preferred = seed & 1 != 0;
                for &rel in rels {
                    match rel {
                        VarRelation::NotLiteral {
                            var,
                            literal: ConcreteValue::Bool(b),
                        } if var == idx => {
                            preferred = !b;
                        }
                        VarRelation::NotEqual { left, right } if left == idx => {
                            if let Some(ConcreteValue::Bool(b)) = candidate[right].assigned {
                                preferred = !b;
                            }
                        }
                        VarRelation::NotEqual { left, right } if right == idx => {
                            if let Some(ConcreteValue::Bool(b)) = candidate[left].assigned {
                                preferred = !b;
                            }
                        }
                        VarRelation::Order { .. }
                        | VarRelation::Equal { .. }
                        | VarRelation::NotEqual { .. }
                        | VarRelation::NotLiteral { .. }
                        | VarRelation::AffineOffset { .. }
                        | VarRelation::Cast { .. } => {}
                    }
                }
                candidate[idx].assigned = Some(ConcreteValue::Bool(preferred));
                true
            }
            semantic_vocabulary::ScalarType::Integer(int_type) => match int_type.sign() {
                semantic_vocabulary::IntegerSign::Signed => {
                    let mut lo = candidate[idx].min_signed;
                    let mut hi = candidate[idx].max_signed;
                    for &rel in rels {
                        if let VarRelation::Order {
                            left,
                            right,
                            strict,
                        } = rel
                        {
                            if right == idx
                                && let Some(ConcreteValue::Signed(lval)) = candidate[left].assigned
                            {
                                let bound = if strict { lval.saturating_add(1) } else { lval };
                                lo = lo.max(bound);
                            } else if left == idx
                                && let Some(ConcreteValue::Signed(rval)) = candidate[right].assigned
                            {
                                let bound = if strict { rval.saturating_sub(1) } else { rval };
                                hi = hi.min(bound);
                            }
                        }
                    }
                    if lo > hi {
                        lo = candidate[idx].min_signed;
                        hi = candidate[idx].max_signed;
                    }
                    let span = (hi as u128).wrapping_sub(lo as u128);
                    let mut chosen = match seed % 8 {
                        0 => lo,
                        1 => lo.saturating_add(1).min(hi),
                        2 => lo.saturating_add(4).min(hi),
                        3 if lo <= 0 && 0 <= hi => 0,
                        3 => lo.saturating_add(16).min(hi),
                        4 => lo.saturating_add(64).min(hi),
                        5 => hi,
                        6 => (lo as u128).wrapping_add(span / 2) as i128,
                        _ => hi.saturating_sub(1).max(lo),
                    };
                    let forbidden = |v: i128| {
                        rels.iter().any(|&rel| match rel {
                            VarRelation::NotLiteral {
                                var,
                                literal: ConcreteValue::Signed(lit),
                            } => var == idx && lit == v,
                            VarRelation::NotEqual { left, right } if left == idx => {
                                candidate[right].assigned == Some(ConcreteValue::Signed(v))
                            }
                            VarRelation::NotEqual { left, right } if right == idx => {
                                candidate[left].assigned == Some(ConcreteValue::Signed(v))
                            }
                            VarRelation::Order { .. }
                            | VarRelation::Equal { .. }
                            | VarRelation::NotEqual { .. }
                            | VarRelation::NotLiteral { .. }
                            | VarRelation::AffineOffset { .. }
                            | VarRelation::Cast { .. } => false,
                        })
                    };
                    if forbidden(chosen) {
                        for delta in [1i128, -1, 2, -2, 3, -3, 8] {
                            if let Some(alt) = chosen.checked_add(delta)
                                && alt >= lo
                                && alt <= hi
                                && !forbidden(alt)
                            {
                                chosen = alt;
                                break;
                            }
                        }
                    }
                    candidate[idx].assigned = Some(ConcreteValue::Signed(chosen));
                    true
                }
                semantic_vocabulary::IntegerSign::Unsigned => {
                    let mut lo = candidate[idx].min_unsigned;
                    let mut hi = candidate[idx].max_unsigned;
                    for &rel in rels {
                        if let VarRelation::Order {
                            left,
                            right,
                            strict,
                        } = rel
                        {
                            if right == idx
                                && let Some(ConcreteValue::Unsigned(lval)) =
                                    candidate[left].assigned
                            {
                                let bound = if strict { lval.saturating_add(1) } else { lval };
                                lo = lo.max(bound);
                            } else if left == idx
                                && let Some(ConcreteValue::Unsigned(rval)) =
                                    candidate[right].assigned
                            {
                                let bound = if strict { rval.saturating_sub(1) } else { rval };
                                hi = hi.min(bound);
                            }
                        }
                    }
                    if lo > hi {
                        lo = candidate[idx].min_unsigned;
                        hi = candidate[idx].max_unsigned;
                    }
                    let span = hi - lo;
                    let mut chosen = match seed % 8 {
                        0 => lo,
                        1 => lo.saturating_add(1).min(hi),
                        2 => lo.saturating_add(4).min(hi),
                        3 => lo.saturating_add(16).min(hi),
                        4 => lo.saturating_add(64).min(hi),
                        5 => hi,
                        6 => lo + span / 2,
                        _ => hi.saturating_sub(1).max(lo),
                    };
                    let forbidden = |v: u128| {
                        rels.iter().any(|&rel| match rel {
                            VarRelation::NotLiteral {
                                var,
                                literal: ConcreteValue::Unsigned(lit),
                            } => var == idx && lit == v,
                            VarRelation::NotEqual { left, right } if left == idx => {
                                candidate[right].assigned == Some(ConcreteValue::Unsigned(v))
                            }
                            VarRelation::NotEqual { left, right } if right == idx => {
                                candidate[left].assigned == Some(ConcreteValue::Unsigned(v))
                            }
                            VarRelation::Order { .. }
                            | VarRelation::Equal { .. }
                            | VarRelation::NotEqual { .. }
                            | VarRelation::NotLiteral { .. }
                            | VarRelation::AffineOffset { .. }
                            | VarRelation::Cast { .. } => false,
                        })
                    };
                    if forbidden(chosen) {
                        for alt in [
                            chosen.checked_add(1),
                            chosen.checked_sub(1),
                            chosen.checked_add(2),
                            chosen.checked_sub(2),
                            chosen.checked_add(3),
                            chosen.checked_add(8),
                        ]
                        .into_iter()
                        .flatten()
                        {
                            if alt >= lo && alt <= hi && !forbidden(alt) {
                                chosen = alt;
                                break;
                            }
                        }
                    }
                    candidate[idx].assigned = Some(ConcreteValue::Unsigned(chosen));
                    true
                }
            },
            semantic_vocabulary::ScalarType::IeeeFloat(_)
            | semantic_vocabulary::ScalarType::Callable(_) => false,
        }
    };
    let verify_all = |candidate: &[ModelVar<'_>], cases: &[CaseVar<'_>]| -> bool {
        if goal.is_some_and(|target| eval_proposition(target, candidate, cases) != Some(false)) {
            return false;
        }
        if !candidate
            .iter()
            .all(|var| match (var.assigned, var.scalar_type) {
                (Some(ConcreteValue::Bool(_)), semantic_vocabulary::ScalarType::BooleanBits(_)) => {
                    true
                }
                (
                    Some(ConcreteValue::Signed(value)),
                    semantic_vocabulary::ScalarType::Integer(integer),
                ) => integer.admits(semantic_vocabulary::IntegerValue::Signed(value)),
                (
                    Some(ConcreteValue::Unsigned(value)),
                    semantic_vocabulary::ScalarType::Integer(integer),
                ) => integer.admits(semantic_vocabulary::IntegerValue::Unsigned(value)),
                _ => false,
            })
        {
            return false;
        }
        if !assumptions
            .iter()
            .copied()
            .chain(axioms.iter().copied())
            .all(|prop| eval_proposition(prop, candidate, cases) == Some(true))
        {
            return false;
        }
        let opaque_end = candidate.partition_point(|var| var.id.is_none());
        let needs_congruence_check = candidate[..opaque_end].iter().any(|var| match var.opaque {
            Some(OpaqueAtom::ClauseApp { .. }) => true,
            Some(OpaqueAtom::Scalar(ScalarTerm::DeclarationApplication { .. })) => true,
            Some(OpaqueAtom::Scalar(ScalarTerm::StructuralRead { path, .. })) => {
                !is_static_structural_read(path)
            }
            Some(OpaqueAtom::Scalar(_)) | None => false,
        });
        if !needs_congruence_check {
            return true;
        }
        use semantic_vocabulary::{
            CanonicalStructuralPathSegment, ClauseDeclaration, ClauseIdentity, ClauseOperand,
            ScalarReadProjection,
        };
        let step_matches = |left: &ScalarReadProjection, right: &ScalarReadProjection| -> bool {
            match (left, right) {
                (ScalarReadProjection::Referent, ScalarReadProjection::Referent)
                | (ScalarReadProjection::Extent, ScalarReadProjection::Extent)
                | (ScalarReadProjection::Alignment, ScalarReadProjection::Alignment) => true,
                (ScalarReadProjection::Static(a), ScalarReadProjection::Static(b)) => a == b,
                (ScalarReadProjection::Index(a), ScalarReadProjection::Index(b)) => {
                    match (
                        eval_scalar_term(a, candidate),
                        eval_scalar_term(b, candidate),
                    ) {
                        (Some(va), Some(vb)) => va == vb,
                        (Some(_), None) | (None, Some(_)) | (None, None) => true,
                    }
                }
                (
                    ScalarReadProjection::Static(CanonicalStructuralPathSegment::FixedIndex(k)),
                    ScalarReadProjection::Index(expr),
                )
                | (
                    ScalarReadProjection::Index(expr),
                    ScalarReadProjection::Static(CanonicalStructuralPathSegment::FixedIndex(k)),
                ) => {
                    if let Some(val) = eval_scalar_term(expr, candidate) {
                        match val {
                            ConcreteValue::Unsigned(v) => v == u128::from(*k),
                            ConcreteValue::Signed(v) => v == i128::from(*k),
                            ConcreteValue::Bool(_) => true,
                        }
                    } else {
                        true
                    }
                }
                (
                    ScalarReadProjection::Referent
                    | ScalarReadProjection::Extent
                    | ScalarReadProjection::Alignment
                    | ScalarReadProjection::Static(_)
                    | ScalarReadProjection::Index(_),
                    ScalarReadProjection::Referent
                    | ScalarReadProjection::Extent
                    | ScalarReadProjection::Alignment
                    | ScalarReadProjection::Static(_)
                    | ScalarReadProjection::Index(_),
                ) => false,
            }
        };
        enum AppHandle<'a> {
            ScalarDecl {
                declaration: ClauseDeclaration,
                arguments: &'a [ScalarTerm],
            },
            Clause {
                declaration: ClauseDeclaration,
                identity: &'a ClauseIdentity,
                arguments: &'a [u32],
            },
        }
        fn app_handle<'a>(opaque: Option<OpaqueAtom<'a>>) -> Option<AppHandle<'a>> {
            match opaque? {
                OpaqueAtom::Scalar(ScalarTerm::DeclarationApplication {
                    declaration,
                    arguments,
                    ..
                }) => Some(AppHandle::ScalarDecl {
                    declaration: *declaration,
                    arguments: arguments.as_slice(),
                }),
                OpaqueAtom::ClauseApp {
                    identity,
                    node_index,
                } => match &identity.values.get(node_index)?.operand {
                    ClauseOperand::Application {
                        declaration,
                        arguments,
                    } => Some(AppHandle::Clause {
                        declaration: *declaration,
                        identity,
                        arguments: arguments.as_slice(),
                    }),
                    ClauseOperand::Scalar(_)
                    | ClauseOperand::Input(_)
                    | ClauseOperand::ProjectedInput(_)
                    | ClauseOperand::Formal(_)
                    | ClauseOperand::MathematicalApplication { .. }
                    | ClauseOperand::FloatMeaning(_)
                    | ClauseOperand::Construction { .. }
                    | ClauseOperand::CaseTest { .. } => None,
                },
                OpaqueAtom::Scalar(_) => None,
            }
        }
        enum ArgView<'a> {
            Scalar(&'a ScalarTerm),
            ClauseNode(&'a ClauseIdentity, usize),
        }
        let arg_matches = |left: ArgView<'_>, right: ArgView<'_>| -> bool {
            match (left, right) {
                (ArgView::Scalar(left_term), ArgView::Scalar(right_term)) => match (
                    eval_scalar_term(left_term, candidate),
                    eval_scalar_term(right_term, candidate),
                ) {
                    (Some(va), Some(vb)) => va == vb,
                    (Some(_), None) | (None, Some(_)) | (None, None) => true,
                },
                (ArgView::Scalar(scalar_term), ArgView::ClauseNode(identity, node_index))
                | (ArgView::ClauseNode(identity, node_index), ArgView::Scalar(scalar_term)) => {
                    let Some(clause_op) = identity.values.get(node_index).map(|row| &row.operand)
                    else {
                        return true;
                    };
                    match clause_op {
                        ClauseOperand::Scalar(_) | ClauseOperand::Application { .. } => {
                            match (
                                eval_scalar_term(scalar_term, candidate),
                                eval_clause_value(identity, node_index, candidate),
                            ) {
                                (Some(va), Some(vb)) => va == vb,
                                (Some(_), None) | (None, Some(_)) | (None, None) => true,
                            }
                        }
                        ClauseOperand::Input(_) | ClauseOperand::ProjectedInput(_) => false,
                        ClauseOperand::Formal(_)
                        | ClauseOperand::MathematicalApplication { .. }
                        | ClauseOperand::FloatMeaning(_)
                        | ClauseOperand::Construction { .. }
                        | ClauseOperand::CaseTest { .. } => true,
                    }
                }
                (
                    ArgView::ClauseNode(left_id, left_node),
                    ArgView::ClauseNode(right_id, right_node),
                ) => {
                    let (Some(left_op), Some(right_op)) = (
                        left_id.values.get(left_node).map(|row| &row.operand),
                        right_id.values.get(right_node).map(|row| &row.operand),
                    ) else {
                        return true;
                    };
                    match (left_op, right_op) {
                        (
                            ClauseOperand::Scalar(_) | ClauseOperand::Application { .. },
                            ClauseOperand::Scalar(_) | ClauseOperand::Application { .. },
                        ) => match (
                            eval_clause_value(left_id, left_node, candidate),
                            eval_clause_value(right_id, right_node, candidate),
                        ) {
                            (Some(va), Some(vb)) => va == vb,
                            (Some(_), None) | (None, Some(_)) | (None, None) => true,
                        },
                        (ClauseOperand::Input(left_subj), ClauseOperand::Input(right_subj)) => {
                            left_subj == right_subj
                        }
                        (
                            ClauseOperand::ProjectedInput(left_proj),
                            ClauseOperand::ProjectedInput(right_proj),
                        ) => {
                            left_proj.root == right_proj.root
                                && left_proj.path.len() == right_proj.path.len()
                                && left_proj
                                    .path
                                    .iter()
                                    .zip(right_proj.path.iter())
                                    .all(|(a, b)| step_matches(a, b))
                        }
                        (
                            ClauseOperand::Input(subject),
                            ClauseOperand::ProjectedInput(projected),
                        )
                        | (
                            ClauseOperand::ProjectedInput(projected),
                            ClauseOperand::Input(subject),
                        ) => {
                            subject.root() == projected.root
                                && subject.path().len() == projected.path.len()
                                && subject.path().iter().zip(projected.path.iter()).all(
                                    |(segment, proj_step)| {
                                        step_matches(
                                            &ScalarReadProjection::Static(*segment),
                                            proj_step,
                                        )
                                    },
                                )
                        }
                        (
                            ClauseOperand::Scalar(_) | ClauseOperand::Application { .. },
                            ClauseOperand::Input(_) | ClauseOperand::ProjectedInput(_),
                        )
                        | (
                            ClauseOperand::Input(_) | ClauseOperand::ProjectedInput(_),
                            ClauseOperand::Scalar(_) | ClauseOperand::Application { .. },
                        ) => false,
                        (
                            ClauseOperand::Formal(_)
                            | ClauseOperand::MathematicalApplication { .. }
                            | ClauseOperand::FloatMeaning(_)
                            | ClauseOperand::Construction { .. }
                            | ClauseOperand::CaseTest { .. },
                            ClauseOperand::Scalar(_)
                            | ClauseOperand::Application { .. }
                            | ClauseOperand::Input(_)
                            | ClauseOperand::ProjectedInput(_)
                            | ClauseOperand::Formal(_)
                            | ClauseOperand::MathematicalApplication { .. }
                            | ClauseOperand::FloatMeaning(_)
                            | ClauseOperand::Construction { .. }
                            | ClauseOperand::CaseTest { .. },
                        )
                        | (
                            ClauseOperand::Scalar(_)
                            | ClauseOperand::Application { .. }
                            | ClauseOperand::Input(_)
                            | ClauseOperand::ProjectedInput(_),
                            ClauseOperand::Formal(_)
                            | ClauseOperand::MathematicalApplication { .. }
                            | ClauseOperand::FloatMeaning(_)
                            | ClauseOperand::Construction { .. }
                            | ClauseOperand::CaseTest { .. },
                        ) => true,
                    }
                }
            }
        };
        let apps_congruent = |left: &AppHandle<'_>, right: &AppHandle<'_>| -> bool {
            let (left_decl, left_len) = match left {
                AppHandle::ScalarDecl {
                    declaration,
                    arguments,
                } => (*declaration, arguments.len()),
                AppHandle::Clause {
                    declaration,
                    arguments,
                    ..
                } => (*declaration, arguments.len()),
            };
            let (right_decl, right_len) = match right {
                AppHandle::ScalarDecl {
                    declaration,
                    arguments,
                } => (*declaration, arguments.len()),
                AppHandle::Clause {
                    declaration,
                    arguments,
                    ..
                } => (*declaration, arguments.len()),
            };
            if left_decl != right_decl || left_len != right_len {
                return false;
            }
            for arg_pos in 0..left_len {
                let left_arg = match left {
                    AppHandle::ScalarDecl { arguments, .. } => ArgView::Scalar(&arguments[arg_pos]),
                    AppHandle::Clause {
                        identity,
                        arguments,
                        ..
                    } => ArgView::ClauseNode(identity, arguments[arg_pos] as usize),
                };
                let right_arg = match right {
                    AppHandle::ScalarDecl { arguments, .. } => ArgView::Scalar(&arguments[arg_pos]),
                    AppHandle::Clause {
                        identity,
                        arguments,
                        ..
                    } => ArgView::ClauseNode(identity, arguments[arg_pos] as usize),
                };
                if !arg_matches(left_arg, right_arg) {
                    return false;
                }
            }
            true
        };
        for left_index in 0..opaque_end {
            if let Some(left_app) = app_handle(candidate[left_index].opaque) {
                // Even a single call needs a defined argument tuple. Opaque
                // results must never hide overflow in an argument expression.
                let defined = match &left_app {
                    AppHandle::ScalarDecl { arguments, .. } => arguments
                        .iter()
                        .all(|term| eval_scalar_term(term, candidate).is_some()),
                    AppHandle::Clause {
                        identity,
                        arguments,
                        ..
                    } => arguments.iter().all(|&argument| {
                        match &identity.values[argument as usize].operand {
                            ClauseOperand::Scalar(term) => {
                                eval_scalar_term(term, candidate).is_some()
                            }
                            ClauseOperand::Application { .. } => {
                                eval_clause_value(identity, argument as usize, candidate).is_some()
                            }
                            ClauseOperand::Input(_) => true,
                            ClauseOperand::ProjectedInput(input) => input
                                .indices()
                                .all(|term| eval_scalar_term(term, candidate).is_some()),
                            ClauseOperand::Formal(_)
                            | ClauseOperand::MathematicalApplication { .. }
                            | ClauseOperand::FloatMeaning(_)
                            | ClauseOperand::Construction { .. }
                            | ClauseOperand::CaseTest { .. } => false,
                        }
                    }),
                };
                if !defined {
                    return false;
                }
                for right_index in (left_index + 1)..opaque_end {
                    if candidate[left_index].assigned != candidate[right_index].assigned
                        && let Some(right_app) = app_handle(candidate[right_index].opaque)
                        && apps_congruent(&left_app, &right_app)
                    {
                        return false;
                    }
                }
                continue;
            }
            let Some(OpaqueAtom::Scalar(ScalarTerm::StructuralRead {
                root: root_i,
                path: path_i,
                ..
            })) = candidate[left_index].opaque
            else {
                continue;
            };
            for right_index in 0..opaque_end {
                if left_index == right_index {
                    continue;
                }
                if let Some(OpaqueAtom::Scalar(ScalarTerm::StructuralRead {
                    root: root_j,
                    path: path_j,
                    ..
                })) = candidate[right_index].opaque
                {
                    if right_index > left_index
                        && root_i == root_j
                        && path_i.len() == path_j.len()
                        && path_i
                            .iter()
                            .zip(path_j.iter())
                            .all(|(a, b)| step_matches(a, b))
                        && candidate[left_index].assigned != candidate[right_index].assigned
                    {
                        return false;
                    }
                } else if let Some(OpaqueAtom::Scalar(
                    ScalarTerm::BooleanField { root: root_j, .. }
                    | ScalarTerm::IntegerField { root: root_j, .. },
                )) = candidate[right_index].opaque
                    && root_i == root_j
                    && !is_static_structural_read(path_i)
                {
                    return false;
                }
            }
        }
        true
    };
    let build_assign_order = |num_vars: usize,
                              rels: &[VarRelation],
                              assign_order: &mut Vec<usize>,
                              in_degree: &mut Vec<usize>| {
        assign_order.clear();
        in_degree.clear();
        in_degree.resize(num_vars, 0);
        for &rel in rels {
            if let VarRelation::Order { right, .. } = rel {
                in_degree[right] += 1;
            }
        }
        for (idx, &deg) in in_degree.iter().enumerate() {
            if deg == 0 {
                assign_order.push(idx);
            }
        }
        let mut cursor = 0usize;
        while cursor < assign_order.len() {
            let node = assign_order[cursor];
            cursor += 1;
            for &rel in rels {
                if let VarRelation::Order { left, right, .. } = rel
                    && left == node
                    && in_degree[right] > 0
                {
                    in_degree[right] -= 1;
                    if in_degree[right] == 0 {
                        assign_order.push(right);
                    }
                }
            }
        }
        if assign_order.len() < num_vars {
            for (idx, &deg) in in_degree.iter().enumerate() {
                if deg > 0 {
                    assign_order.push(idx);
                }
            }
        }
    };
    let base_vars = vars;
    let base_cases = case_vars;
    let mut assign_order: Vec<usize> = Vec::with_capacity(base_vars.len());
    let mut in_degree: Vec<usize> = Vec::with_capacity(base_vars.len());
    let mut eq_queue: Vec<usize> = Vec::new();
    let mut candidate: Vec<ModelVar<'_>> = Vec::with_capacity(base_vars.len());
    let mut candidate_cases: Vec<CaseVar<'_>> = Vec::with_capacity(base_cases.len());

    // Dominator-order witness inheritance fast path: test the cached parent
    // block's concrete witness and single case, flag or integer changes
    // through strict `verify_all` before running full model search.
    if let Some(parent) = parent_witness {
        candidate.clone_from(&base_vars);
        candidate_cases.clone_from(&base_cases);
        let value_admitted = |var: &ModelVar<'_>, value: ConcreteValue| -> bool {
            match (value, var.scalar_type) {
                (ConcreteValue::Bool(_), semantic_vocabulary::ScalarType::BooleanBits(_)) => true,
                (
                    ConcreteValue::Signed(signed_val),
                    semantic_vocabulary::ScalarType::Integer(int_ty),
                ) => {
                    matches!(int_ty.sign(), semantic_vocabulary::IntegerSign::Signed)
                        && signed_val >= var.min_signed
                        && signed_val <= var.max_signed
                }
                (
                    ConcreteValue::Unsigned(unsigned_val),
                    semantic_vocabulary::ScalarType::Integer(int_ty),
                ) => {
                    matches!(int_ty.sign(), semantic_vocabulary::IntegerSign::Unsigned)
                        && unsigned_val >= var.min_unsigned
                        && unsigned_val <= var.max_unsigned
                }
                (
                    ConcreteValue::Bool(_),
                    semantic_vocabulary::ScalarType::Integer(_)
                    | semantic_vocabulary::ScalarType::IeeeFloat(_)
                    | semantic_vocabulary::ScalarType::Callable(_),
                )
                | (
                    ConcreteValue::Signed(_) | ConcreteValue::Unsigned(_),
                    semantic_vocabulary::ScalarType::BooleanBits(_)
                    | semantic_vocabulary::ScalarType::IeeeFloat(_)
                    | semantic_vocabulary::ScalarType::Callable(_),
                ) => false,
            }
        };
        for var in &mut candidate {
            if var.assigned.is_some() {
                continue;
            }
            if let Some(value_id) = var.id {
                if let Ok(found_index) = parent
                    .values
                    .binary_search_by_key(&value_id, |(saved_id, _)| *saved_id)
                {
                    let saved_val = parent.values[found_index].1;
                    if value_admitted(var, saved_val) {
                        var.assigned = Some(saved_val);
                    }
                }
            } else if let Some(OpaqueAtom::Scalar(term)) = var.opaque
                && let Some((_, saved_val)) = parent
                    .opaques
                    .iter()
                    .find(|(saved_term, _)| saved_term == term)
                && value_admitted(var, *saved_val)
            {
                var.assigned = Some(*saved_val);
            }
        }
        for entry in &mut candidate_cases {
            if entry.assigned.is_none()
                && let Some((_, saved_case)) = parent
                    .cases
                    .iter()
                    .find(|(saved_subject, _)| saved_subject == entry.subject)
            {
                entry.assigned = Some(*saved_case);
            }
        }
        for (case_index, entry) in candidate_cases.iter_mut().enumerate() {
            if entry.assigned.is_none() && !case_observed[case_index].is_empty() {
                entry.assigned = Some(case_observed[case_index][0]);
            }
        }
        // Recompute any variable defined solely by an equality axiom whose
        // inputs may have changed at this child arm, then propagate definitions
        // and fill any newly introduced variables.
        for (var_index, var) in candidate.iter_mut().enumerate() {
            if is_defined[var_index] && base_vars[var_index].assigned.is_none() {
                var.assigned = None;
            }
        }
        propagate_definitions(&mut candidate, &flat_conjuncts, &relations);
        for var_index in 0..candidate.len() {
            if candidate[var_index].assigned.is_none() {
                let _ = assign_neighbor_aware(&mut candidate, &relations, var_index, 0);
            }
        }
        propagate_definitions(&mut candidate, &flat_conjuncts, &relations);
        if verify_all(&candidate, &candidate_cases) {
            return Some(extract_witness(&candidate, &candidate_cases));
        }
        // Try a single-variable boolean flip on an unconstrained variable from
        // the newly introduced seed branch condition or the first violated
        // assumption/disjunction (e.g. turning off a sibling fallthrough flag).
        let mut flip_candidates: [Option<usize>; 4] = [None; 4];
        let mut flip_count = 0usize;
        let mut push_flip = |var_index: usize| {
            if base_vars[var_index].assigned.is_none()
                && !is_defined[var_index]
                && matches!(
                    candidate[var_index].scalar_type,
                    semantic_vocabulary::ScalarType::BooleanBits(_)
                )
                && flip_count < flip_candidates.len()
                && !flip_candidates[..flip_count].contains(&Some(var_index))
            {
                flip_candidates[flip_count] = Some(var_index);
                flip_count += 1;
            }
        };
        for &seed_index in seed_positions {
            if let Some(&seed_prop) = assumptions.get(seed_index) {
                let mut stack = vec![seed_prop];
                while let Some(item) = stack.pop() {
                    match item {
                        Proposition::Conjunction(parts) | Proposition::Disjunction(parts) => {
                            stack.extend(parts);
                        }
                        Proposition::Equal(lhs, rhs) => {
                            if let Some(idx) = find_atom_var(&candidate, lhs) {
                                push_flip(idx);
                            }
                            if let Some(idx) = find_atom_var(&candidate, rhs) {
                                push_flip(idx);
                            }
                        }
                        Proposition::Truth
                        | Proposition::Falsehood
                        | Proposition::Atom(_)
                        | Proposition::CpuSupports(_)
                        | Proposition::LessThan(..)
                        | Proposition::LessOrEqual(..)
                        | Proposition::IntegerMathEqual(..)
                        | Proposition::IntegerMathLessThan(..)
                        | Proposition::IntegerMathLessOrEqual(..)
                        | Proposition::IeeeFloatComparison { .. }
                        | Proposition::ScalarIeeeFloatComparison { .. }
                        | Proposition::StructuralCaseMembership { .. }
                        | Proposition::Implication { .. }
                        | Proposition::ContentConservation(_)
                        | Proposition::FloatIntegerConversion(_)
                        | Proposition::IeeeFloatIntegerExact { .. }
                        | Proposition::IntegerIeeeFloatExact { .. }
                        | Proposition::DeclarationIdentity(_)
                        | Proposition::IsMere(_)
                        | Proposition::Squash(_)
                        | Proposition::Boxed(_)
                        | Proposition::Universal { .. }
                        | Proposition::PortWritten { .. }
                        | Proposition::ModelSpecificWritten { .. } => {}
                    }
                }
            }
        }
        for &prop in assumptions {
            if eval_proposition(prop, &candidate, &candidate_cases) == Some(true) {
                continue;
            }
            let mut stack = vec![prop];
            while let Some(item) = stack.pop() {
                match item {
                    Proposition::Conjunction(parts) | Proposition::Disjunction(parts) => {
                        stack.extend(parts);
                    }
                    Proposition::Equal(lhs, rhs) => {
                        if let Some(idx) = find_atom_var(&candidate, lhs) {
                            push_flip(idx);
                        }
                        if let Some(idx) = find_atom_var(&candidate, rhs) {
                            push_flip(idx);
                        }
                    }
                    Proposition::Truth
                    | Proposition::Falsehood
                    | Proposition::Atom(_)
                    | Proposition::CpuSupports(_)
                    | Proposition::LessThan(..)
                    | Proposition::LessOrEqual(..)
                    | Proposition::IntegerMathEqual(..)
                    | Proposition::IntegerMathLessThan(..)
                    | Proposition::IntegerMathLessOrEqual(..)
                    | Proposition::IeeeFloatComparison { .. }
                    | Proposition::ScalarIeeeFloatComparison { .. }
                    | Proposition::StructuralCaseMembership { .. }
                    | Proposition::Implication { .. }
                    | Proposition::ContentConservation(_)
                    | Proposition::FloatIntegerConversion(_)
                    | Proposition::IeeeFloatIntegerExact { .. }
                    | Proposition::IntegerIeeeFloatExact { .. }
                    | Proposition::DeclarationIdentity(_)
                    | Proposition::IsMere(_)
                    | Proposition::Squash(_)
                    | Proposition::Boxed(_)
                    | Proposition::Universal { .. }
                    | Proposition::PortWritten { .. }
                    | Proposition::ModelSpecificWritten { .. } => {}
                }
            }
            break;
        }
        let join_flags: Vec<_> = base_vars
            .iter()
            .map(|var| {
                var.assigned.is_none()
                    && matches!(
                        var.scalar_type,
                        semantic_vocabulary::ScalarType::BooleanBits(_)
                    )
                    && var.id.is_some_and(|id| values.is_block_parameter(id))
            })
            .collect();
        let saved_candidate = candidate.clone();
        // Changing a case also changes the flags defined by its match arms.
        // Derive only direct consequences, then validate every original formula.
        let mut repair = |changed: Option<(usize, ConcreteValue)>, cases: &[CaseVar<'_>]| {
            candidate.clone_from(&saved_candidate);
            for (index, var) in candidate.iter_mut().enumerate() {
                if base_vars[index].assigned.is_none()
                    && (is_defined[index]
                        || join_flags[index]
                        || matches!(var.opaque, Some(OpaqueAtom::ClauseApp { .. })))
                {
                    var.assigned = None;
                }
            }
            if let Some((index, value)) = changed {
                candidate[index].assigned = Some(value);
            }
            for arms in &disjunctions {
                for arm in arms {
                    let Proposition::Conjunction(parts) = arm else {
                        continue;
                    };
                    if !parts
                        .iter()
                        .any(|part| matches!(part, Proposition::StructuralCaseMembership { .. }))
                        || !parts
                            .iter()
                            .filter(|part| {
                                matches!(part, Proposition::StructuralCaseMembership { .. })
                            })
                            .all(|part| eval_proposition(part, &candidate, cases) == Some(true))
                    {
                        continue;
                    }
                    for part in parts {
                        if let Proposition::Equal(left, right) = part
                            && let Some((index, value)) = find_atom_var(&candidate, left)
                                .zip(literal_value(right))
                                .or_else(|| {
                                    find_atom_var(&candidate, right).zip(literal_value(left))
                                })
                            && matches!(value, ConcreteValue::Bool(_))
                            && base_vars[index].assigned.is_none()
                        {
                            candidate[index].assigned = Some(value);
                        }
                    }
                }
            }
            propagate_definitions(&mut candidate, &flat_conjuncts, &relations);
            // In join order, recover only flags forced by a unique surviving arm.
            for arms in &disjunctions {
                let mut surviving = arms.iter().copied().filter(|arm| {
                    eval_arm_feasible_partial(arm, &candidate, cases, &relations) != Some(false)
                });
                let arm = surviving.next()?;
                if surviving.next().is_some() {
                    continue;
                }
                let parts = if let Proposition::Conjunction(parts) = arm {
                    parts.as_slice()
                } else {
                    std::slice::from_ref(arm)
                };
                for part in parts {
                    if let Proposition::Equal(left, right) = part {
                        for (target, source) in [(left, right), (right, left)] {
                            if let Some(index) = find_atom_var(&candidate, target)
                                && matches!(
                                    candidate[index].scalar_type,
                                    semantic_vocabulary::ScalarType::BooleanBits(_)
                                )
                                && candidate[index].assigned.is_none()
                                && let Some(value @ ConcreteValue::Bool(_)) =
                                    eval_scalar_term(source, &candidate)
                            {
                                candidate[index].assigned = Some(value);
                            }
                        }
                    }
                }
            }
            for index in 0..candidate.len() {
                if candidate[index].assigned.is_none() {
                    let _ = assign_neighbor_aware(&mut candidate, &relations, index, 0);
                }
            }
            propagate_definitions(&mut candidate, &flat_conjuncts, &relations);
            verify_all(&candidate, cases).then(|| extract_witness(&candidate, cases))
        };
        for (index, observed) in case_observed.iter().enumerate() {
            if base_cases[index].assigned.is_some() {
                continue;
            }
            let previous = candidate_cases[index].assigned;
            for &case in observed {
                if previous == Some(case) {
                    continue;
                }
                candidate_cases[index].assigned = Some(case);
                if let Some(witness) = repair(None, &candidate_cases) {
                    return Some(witness);
                }
            }
            candidate_cases[index].assigned = previous;
        }
        for flip_var in flip_candidates[..flip_count].iter().flatten().copied() {
            if let Some(ConcreteValue::Bool(current)) = saved_candidate[flip_var].assigned
                && let Some(witness) = repair(
                    Some((flip_var, ConcreteValue::Bool(!current))),
                    &candidate_cases,
                )
            {
                return Some(witness);
            }
        }
        // Only probe boundaries relevant to a seed or a violated formula.
        let mut guards = Vec::new();
        let mut pending: Vec<_> = flat_conjuncts
            .iter()
            .copied()
            .filter(|prop| {
                eval_proposition(prop, &saved_candidate, &candidate_cases) == Some(false)
            })
            .collect();
        pending.extend(
            seed_positions
                .iter()
                .filter_map(|&index| assumptions.get(index).copied()),
        );
        while let Some(prop) = pending.pop() {
            if let Proposition::Conjunction(parts) | Proposition::Disjunction(parts) = prop {
                pending.extend(parts);
                continue;
            }
            if let Proposition::LessThan(left, right)
            | Proposition::LessOrEqual(left, right)
            | Proposition::Equal(left, right) = prop
            {
                guards.push((left, right));
                for term in [left, right] {
                    if let ScalarTerm::IntegerEqual { left, right, .. }
                    | ScalarTerm::IntegerLessThan { left, right, .. }
                    | ScalarTerm::IntegerLessOrEqual { left, right, .. } =
                        unwrap_boolean_term(term, true).0
                    {
                        guards.push((left, right));
                    }
                }
            }
        }
        let mut attempted = [None; 8];
        let mut attempts = 0;
        'guards: for (left, right) in guards {
            for (term, other) in [(left, right), (right, left)] {
                let Some(index) = find_atom_var(&base_vars, term) else {
                    continue;
                };
                if is_defined[index] || base_vars[index].assigned.is_some() {
                    continue;
                }
                let values = match eval_scalar_term(other, &saved_candidate) {
                    Some(ConcreteValue::Signed(value)) => {
                        [value, value.saturating_sub(1), value.saturating_add(1)]
                            .map(ConcreteValue::Signed)
                    }
                    Some(ConcreteValue::Unsigned(value)) => {
                        [value, value.saturating_sub(1), value.saturating_add(1)]
                            .map(ConcreteValue::Unsigned)
                    }
                    Some(ConcreteValue::Bool(_)) | None => continue,
                };
                for value in values {
                    if saved_candidate[index].assigned != Some(value)
                        && value_admitted(&base_vars[index], value)
                        && !attempted[..attempts].contains(&Some((index, value)))
                    {
                        attempted[attempts] = Some((index, value));
                        attempts += 1;
                        if let Some(witness) = repair(Some((index, value)), &candidate_cases) {
                            return Some(witness);
                        }
                        if attempts == attempted.len() {
                            break 'guards;
                        }
                    }
                }
            }
        }
    }

    // Keep seeds 0..8 pure (no implication mutation) and try implication-guided
    // seeds 8..10 only if all 8 pure seeds fail.
    let max_seeds: u8 = if goal.is_some() {
        2
    } else if implications.is_empty() {
        8
    } else {
        10
    };
    let mut seed_relations: Vec<VarRelation> = Vec::new();
    let mut seed_conjuncts: Vec<&Proposition> = Vec::new();
    let mut seed_defined: Vec<bool> = Vec::new();
    // Register nested choices once. Only a selected arm (or a proved
    // implication premise) activates them, and undo restores that condition.
    let roots = disjunctions.len();
    let mut nested = Vec::new();
    let mut scan = Vec::new();
    if roots != 0 {
        scan.extend(disjunctions.iter().flatten().copied());
        scan.extend(implications.iter().map(|&(_, conclusion)| conclusion));
    }
    while let Some(item) = scan.pop() {
        if let Proposition::Conjunction(parts) = item {
            scan.extend(parts);
        } else if let Proposition::Implication { conclusion, .. } = item {
            scan.push(conclusion);
        } else if let Proposition::Disjunction(parts) = item {
            nested.push((std::ptr::from_ref(item), disjunctions.len()));
            disjunctions.push(parts.iter().collect());
            scan.extend(parts);
        }
    }
    // Addresses only identify borrowed nodes. Keep decision order in traversal order.
    nested.sort_unstable_by_key(|&(address, _)| address);
    let graph = ModelWatches::build(
        &base_vars,
        &base_cases,
        &relations,
        &flat_conjuncts,
        &disjunctions,
    )?;
    let mut queue = Vec::with_capacity(graph.tasks.len());
    let mut queued = vec![false; graph.tasks.len()];
    let mut active = vec![true; graph.tasks.len()];
    let mut states = Vec::with_capacity(disjunctions.len());
    let mut decisions: Vec<Decision> = Vec::new();
    let mut scalar_log = Vec::new();
    let mut case_log = Vec::new();
    let mut state_log = Vec::new();
    let mut removed = Vec::new();
    let mut published = vec![false; graph.tasks.len()];
    let mut published_log = Vec::new();
    let mut pending = Vec::new();
    let mut leaves = Vec::new();
    let mut has_base_order = false;
    if disjunctions.is_empty() {
        build_assign_order(
            base_vars.len(),
            &relations,
            &mut assign_order,
            &mut in_degree,
        );
        has_base_order = true;
    }
    for seed in 0u8..max_seeds {
        candidate.clone_from(&base_vars);
        candidate_cases.clone_from(&base_cases);
        let apply_implications = seed >= 8 && !implications.is_empty();
        let (active_conjuncts, active_relations, active_defined): (
            &[&Proposition],
            &[VarRelation],
            &[bool],
        ) = if disjunctions.is_empty() && !apply_implications {
            (&flat_conjuncts, &relations, &is_defined)
        } else {
            seed_relations.clone_from(&relations);
            seed_conjuncts.clone_from(&flat_conjuncts);
            seed_defined.clone_from(&is_defined);
            if !disjunctions.is_empty() {
                // Reuse all scratch across probes. A decision is made only at
                // quiescence, so undo can discard the entire pending queue.
                let mut solve_disjunctions_mrv = || -> bool {
                    queue.clear();
                    queued.fill(false);
                    active.fill(true);
                    decisions.clear();
                    scalar_log.clear();
                    case_log.clear();
                    state_log.clear();
                    removed.clear();
                    published.fill(false);
                    published_log.clear();
                    states.clear();
                    states.extend(
                        disjunctions[..roots]
                            .iter()
                            .map(|arms| ArmState::Open(arms.len())),
                    );
                    states.resize(disjunctions.len(), ArmState::Dormant);
                    let enqueue = |task: usize, queue: &mut Vec<usize>, queued: &mut [bool]| {
                        if !queued[task] {
                            queued[task] = true;
                            queue.push(task);
                        }
                    };
                    for (task, watch) in graph.tasks.iter().enumerate() {
                        if matches!(watch, Watch::Conjunct(_))
                            || matches!(watch, Watch::Disjunction(index) if *index < roots)
                        {
                            enqueue(task, &mut queue, &mut queued);
                        }
                    }
                    let mut budget = if seed == 0 { 64 } else { 32 };
                    // Bound cyclic interval tightening even for inconsistent
                    // strict orders over very wide integer domains.
                    let mut work = graph.tasks.len().saturating_mul(16).clamp(256, 8192);
                    loop {
                        let mut conflict = false;
                        while let Some(task) = queue.pop() {
                            queued[task] = false;
                            if work == 0 {
                                return false;
                            }
                            work -= 1;
                            let watch = graph.tasks[task];
                            if let Watch::Disjunction(index) = watch {
                                let ArmState::Open(mut count) = states[index] else {
                                    continue;
                                };
                                let start = graph.arm_starts[index];
                                let mut last = 0;
                                let mut satisfied = false;
                                for (position, &arm) in disjunctions[index].iter().enumerate() {
                                    if !active[start + position] {
                                        continue;
                                    }
                                    match eval_arm_feasible_partial(
                                        arm,
                                        &candidate,
                                        &candidate_cases,
                                        &seed_relations,
                                    ) {
                                        Some(true) => {
                                            satisfied = true;
                                            break;
                                        }
                                        Some(false) => {
                                            active[start + position] = false;
                                            removed.push(start + position);
                                            count -= 1;
                                        }
                                        None => last = position,
                                    }
                                }
                                let new_state = if satisfied {
                                    ArmState::Satisfied
                                } else if count == 0 {
                                    conflict = true;
                                    break;
                                } else if count == 1 {
                                    enqueue(start + last, &mut queue, &mut queued);
                                    ArmState::Chosen(last)
                                } else {
                                    ArmState::Open(count)
                                };
                                if new_state != states[index] {
                                    state_log.push((index, states[index]));
                                    states[index] = new_state;
                                }
                                continue;
                            }
                            if let Watch::Arm(index, position, _) = watch
                                && !matches!(states[index], ArmState::Chosen(selected) if selected == position)
                            {
                                continue;
                            }
                            let scalar_start = scalar_log.len();
                            let case_start = case_log.len();
                            for &slot in graph.inputs.row(task) {
                                if slot < candidate.len() {
                                    scalar_log.push((slot, candidate[slot], seed_defined[slot]));
                                } else {
                                    let index = slot - candidate.len();
                                    case_log.push((index, candidate_cases[index].assigned));
                                }
                            }
                            let relation_start = seed_relations.len();
                            leaves.clear();
                            pending.clear();
                            match watch {
                                Watch::Relation(relation) => {
                                    conflict = !propagate_bounds(
                                        &mut candidate,
                                        std::slice::from_ref(&relation),
                                    );
                                }
                                Watch::Arm(_, _, arm) => pending.push(arm),
                                Watch::Conjunct(prop) => {
                                    if matches!(prop, Proposition::Implication { .. }) {
                                        pending.push(prop);
                                    } else {
                                        leaves.push(prop);
                                    }
                                }
                                Watch::Disjunction(_) => unreachable!(),
                            }
                            while let Some(item) = pending.pop() {
                                if let Proposition::Conjunction(parts) = item {
                                    pending.extend(parts);
                                    continue;
                                }
                                if let Proposition::Disjunction(parts) = item {
                                    let Ok(offset) = nested.binary_search_by_key(
                                        &std::ptr::from_ref(item),
                                        |&(address, _)| address,
                                    ) else {
                                        return false;
                                    };
                                    let index = nested[offset].1;
                                    if states[index] == ArmState::Dormant {
                                        state_log.push((index, ArmState::Dormant));
                                        states[index] = ArmState::Open(parts.len());
                                        enqueue(
                                            graph.arm_starts[index] - 1,
                                            &mut queue,
                                            &mut queued,
                                        );
                                    }
                                    continue;
                                }
                                if let Proposition::Implication {
                                    premise,
                                    conclusion,
                                } = item
                                {
                                    if eval_proposition_partial(
                                        premise,
                                        &candidate,
                                        &candidate_cases,
                                    ) == Some(true)
                                    {
                                        pending.push(conclusion);
                                    } else if eval_proposition_partial(
                                        conclusion,
                                        &candidate,
                                        &candidate_cases,
                                    ) == Some(false)
                                        && let Proposition::Equal(left, right) = premise.as_ref()
                                        && !record_equality_constraint(
                                            &mut candidate,
                                            &mut seed_relations,
                                            left,
                                            right,
                                            false,
                                        )
                                    {
                                        conflict = true;
                                        break;
                                    }
                                    continue;
                                }
                                if eval_proposition_partial(item, &candidate, &candidate_cases)
                                    == Some(false)
                                    || !apply_prop_constraints(
                                        item,
                                        &mut candidate,
                                        &mut candidate_cases,
                                        &mut seed_relations,
                                        &mut seed_defined,
                                    )
                                {
                                    conflict = true;
                                    break;
                                }
                                leaves.push(item);
                            }
                            // Derived edges belong to the originating task. Its
                            // inputs cover both endpoints, so a change triggers
                            // just that task again, including after backtracking.
                            if conflict
                                || !leaves
                                    .iter()
                                    .all(|item| forward_equality(item, &mut candidate))
                                || !extract_boolean_constraints(
                                    &leaves,
                                    &mut candidate,
                                    &mut seed_relations,
                                )
                                || !propagate_bounds(
                                    &mut candidate,
                                    &seed_relations[relation_start..],
                                )
                            {
                                conflict = true;
                                break;
                            }
                            // Revisit the local edges when bounds change, but
                            // publish their assignment hints only once per path.
                            if published[task] {
                                seed_relations.truncate(relation_start);
                            } else if !leaves.is_empty() || seed_relations.len() > relation_start {
                                published[task] = true;
                                published_log.push(task);
                                if !matches!(watch, Watch::Conjunct(Proposition::Equal(..))) {
                                    seed_conjuncts.extend_from_slice(&leaves);
                                }
                            }
                            // Keep only changed slots since the last decision. Before
                            // the first decision no task needs to be undone.
                            let mut retained = scalar_start;
                            for position in scalar_start..scalar_log.len() {
                                let (slot, previous, defined) = scalar_log[position];
                                if !candidate[slot].same_state(&previous)
                                    || defined != seed_defined[slot]
                                {
                                    if !decisions.is_empty() {
                                        scalar_log[retained] = scalar_log[position];
                                        retained += 1;
                                    }
                                    for &next in graph.watchers.row(slot) {
                                        enqueue(next, &mut queue, &mut queued);
                                    }
                                }
                            }
                            scalar_log.truncate(retained);
                            let mut retained = case_start;
                            for position in case_start..case_log.len() {
                                let (index, previous) = case_log[position];
                                if candidate_cases[index].assigned != previous {
                                    if !decisions.is_empty() {
                                        case_log[retained] = case_log[position];
                                        retained += 1;
                                    }
                                    for &next in graph.watchers.row(candidate.len() + index) {
                                        enqueue(next, &mut queue, &mut queued);
                                    }
                                }
                            }
                            case_log.truncate(retained);
                        }
                        if !conflict {
                            let Some((disjunction, _)) = states
                                .iter()
                                .enumerate()
                                .filter_map(|(index, state)| {
                                    if let ArmState::Open(count) = state {
                                        Some((index, *count))
                                    } else {
                                        None
                                    }
                                })
                                .min_by_key(|&(index, count)| {
                                    let assigned = graph
                                        .inputs
                                        .row(graph.arm_starts[index] - 1)
                                        .iter()
                                        .filter(|&&slot| {
                                            if slot < candidate.len() {
                                                candidate[slot].assigned.is_some()
                                            } else {
                                                candidate_cases[slot - candidate.len()]
                                                    .assigned
                                                    .is_some()
                                            }
                                        })
                                        .count();
                                    (count, std::cmp::Reverse((assigned, index)))
                                })
                            else {
                                return true;
                            };
                            decisions.push(Decision {
                                disjunction,
                                next: 0,
                                scalar_len: scalar_log.len(),
                                case_len: case_log.len(),
                                state_len: state_log.len(),
                                removed_len: removed.len(),
                                published_len: published_log.len(),
                                relation_len: seed_relations.len(),
                                conjunct_len: seed_conjuncts.len(),
                            });
                        }
                        for task in queue.drain(..) {
                            queued[task] = false;
                        }
                        loop {
                            let Some(choice) = decisions.last_mut() else {
                                return false;
                            };
                            for (slot, var, defined) in scalar_log.drain(choice.scalar_len..).rev()
                            {
                                candidate[slot] = var;
                                seed_defined[slot] = defined;
                            }
                            for (index, value) in case_log.drain(choice.case_len..).rev() {
                                candidate_cases[index].assigned = value;
                            }
                            for (index, state) in state_log.drain(choice.state_len..).rev() {
                                states[index] = state;
                            }
                            for task in published_log.drain(choice.published_len..) {
                                published[task] = false;
                            }
                            for task in removed.drain(choice.removed_len..) {
                                active[task] = true;
                            }
                            seed_relations.truncate(choice.relation_len);
                            seed_conjuncts.truncate(choice.conjunct_len);
                            let index = choice.disjunction;
                            let start = graph.arm_starts[index];
                            let width = disjunctions[index].len();
                            let next = (choice.next..width).find_map(|offset| {
                                choice.next = offset + 1;
                                let position = (seed as usize + index + offset) % width;
                                active[start + position].then_some(position)
                            });
                            if let Some(position) = next {
                                if budget == 0 {
                                    return false;
                                }
                                budget -= 1;
                                state_log.push((index, states[index]));
                                states[index] = ArmState::Chosen(position);
                                enqueue(start + position, &mut queue, &mut queued);
                                break;
                            }
                            decisions.pop();
                        }
                    }
                };
                if !solve_disjunctions_mrv() {
                    continue;
                }
            }
            if apply_implications {
                // Fallback implication satisfaction on seeds 8..10 only:
                // seed 8 enforces implication conclusions; seed 9 falsifies simple premises first.
                let prefer_falsify_premise = (seed & 1) != 0;
                for &(premise, conclusion) in &implications {
                    let mut satisfied = false;
                    if prefer_falsify_premise {
                        let mut try_vars = candidate.clone();
                        let mut try_rels = seed_relations.clone();
                        let falsified = match premise {
                            Proposition::Equal(lhs, rhs) => record_equality_constraint(
                                &mut try_vars,
                                &mut try_rels,
                                lhs,
                                rhs,
                                false,
                            ),
                            Proposition::LessThan(lhs, rhs) => record_order_constraint(
                                &mut try_vars,
                                &mut try_rels,
                                rhs,
                                lhs,
                                false,
                            ),
                            Proposition::LessOrEqual(lhs, rhs) => record_order_constraint(
                                &mut try_vars,
                                &mut try_rels,
                                rhs,
                                lhs,
                                true,
                            ),
                            Proposition::Truth
                            | Proposition::Falsehood
                            | Proposition::Atom(_)
                            | Proposition::CpuSupports(_)
                            | Proposition::IntegerMathEqual(..)
                            | Proposition::IntegerMathLessThan(..)
                            | Proposition::IntegerMathLessOrEqual(..)
                            | Proposition::IeeeFloatComparison { .. }
                            | Proposition::ScalarIeeeFloatComparison { .. }
                            | Proposition::StructuralCaseMembership { .. }
                            | Proposition::Conjunction(_)
                            | Proposition::Disjunction(_)
                            | Proposition::Implication { .. }
                            | Proposition::ContentConservation(_)
                            | Proposition::FloatIntegerConversion(_)
                            | Proposition::IeeeFloatIntegerExact { .. }
                            | Proposition::IntegerIeeeFloatExact { .. }
                            | Proposition::DeclarationIdentity(_)
                            | Proposition::IsMere(_)
                            | Proposition::Squash(_)
                            | Proposition::Boxed(_)
                            | Proposition::Universal { .. }
                            | Proposition::PortWritten { .. }
                            | Proposition::ModelSpecificWritten { .. } => false,
                        };
                        if falsified && propagate_bounds(&mut try_vars, &try_rels) {
                            candidate = try_vars;
                            seed_relations = try_rels;
                            satisfied = true;
                        }
                    }
                    if !satisfied {
                        let mut try_vars = candidate.clone();
                        let mut try_cases = candidate_cases.clone();
                        let mut try_rels = seed_relations.clone();
                        let mut try_def = seed_defined.clone();
                        let mut extra: Vec<&Proposition> = Vec::new();
                        let mut stack = vec![conclusion];
                        let mut ok = true;
                        while let Some(item) = stack.pop() {
                            if let Proposition::Conjunction(parts) = item {
                                for part in parts {
                                    stack.push(part);
                                }
                            } else {
                                if !apply_prop_constraints(
                                    item,
                                    &mut try_vars,
                                    &mut try_cases,
                                    &mut try_rels,
                                    &mut try_def,
                                ) {
                                    ok = false;
                                    break;
                                }
                                extra.push(item);
                            }
                        }
                        if ok && propagate_bounds(&mut try_vars, &try_rels) {
                            candidate = try_vars;
                            candidate_cases = try_cases;
                            seed_relations = try_rels;
                            seed_defined = try_def;
                            seed_conjuncts.extend(extra);
                        }
                    }
                }
            }
            if !extract_boolean_constraints(&seed_conjuncts, &mut candidate, &mut seed_relations)
                || !propagate_bounds(&mut candidate, &seed_relations)
            {
                continue;
            }
            (&seed_conjuncts, &seed_relations, &seed_defined)
        };
        for (case_index, entry) in candidate_cases.iter_mut().enumerate() {
            if entry.assigned.is_none() && !case_observed[case_index].is_empty() {
                let pick = (seed as usize) % case_observed[case_index].len();
                entry.assigned = Some(case_observed[case_index][pick]);
            }
        }
        propagate_definitions(&mut candidate, active_conjuncts, active_relations);
        // Assign smaller-in-Order variables before larger ones so lower bounds
        // flow forward without falling back to `lo > hi`.
        if !has_base_order || apply_implications {
            build_assign_order(
                candidate.len(),
                active_relations,
                &mut assign_order,
                &mut in_degree,
            );
        }
        let propagate_assigned_from =
            |start_idx: usize,
             candidate: &mut [ModelVar<'_>],
             active_relations: &[VarRelation],
             eq_queue: &mut Vec<usize>| {
                eq_queue.clear();
                eq_queue.push(start_idx);
                while let Some(src_var) = eq_queue.pop() {
                    let Some(val) = candidate[src_var].assigned else {
                        continue;
                    };
                    for &rel in active_relations {
                        match rel {
                            VarRelation::Equal { left, right } => {
                                if left == src_var && candidate[right].assigned.is_none() {
                                    candidate[right].assigned = Some(val);
                                    eq_queue.push(right);
                                } else if right == src_var && candidate[left].assigned.is_none() {
                                    candidate[left].assigned = Some(val);
                                    eq_queue.push(left);
                                }
                            }
                            VarRelation::Cast { def, src } => {
                                if src == src_var
                                    && candidate[def].assigned.is_none()
                                    && let Some(casted) =
                                        cast_concrete(val, candidate[def].scalar_type)
                                {
                                    candidate[def].assigned = Some(casted);
                                    eq_queue.push(def);
                                } else if def == src_var
                                    && candidate[src].assigned.is_none()
                                    && let Some(casted) =
                                        cast_concrete(val, candidate[src].scalar_type)
                                {
                                    candidate[src].assigned = Some(casted);
                                    eq_queue.push(src);
                                }
                            }
                            VarRelation::AffineOffset { def, src, offset } => {
                                if src == src_var && candidate[def].assigned.is_none() {
                                    let derived = match val {
                                        ConcreteValue::Signed(v) => v
                                            .checked_add(offset)
                                            .filter(|&r| {
                                                r >= candidate[def].min_signed
                                                    && r <= candidate[def].max_signed
                                            })
                                            .map(ConcreteValue::Signed),
                                        ConcreteValue::Unsigned(v) => (if offset >= 0 {
                                            v.checked_add(offset as u128)
                                        } else {
                                            v.checked_sub(offset.unsigned_abs())
                                        })
                                        .filter(|&r| {
                                            r >= candidate[def].min_unsigned
                                                && r <= candidate[def].max_unsigned
                                        })
                                        .map(ConcreteValue::Unsigned),
                                        ConcreteValue::Bool(_) => None,
                                    };
                                    if let Some(derived) = derived {
                                        candidate[def].assigned = Some(derived);
                                        eq_queue.push(def);
                                    }
                                } else if def == src_var && candidate[src].assigned.is_none() {
                                    let derived = match val {
                                        ConcreteValue::Signed(v) => v
                                            .checked_sub(offset)
                                            .filter(|&r| {
                                                r >= candidate[src].min_signed
                                                    && r <= candidate[src].max_signed
                                            })
                                            .map(ConcreteValue::Signed),
                                        ConcreteValue::Unsigned(v) => (if offset >= 0 {
                                            v.checked_sub(offset as u128)
                                        } else {
                                            v.checked_add(offset.unsigned_abs())
                                        })
                                        .filter(|&r| {
                                            r >= candidate[src].min_unsigned
                                                && r <= candidate[src].max_unsigned
                                        })
                                        .map(ConcreteValue::Unsigned),
                                        ConcreteValue::Bool(_) => None,
                                    };
                                    if let Some(derived) = derived {
                                        candidate[src].assigned = Some(derived);
                                        eq_queue.push(src);
                                    }
                                }
                            }
                            VarRelation::Order { .. }
                            | VarRelation::NotEqual { .. }
                            | VarRelation::NotLiteral { .. } => {}
                        }
                    }
                }
            };
        // Unit-propagate any implication whose premise already evaluates to true
        // (for example `sum_case_premises`: `c0 == true => c1 == false && ...`)
        // before assigning unconstrained variables so later variables do not
        // violate fired exclusions.
        let propagate_fired_implications =
            |candidate: &mut [ModelVar<'_>], candidate_cases: &mut [CaseVar<'_>]| {
                if implications.is_empty() {
                    return;
                }
                let mut stack: Vec<&Proposition> = Vec::new();
                for _ in 0..4 {
                    let mut fired = false;
                    for &(premise, conclusion) in &implications {
                        if eval_proposition(premise, candidate, candidate_cases) != Some(true) {
                            continue;
                        }
                        stack.clear();
                        stack.push(conclusion);
                        while let Some(item) = stack.pop() {
                            match item {
                                Proposition::Conjunction(parts) => {
                                    for part in parts {
                                        stack.push(part);
                                    }
                                }
                                Proposition::StructuralCaseMembership { subject, case } => {
                                    if let Some(entry) =
                                        candidate_cases.iter_mut().find(|e| e.subject == subject)
                                        && entry.assigned.is_none()
                                    {
                                        entry.assigned = Some(*case);
                                        fired = true;
                                    }
                                }
                                Proposition::Equal(lhs, rhs) => {
                                    if let Some(idx) = find_atom_var(candidate, lhs)
                                        && candidate[idx].assigned.is_none()
                                        && let Some(val) = eval_scalar_term(rhs, candidate)
                                    {
                                        candidate[idx].assigned = Some(val);
                                        fired = true;
                                    } else if let Some(idx) = find_atom_var(candidate, rhs)
                                        && candidate[idx].assigned.is_none()
                                        && let Some(val) = eval_scalar_term(lhs, candidate)
                                    {
                                        candidate[idx].assigned = Some(val);
                                        fired = true;
                                    }
                                }
                                Proposition::Truth
                                | Proposition::Falsehood
                                | Proposition::Atom(_)
                                | Proposition::CpuSupports(_)
                                | Proposition::LessThan(..)
                                | Proposition::LessOrEqual(..)
                                | Proposition::IntegerMathEqual(..)
                                | Proposition::IntegerMathLessThan(..)
                                | Proposition::IntegerMathLessOrEqual(..)
                                | Proposition::IeeeFloatComparison { .. }
                                | Proposition::ScalarIeeeFloatComparison { .. }
                                | Proposition::Disjunction(_)
                                | Proposition::Implication { .. }
                                | Proposition::ContentConservation(_)
                                | Proposition::FloatIntegerConversion(_)
                                | Proposition::IeeeFloatIntegerExact { .. }
                                | Proposition::IntegerIeeeFloatExact { .. }
                                | Proposition::DeclarationIdentity(_)
                                | Proposition::IsMere(_)
                                | Proposition::Squash(_)
                                | Proposition::Boxed(_)
                                | Proposition::Universal { .. }
                                | Proposition::PortWritten { .. }
                                | Proposition::ModelSpecificWritten { .. } => {}
                            }
                        }
                    }
                    if !fired {
                        break;
                    }
                }
            };
        propagate_fired_implications(&mut candidate, &mut candidate_cases);
        let mut assigned_ok = true;
        for &idx in &assign_order {
            if candidate[idx].assigned.is_none() && !active_defined[idx] {
                if !assign_neighbor_aware(&mut candidate, active_relations, idx, seed) {
                    assigned_ok = false;
                    break;
                }
                if candidate[idx].assigned.is_some() {
                    propagate_assigned_from(idx, &mut candidate, active_relations, &mut eq_queue);
                    if !implications.is_empty() {
                        propagate_fired_implications(&mut candidate, &mut candidate_cases);
                    }
                }
            }
        }
        if !assigned_ok {
            continue;
        }
        propagate_definitions(&mut candidate, active_conjuncts, active_relations);
        propagate_fired_implications(&mut candidate, &mut candidate_cases);
        for &idx in &assign_order {
            if candidate[idx].assigned.is_none() {
                if !assign_neighbor_aware(&mut candidate, active_relations, idx, seed) {
                    assigned_ok = false;
                    break;
                }
                if candidate[idx].assigned.is_some() {
                    propagate_assigned_from(idx, &mut candidate, active_relations, &mut eq_queue);
                    if !implications.is_empty() {
                        propagate_fired_implications(&mut candidate, &mut candidate_cases);
                    }
                }
            }
        }
        if assigned_ok && verify_all(&candidate, &candidate_cases) {
            return Some(extract_witness(&candidate, &candidate_cases));
        }
        if assigned_ok && (seed == 0 || seed == 3 || seed == 6) {
            let set_in_bounds = |var: &mut ModelVar<'_>, val: ConcreteValue| -> bool {
                match (val, var.scalar_type) {
                    (ConcreteValue::Bool(_), semantic_vocabulary::ScalarType::BooleanBits(_)) => {
                        var.assigned = Some(val);
                        true
                    }
                    (
                        ConcreteValue::Signed(v),
                        semantic_vocabulary::ScalarType::Integer(int_ty),
                    ) if matches!(int_ty.sign(), semantic_vocabulary::IntegerSign::Signed)
                        && v >= var.min_signed
                        && v <= var.max_signed =>
                    {
                        var.assigned = Some(val);
                        true
                    }
                    (
                        ConcreteValue::Unsigned(v),
                        semantic_vocabulary::ScalarType::Integer(int_ty),
                    ) if matches!(int_ty.sign(), semantic_vocabulary::IntegerSign::Unsigned)
                        && v >= var.min_unsigned
                        && v <= var.max_unsigned =>
                    {
                        var.assigned = Some(val);
                        true
                    }
                    (
                        ConcreteValue::Bool(_),
                        semantic_vocabulary::ScalarType::Integer(_)
                        | semantic_vocabulary::ScalarType::IeeeFloat(_)
                        | semantic_vocabulary::ScalarType::Callable(_),
                    )
                    | (
                        ConcreteValue::Signed(_) | ConcreteValue::Unsigned(_),
                        semantic_vocabulary::ScalarType::BooleanBits(_)
                        | semantic_vocabulary::ScalarType::Integer(_)
                        | semantic_vocabulary::ScalarType::IeeeFloat(_)
                        | semantic_vocabulary::ScalarType::Callable(_),
                    ) => false,
                }
            };
            let nudge_order = |candidate: &mut [ModelVar<'_>],
                               base_vars: &[ModelVar<'_>],
                               active_defined: &[bool],
                               lhs: &ScalarTerm,
                               rhs: &ScalarTerm,
                               strict: bool|
             -> bool {
                if let Some(l_idx) = find_atom_var(candidate, lhs)
                    && base_vars[l_idx].assigned.is_none()
                    && !active_defined[l_idx]
                    && let Some(r_val) = eval_scalar_term(rhs, candidate)
                {
                    let target = match r_val {
                        ConcreteValue::Signed(v) => {
                            (if strict { v.checked_sub(1) } else { Some(v) })
                                .map(|t| {
                                    t.clamp(
                                        candidate[l_idx].min_signed,
                                        candidate[l_idx].max_signed,
                                    )
                                })
                                .map(ConcreteValue::Signed)
                        }
                        ConcreteValue::Unsigned(v) => {
                            (if strict { v.checked_sub(1) } else { Some(v) })
                                .map(|t| {
                                    t.clamp(
                                        candidate[l_idx].min_unsigned,
                                        candidate[l_idx].max_unsigned,
                                    )
                                })
                                .map(ConcreteValue::Unsigned)
                        }
                        ConcreteValue::Bool(_) => None,
                    };
                    if let Some(t) = target
                        && candidate[l_idx].assigned != Some(t)
                        && set_in_bounds(&mut candidate[l_idx], t)
                    {
                        return true;
                    }
                }
                if let Some(r_idx) = find_atom_var(candidate, rhs)
                    && base_vars[r_idx].assigned.is_none()
                    && !active_defined[r_idx]
                    && let Some(l_val) = eval_scalar_term(lhs, candidate)
                {
                    let target = match l_val {
                        ConcreteValue::Signed(v) => {
                            (if strict { v.checked_add(1) } else { Some(v) })
                                .map(|t| {
                                    t.clamp(
                                        candidate[r_idx].min_signed,
                                        candidate[r_idx].max_signed,
                                    )
                                })
                                .map(ConcreteValue::Signed)
                        }
                        ConcreteValue::Unsigned(v) => {
                            (if strict { v.checked_add(1) } else { Some(v) })
                                .map(|t| {
                                    t.clamp(
                                        candidate[r_idx].min_unsigned,
                                        candidate[r_idx].max_unsigned,
                                    )
                                })
                                .map(ConcreteValue::Unsigned)
                        }
                        ConcreteValue::Bool(_) => None,
                    };
                    if let Some(t) = target
                        && candidate[r_idx].assigned != Some(t)
                        && set_in_bounds(&mut candidate[r_idx], t)
                    {
                        return true;
                    }
                }
                false
            };
            let nudge_equal = |candidate: &mut [ModelVar<'_>],
                               base_vars: &[ModelVar<'_>],
                               active_defined: &[bool],
                               lhs: &ScalarTerm,
                               rhs: &ScalarTerm,
                               equal: bool|
             -> bool {
                if equal {
                    if let Some(l_idx) = find_atom_var(candidate, lhs)
                        && base_vars[l_idx].assigned.is_none()
                        && !active_defined[l_idx]
                        && let Some(r_val) = eval_scalar_term(rhs, candidate)
                        && candidate[l_idx].assigned != Some(r_val)
                        && set_in_bounds(&mut candidate[l_idx], r_val)
                    {
                        return true;
                    }
                    if let Some(r_idx) = find_atom_var(candidate, rhs)
                        && base_vars[r_idx].assigned.is_none()
                        && !active_defined[r_idx]
                        && let Some(l_val) = eval_scalar_term(lhs, candidate)
                        && candidate[r_idx].assigned != Some(l_val)
                        && set_in_bounds(&mut candidate[r_idx], l_val)
                    {
                        return true;
                    }
                } else {
                    for (var_term, other_term) in [(lhs, rhs), (rhs, lhs)] {
                        if let Some(idx) = find_atom_var(candidate, var_term)
                            && base_vars[idx].assigned.is_none()
                            && !active_defined[idx]
                            && let Some(other_val) = eval_scalar_term(other_term, candidate)
                        {
                            let alt = match other_val {
                                ConcreteValue::Bool(b) => Some(ConcreteValue::Bool(!b)),
                                ConcreteValue::Signed(v) => v
                                    .checked_add(1)
                                    .filter(|&a| {
                                        a >= candidate[idx].min_signed
                                            && a <= candidate[idx].max_signed
                                    })
                                    .or_else(|| {
                                        v.checked_sub(1).filter(|&a| {
                                            a >= candidate[idx].min_signed
                                                && a <= candidate[idx].max_signed
                                        })
                                    })
                                    .map(ConcreteValue::Signed),
                                ConcreteValue::Unsigned(v) => v
                                    .checked_add(1)
                                    .filter(|&a| {
                                        a >= candidate[idx].min_unsigned
                                            && a <= candidate[idx].max_unsigned
                                    })
                                    .or_else(|| {
                                        v.checked_sub(1).filter(|&a| {
                                            a >= candidate[idx].min_unsigned
                                                && a <= candidate[idx].max_unsigned
                                        })
                                    })
                                    .map(ConcreteValue::Unsigned),
                            };
                            if let Some(a) = alt
                                && candidate[idx].assigned != Some(a)
                                && set_in_bounds(&mut candidate[idx], a)
                            {
                                return true;
                            }
                        }
                    }
                }
                false
            };
            let first_violated_leaf = |candidate: &[ModelVar<'_>],
                                       candidate_cases: &[CaseVar<'_>]|
             -> Option<&Proposition> {
                let mut stack: Vec<&Proposition> = assumptions
                    .iter()
                    .copied()
                    .chain(axioms.iter().copied())
                    .collect();
                while let Some(prop) = stack.pop() {
                    if eval_proposition(prop, candidate, candidate_cases) == Some(true) {
                        continue;
                    }
                    if let Proposition::Conjunction(parts) = prop {
                        for part in parts {
                            stack.push(part);
                        }
                        continue;
                    }
                    return Some(prop);
                }
                None
            };
            for _step in 0..6 {
                let Some(violated) = first_violated_leaf(&candidate, &candidate_cases) else {
                    // The individual leaves can all hold while two calls
                    // disagree on equal arguments or the goal is still true.
                    break;
                };
                let target_leaf = if let Proposition::Implication {
                    premise,
                    conclusion,
                } = violated
                    && eval_proposition(premise, &candidate, &candidate_cases) == Some(true)
                {
                    conclusion.as_ref()
                } else {
                    violated
                };
                let mut changed = match target_leaf {
                    Proposition::LessThan(lhs, rhs) => {
                        nudge_order(&mut candidate, &base_vars, active_defined, lhs, rhs, true)
                    }
                    Proposition::LessOrEqual(lhs, rhs) => {
                        nudge_order(&mut candidate, &base_vars, active_defined, lhs, rhs, false)
                    }
                    Proposition::IntegerMathLessThan(
                        semantic_vocabulary::IntegerMathTerm::Embed(lhs),
                        semantic_vocabulary::IntegerMathTerm::Embed(rhs),
                    ) => nudge_order(&mut candidate, &base_vars, active_defined, lhs, rhs, true),
                    Proposition::IntegerMathLessOrEqual(
                        semantic_vocabulary::IntegerMathTerm::Embed(lhs),
                        semantic_vocabulary::IntegerMathTerm::Embed(rhs),
                    ) => nudge_order(&mut candidate, &base_vars, active_defined, lhs, rhs, false),
                    Proposition::Equal(lhs, rhs) => {
                        let direct =
                            nudge_equal(&mut candidate, &base_vars, active_defined, lhs, rhs, true);
                        if direct {
                            true
                        } else {
                            let def_pair = find_atom_var(&candidate, lhs)
                                .map(|idx| (idx, rhs))
                                .or_else(|| find_atom_var(&candidate, rhs).map(|idx| (idx, lhs)));
                            if let Some((def_idx, expr)) = def_pair
                                && let Some(ConcreteValue::Bool(expected)) =
                                    candidate[def_idx].assigned
                            {
                                let (inner, effective) = unwrap_boolean_term(expr, expected);
                                match inner {
                                    ScalarTerm::IntegerLessThan { left, right, .. } => {
                                        if effective {
                                            nudge_order(
                                                &mut candidate,
                                                &base_vars,
                                                active_defined,
                                                left,
                                                right,
                                                true,
                                            )
                                        } else {
                                            nudge_order(
                                                &mut candidate,
                                                &base_vars,
                                                active_defined,
                                                right,
                                                left,
                                                false,
                                            )
                                        }
                                    }
                                    ScalarTerm::IntegerLessOrEqual { left, right, .. } => {
                                        if effective {
                                            nudge_order(
                                                &mut candidate,
                                                &base_vars,
                                                active_defined,
                                                left,
                                                right,
                                                false,
                                            )
                                        } else {
                                            nudge_order(
                                                &mut candidate,
                                                &base_vars,
                                                active_defined,
                                                right,
                                                left,
                                                true,
                                            )
                                        }
                                    }
                                    ScalarTerm::IntegerEqual { left, right, .. }
                                    | ScalarTerm::BooleanEqual { left, right } => nudge_equal(
                                        &mut candidate,
                                        &base_vars,
                                        active_defined,
                                        left,
                                        right,
                                        effective,
                                    ),
                                    ScalarTerm::Value { .. }
                                    | ScalarTerm::BooleanField { .. }
                                    | ScalarTerm::Application { .. }
                                    | ScalarTerm::DeclarationApplication { .. }
                                    | ScalarTerm::StructuralRead { .. }
                                    | ScalarTerm::ByteSequencePredicate { .. } => {
                                        if let Some(inner_idx) = find_atom_var(&candidate, inner)
                                            && base_vars[inner_idx].assigned.is_none()
                                            && !active_defined[inner_idx]
                                        {
                                            let target = ConcreteValue::Bool(effective);
                                            candidate[inner_idx].assigned != Some(target)
                                                && set_in_bounds(&mut candidate[inner_idx], target)
                                        } else {
                                            false
                                        }
                                    }
                                    ScalarTerm::IeeeFloatLiteral(_)
                                    | ScalarTerm::IntegerField { .. }
                                    | ScalarTerm::IeeeFloatField { .. }
                                    | ScalarTerm::ViewExtent { .. }
                                    | ScalarTerm::Boolean(_)
                                    | ScalarTerm::BooleanNot { .. }
                                    | ScalarTerm::IntegerBitwiseAnd { .. }
                                    | ScalarTerm::IntegerBitwiseNot { .. }
                                    | ScalarTerm::IntegerWiden { .. }
                                    | ScalarTerm::IntegerExactCast { .. }
                                    | ScalarTerm::IntegerBitwiseOr { .. }
                                    | ScalarTerm::IntegerBitwiseXor { .. }
                                    | ScalarTerm::WrappingIntegerShiftLeft { .. }
                                    | ScalarTerm::WrappingIntegerShiftRight { .. }
                                    | ScalarTerm::ExactIntegerShiftLeft { .. }
                                    | ScalarTerm::ExactIntegerShiftRight { .. }
                                    | ScalarTerm::ExactIntegerAdd { .. }
                                    | ScalarTerm::ExactIntegerSubtract { .. }
                                    | ScalarTerm::ExactIntegerMultiply { .. }
                                    | ScalarTerm::ExactIntegerDivide { .. }
                                    | ScalarTerm::ExactIntegerRemainder { .. }
                                    | ScalarTerm::WrappingIntegerDivide { .. }
                                    | ScalarTerm::WrappingIntegerRemainder { .. }
                                    | ScalarTerm::SaturatingIntegerDivide { .. }
                                    | ScalarTerm::SaturatingIntegerRemainder { .. }
                                    | ScalarTerm::Integer { .. }
                                    | ScalarTerm::WrappingIntegerAdd { .. }
                                    | ScalarTerm::SaturatingIntegerAdd { .. }
                                    | ScalarTerm::WrappingIntegerSubtract { .. }
                                    | ScalarTerm::SaturatingIntegerSubtract { .. }
                                    | ScalarTerm::WrappingIntegerMultiply { .. }
                                    | ScalarTerm::SaturatingIntegerMultiply { .. }
                                    | ScalarTerm::WideInteger { .. }
                                    | ScalarTerm::IeeeFloatBits { .. } => false,
                                }
                            } else {
                                false
                            }
                        }
                    }
                    Proposition::IntegerMathEqual(
                        semantic_vocabulary::IntegerMathTerm::Embed(lhs),
                        semantic_vocabulary::IntegerMathTerm::Embed(rhs),
                    ) => nudge_equal(&mut candidate, &base_vars, active_defined, lhs, rhs, true),
                    Proposition::Truth
                    | Proposition::Falsehood
                    | Proposition::Atom(_)
                    | Proposition::CpuSupports(_)
                    | Proposition::IntegerMathEqual(..)
                    | Proposition::IntegerMathLessThan(..)
                    | Proposition::IntegerMathLessOrEqual(..)
                    | Proposition::IeeeFloatComparison { .. }
                    | Proposition::ScalarIeeeFloatComparison { .. }
                    | Proposition::StructuralCaseMembership { .. }
                    | Proposition::Conjunction(_)
                    | Proposition::Disjunction(_)
                    | Proposition::Implication { .. }
                    | Proposition::ContentConservation(_)
                    | Proposition::FloatIntegerConversion(_)
                    | Proposition::IeeeFloatIntegerExact { .. }
                    | Proposition::IntegerIeeeFloatExact { .. }
                    | Proposition::DeclarationIdentity(_)
                    | Proposition::IsMere(_)
                    | Proposition::Squash(_)
                    | Proposition::Boxed(_)
                    | Proposition::Universal { .. }
                    | Proposition::PortWritten { .. }
                    | Proposition::ModelSpecificWritten { .. } => false,
                };
                if !changed {
                    break;
                }
                for (idx, var) in candidate.iter_mut().enumerate() {
                    if active_defined[idx] && base_vars[idx].assigned.is_none() {
                        var.assigned = None;
                    }
                }
                propagate_definitions(&mut candidate, active_conjuncts, active_relations);
                propagate_fired_implications(&mut candidate, &mut candidate_cases);
                for &idx in &assign_order {
                    if candidate[idx].assigned.is_none()
                        && !assign_neighbor_aware(&mut candidate, active_relations, idx, seed)
                    {
                        changed = false;
                        break;
                    }
                }
                if !changed {
                    break;
                }
                if verify_all(&candidate, &candidate_cases) {
                    return Some(extract_witness(&candidate, &candidate_cases));
                }
            }
        }
    }
    None
}

// Ground two equal pure applications as one unconstrained Boolean in a
// four-equation subproblem. Each equation retains its own knowledge row.
// Never equate arguments based on a trial assignment: only identical typed
// input terms at the same selected declaration can share the result here.
fn refute_repeated_call(
    tables: &MachineTables,
    probe: ObligationId,
    known: &crate::discharge::BorrowedHypotheses<'_>,
    activity: &mut ProofSearchActivity,
) -> Option<Vec<KnowledgeId>> {
    use semantic_vocabulary::{ClauseOperand, ScalarType, ValueId};
    let mut calls = Vec::new();
    let rows = || {
        known
            .assumptions
            .iter()
            .copied()
            .zip(known.assumption_rows.iter().copied())
            .chain(
                known
                    .axioms
                    .iter()
                    .copied()
                    .zip(known.axiom_rows.iter().copied()),
            )
    };
    for (prop, row) in rows() {
        let Proposition::DeclarationIdentity(identity) = prop else {
            continue;
        };
        if !matches!(
            tables.knowledge.get(row)?.justification,
            Justification::CallCongruence { .. }
        ) {
            continue;
        }
        identity.validate().ok()?;
        for (application, result) in [
            (identity.left, identity.right),
            (identity.right, identity.left),
        ] {
            let ClauseOperand::Application {
                declaration,
                arguments,
            } = &identity.values[application as usize].operand
            else {
                continue;
            };
            let ClauseOperand::Scalar(
                term @ ScalarTerm::Value {
                    scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                    ..
                },
            ) = &identity.values[result as usize].operand
            else {
                continue;
            };
            let Some((flag, guard)) = rows().find_map(|(fact, source)| {
                if let Proposition::Equal(left, ScalarTerm::Boolean(flag)) = fact
                    && left == term
                {
                    return Some((*flag, source));
                }
                None
            }) else {
                continue;
            };
            // Storage freshness is unavailable at this boundary, so
            // borrowed or projected inputs cannot establish a warning.
            if !arguments.iter().all(|&index| {
                matches!(
                    identity.values[index as usize].operand,
                    ClauseOperand::Scalar(
                        ScalarTerm::Value { .. }
                            | ScalarTerm::Integer { .. }
                            | ScalarTerm::Boolean(_)
                    )
                )
            }) {
                continue;
            }
            calls.push((declaration, identity, arguments, term, flag, row, guard));
        }
    }
    for (index, (declaration, first_call, inputs, result, flag, row, guard)) in
        calls.iter().enumerate()
    {
        for (other, second_call, arguments, second, expected, other_row, other_guard) in
            &calls[..index]
        {
            if declaration != other
                || flag == expected
                || result == second
                || inputs.len() != arguments.len()
                || !inputs.iter().zip(arguments.iter()).all(|(&left, &right)| {
                    first_call.values[left as usize] == second_call.values[right as usize]
                })
            {
                continue;
            }
            let (ScalarTerm::Value { id: first_id, .. }, ScalarTerm::Value { id: second_id, .. }) =
                (result, second)
            else {
                return None;
            };
            let shared = ValueId::new(
                u64::try_from(tables.values.len())
                    .ok()?
                    .max(first_id.get())
                    .max(second_id.get())
                    .checked_add(1)?,
            )?;
            let context =
                PropositionContext::from_value_types([*first_id, *second_id, shared].map(|id| {
                    (
                        id,
                        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                    )
                }))
                .ok()?;
            let call = ScalarTerm::value(
                shared,
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            );
            let assumptions = [
                Proposition::Equal((*result).clone(), call.clone()),
                Proposition::Equal((*second).clone(), call),
                Proposition::Equal((*result).clone(), ScalarTerm::Boolean(*flag)),
                Proposition::Equal((*second).clone(), ScalarTerm::Boolean(*expected)),
            ];
            let mut prover =
                prove::Prover::new(&context, &assumptions, &[], &tables.values, activity);
            let proof = prover.prove_advisory_falsehood(&[]);
            prover.recycle_scratch();
            return verify_refutation(
                &context,
                probe,
                &assumptions,
                &[],
                vec![*row, *other_row, *guard, *other_guard],
                proof.ok()?,
            );
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn refutation_from_borrowed_hypotheses(
    context: &PropositionContext,
    tables: &MachineTables,
    _machine: MachineId,
    probe: ObligationId,
    known: crate::discharge::BorrowedHypotheses<'_>,
    seed_positions: &[usize],
    parent_witness: Option<&ConcreteWitness>,
    activity: &mut ProofSearchActivity,
) -> (Option<Vec<KnowledgeId>>, Option<ConcreteWitness>) {
    if !seed_positions.is_empty()
        && is_trivially_satisfiable_branch(
            tables,
            &known.assumptions,
            &known.assumption_rows,
            &known.axioms,
            seed_positions,
        )
    {
        return (None, None);
    }
    if let Some(witness) = find_concrete_scalar_model(
        tables,
        &known.assumptions,
        &known.axioms,
        seed_positions,
        parent_witness,
    ) {
        return (None, Some(witness));
    }
    if let Some(rows) = refute_repeated_call(tables, probe, &known, activity) {
        return (Some(rows), None);
    }
    let proof_res = {
        let mut prover = prove::Prover::new_borrowed(
            context,
            &known.assumptions,
            prove::PropositionSlice::Borrowed(&known.axioms),
            &tables.values,
            activity,
        );
        let res = prover.prove_advisory_falsehood(seed_positions);
        prover.recycle_scratch();
        res
    };
    let Ok(proof) = proof_res else {
        return (None, None);
    };
    let owned_assumptions: Vec<Proposition> = known
        .assumptions
        .iter()
        .map(|prop| (*prop).clone())
        .collect();
    let owned_axioms: Vec<Proposition> = known.axioms.iter().map(|prop| (*prop).clone()).collect();
    (
        verify_refutation(
            context,
            probe,
            &owned_assumptions,
            &owned_axioms,
            known.assumption_rows,
            proof,
        ),
        None,
    )
}

/// One search and kernel decision. The accepted proof evidence already records
/// its ambient assumptions, including scopes discharged inside the proof; do
/// not recover those dependencies by walking syntax or retrying subsets.
fn refutation_from_hypotheses(
    context: &PropositionContext,
    tables: &MachineTables,
    probe: ObligationId,
    known: Hypotheses,
    activity: &mut ProofSearchActivity,
) -> Option<Vec<KnowledgeId>> {
    let mut prover = prove::Prover::new(
        context,
        &known.assumptions,
        &known.axioms,
        &tables.values,
        activity,
    );
    let proof_res = prover.prove_advisory_falsehood(&[]);
    prover.recycle_scratch();
    let proof = proof_res.ok()?;
    verify_refutation(
        context,
        probe,
        &known.assumptions,
        &known.axioms,
        known.assumption_rows,
        proof,
    )
}

fn verify_refutation(
    context: &PropositionContext,
    probe: ObligationId,
    assumptions: &[Proposition],
    axioms: &[Proposition],
    assumption_rows: Vec<KnowledgeId>,
    proof: proof_admission::ProofNode,
) -> Option<Vec<KnowledgeId>> {
    artifacts::compile_timings::counters::record_kernel_verification();
    let accepted = verify_obligation(
        context,
        &Obligation {
            id: probe,
            proposition: Proposition::Falsehood,
            class: ObligationClass::Derivable,
        },
        assumptions,
        axioms,
        EvidenceRoute::ProofEvidenceDerived(ProofEvidenceEnvelope {
            identity: EvidenceIdentity::new(probe.get())?,
            proof_system_marker: ProofSystemMarker::CURRENT,
            proof: &proof,
        }),
    )
    .ok()?;
    let AcceptedFactRoute::ProofEvidenceDerived { acceptance, .. } = accepted.route else {
        return None;
    };
    // Keep authored row order regardless of the proof evidence's citation order.
    // Each retained citation must identify the exact supplied proposition.
    let assumption_count = assumptions.len();
    if assumption_count <= 64 {
        let mut used_mask = 0u64;
        for premise in acceptance.assumptions {
            if assumptions.get(premise.index) != Some(&premise.proposition) {
                return None;
            }
            used_mask |= 1u64 << premise.index;
        }
        return Some(
            assumption_rows
                .into_iter()
                .take(assumption_count)
                .enumerate()
                .filter_map(|(index, row)| ((used_mask & (1u64 << index)) != 0).then_some(row))
                .collect(),
        );
    }
    let mut used = vec![0u64; assumption_count.div_ceil(64)];
    for premise in acceptance.assumptions {
        if assumptions.get(premise.index) != Some(&premise.proposition) {
            return None;
        }
        used[premise.index >> 6] |= 1u64 << (premise.index & 63);
    }
    Some(
        assumption_rows
            .into_iter()
            .take(assumption_count)
            .enumerate()
            .filter_map(|(index, row)| {
                ((used[index >> 6] & (1u64 << (index & 63))) != 0).then_some(row)
            })
            .collect(),
    )
}

#[cfg(test)]
mod model_checker_tests {
    use super::has_concrete_scalar_model;
    use semantic_vocabulary::{
        BooleanWidth, IntegerSign, IntegerType, IntegerValue, Proposition, ScalarTerm, ScalarType,
        ValueId,
    };
    use terminal_check_tables::MachineTables;

    fn flag(raw: u64) -> ScalarTerm {
        ScalarTerm::value(
            ValueId::new(raw).unwrap(),
            ScalarType::BooleanBits(BooleanWidth::BYTE),
        )
    }

    #[test]
    fn forward_definitions_propagate_before_branching() {
        use super::{ConcreteValue, ModelVar, forward_equality};
        let integer = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let mut vars = [1, 2, 3, 4].map(|raw| ModelVar {
            id: ValueId::new(raw),
            opaque: None,
            scalar_type: if raw == 3 {
                ScalarType::Integer(integer)
            } else {
                ScalarType::BooleanBits(BooleanWidth::BYTE)
            },
            assigned: None,
            min_signed: 0,
            max_signed: 0,
            min_unsigned: 0,
            max_unsigned: 255,
        });
        vars[0].assigned = Some(ConcreteValue::Bool(false));
        let negated = Proposition::Equal(
            flag(2),
            ScalarTerm::BooleanNot {
                operand: Box::new(flag(1)),
            },
        );
        let comparison = Proposition::Equal(
            flag(4),
            ScalarTerm::IntegerEqual {
                scalar_type: integer,
                left: Box::new(ScalarTerm::value(
                    ValueId::new(3).unwrap(),
                    ScalarType::Integer(integer),
                )),
                right: Box::new(ScalarTerm::Integer {
                    scalar_type: integer,
                    value: IntegerValue::Unsigned(1),
                }),
            },
        );
        assert!(forward_equality(&negated, &mut vars));
        assert!(vars[1].assigned == Some(ConcreteValue::Bool(true)));
        vars[2].assigned = Some(ConcreteValue::Unsigned(1));
        assert!(forward_equality(&comparison, &mut vars));
        assert!(vars[3].assigned == Some(ConcreteValue::Bool(true)));
        vars[2].assigned = None;
        vars[2].min_unsigned = 2;
        assert!(!forward_equality(&comparison, &mut vars));
        vars[3].assigned = None;
        assert!(forward_equality(&comparison, &mut vars));
        assert!(vars[3].assigned == Some(ConcreteValue::Bool(false)));
    }

    #[test]
    fn arm_lookahead_checks_signed_endpoints_and_local_equalities() {
        use super::{ConcreteValue, ModelVar, VarRelation, eval_arm_feasible_partial};
        let integer = IntegerType::new(IntegerSign::Signed, 8).unwrap();
        let input =
            |raw| ScalarTerm::value(ValueId::new(raw).unwrap(), ScalarType::Integer(integer));
        let literal = |number| ScalarTerm::Integer {
            scalar_type: integer,
            value: IntegerValue::Signed(number),
        };
        let mut vars = [1, 2, 3].map(|raw| ModelVar {
            id: ValueId::new(raw),
            opaque: None,
            scalar_type: ScalarType::Integer(integer),
            assigned: None,
            min_signed: -10,
            max_signed: -1,
            min_unsigned: 0,
            max_unsigned: 0,
        });
        vars[1].min_signed = 0;
        vars[1].max_signed = 10;
        vars[2].assigned = Some(ConcreteValue::Signed(-5));
        let evaluate = |prop| eval_arm_feasible_partial(&prop, &vars, &[], &[]);
        assert_eq!(
            evaluate(Proposition::LessThan(input(1), input(2))),
            Some(true)
        );
        assert_eq!(
            evaluate(Proposition::LessOrEqual(input(2), input(1))),
            Some(false)
        );
        assert_eq!(
            evaluate(Proposition::Equal(input(1), input(2))),
            Some(false)
        );
        assert_eq!(
            evaluate(Proposition::LessThan(literal(-1), input(1))),
            Some(false)
        );
        assert_eq!(evaluate(Proposition::Equal(literal(-1), input(1))), None);
        let equality = Proposition::Equal(input(1), input(3));
        assert_eq!(
            eval_arm_feasible_partial(
                &equality,
                &vars,
                &[],
                &[VarRelation::NotEqual { left: 0, right: 2 }]
            ),
            Some(false)
        );
        assert_eq!(
            evaluate(Proposition::Conjunction(vec![
                equality,
                Proposition::Equal(input(1), literal(-6))
            ])),
            Some(false)
        );
    }

    #[test]
    fn chained_short_circuit_guards_find_a_witness_before_advisory_search() {
        let tables = MachineTables::default();
        let integer = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let input = ScalarTerm::value(ValueId::new(40).unwrap(), ScalarType::Integer(integer));
        let literal = ScalarTerm::Integer {
            scalar_type: integer,
            value: IntegerValue::Unsigned(1),
        };
        let pin = |raw, value| Proposition::Equal(flag(raw), ScalarTerm::Boolean(value));
        let mut formulas = vec![
            Proposition::Equal(input.clone(), literal.clone()),
            Proposition::Equal(
                flag(1),
                ScalarTerm::IntegerEqual {
                    scalar_type: integer,
                    left: Box::new(input),
                    right: Box::new(literal),
                },
            ),
            Proposition::Equal(
                flag(2),
                ScalarTerm::BooleanNot {
                    operand: Box::new(flag(1)),
                },
            ),
        ];
        for index in 0..25 {
            let short = index % 2 == 1;
            let previous = index + 2;
            formulas.push(Proposition::Disjunction(vec![
                Proposition::Conjunction(vec![pin(previous, short), pin(previous + 1, short)]),
                Proposition::Conjunction(vec![
                    pin(previous, !short),
                    Proposition::Equal(flag(previous + 1), flag(if short { 2 } else { 1 })),
                ]),
            ]));
        }
        let reachable = pin(27, false);
        let impossible = pin(27, true);
        let mut hypotheses: Vec<_> = formulas.iter().collect();
        hypotheses.push(&reachable);
        let started = std::time::Instant::now();
        assert!(
            super::find_concrete_scalar_model(
                &tables,
                &hypotheses,
                &[],
                &[hypotheses.len() - 1],
                None
            )
            .is_some()
        );
        let elapsed = started.elapsed();
        eprintln!("25 joins in {elapsed:?}");
        assert!(elapsed < std::time::Duration::from_millis(5));
        hypotheses.pop();
        hypotheses.push(&impossible);
        assert!(!has_concrete_scalar_model(&tables, &hypotheses, &[]));
    }

    #[test]
    fn concrete_scalar_model_accepts_reachable_and_rejects_contradictions() {
        let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let scalar_u64 = ScalarType::Integer(u64_ty);
        let v1 = ValueId::new(1).unwrap();
        let v2 = ValueId::new(2).unwrap();
        let tables = MachineTables::default();

        // v1 <= 10 && v2 == v1 + 1 && v2 < 12 is satisfiable (v1 = 0, v2 = 1).
        let bound = Proposition::LessOrEqual(
            ScalarTerm::value(v1, scalar_u64),
            ScalarTerm::Integer {
                scalar_type: u64_ty,
                value: IntegerValue::Unsigned(10),
            },
        );
        let def = Proposition::Equal(
            ScalarTerm::value(v2, scalar_u64),
            ScalarTerm::ExactIntegerAdd {
                scalar_type: u64_ty,
                left: Box::new(ScalarTerm::value(v1, scalar_u64)),
                right: Box::new(ScalarTerm::Integer {
                    scalar_type: u64_ty,
                    value: IntegerValue::Unsigned(1),
                }),
            },
        );
        let branch_ok = Proposition::LessThan(
            ScalarTerm::value(v2, scalar_u64),
            ScalarTerm::Integer {
                scalar_type: u64_ty,
                value: IntegerValue::Unsigned(12),
            },
        );
        assert!(has_concrete_scalar_model(
            &tables,
            &[&bound, &def, &branch_ok],
            &[]
        ));

        // v1 == 5 && v1 == 6 is contradictory.
        let eq5 = Proposition::Equal(
            ScalarTerm::value(v1, scalar_u64),
            ScalarTerm::Integer {
                scalar_type: u64_ty,
                value: IntegerValue::Unsigned(5),
            },
        );
        let eq6 = Proposition::Equal(
            ScalarTerm::value(v1, scalar_u64),
            ScalarTerm::Integer {
                scalar_type: u64_ty,
                value: IntegerValue::Unsigned(6),
            },
        );
        assert!(!has_concrete_scalar_model(&tables, &[&eq5, &eq6], &[]));

        // v1 < 0 on u64 is contradictory.
        let impossible = Proposition::LessThan(
            ScalarTerm::value(v1, scalar_u64),
            ScalarTerm::Integer {
                scalar_type: u64_ty,
                value: IntegerValue::Unsigned(0),
            },
        );
        assert!(!has_concrete_scalar_model(&tables, &[&impossible], &[]));
    }

    #[test]
    fn saturating_guards_accept_boundaries_and_reject_wraparound() {
        let tables = MachineTables::default();
        let integer = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let value =
            |raw| ScalarTerm::value(ValueId::new(raw).unwrap(), ScalarType::Integer(integer));
        let literal = |number| ScalarTerm::Integer {
            scalar_type: integer,
            value: IntegerValue::Unsigned(number),
        };
        let sum = Proposition::Equal(
            value(2),
            ScalarTerm::SaturatingIntegerAdd {
                scalar_type: integer,
                left: Box::new(value(1)),
                right: Box::new(literal(1)),
            },
        );
        let full = Proposition::Equal(value(1), literal(255));
        let saturated = Proposition::Equal(value(2), literal(255));
        let smaller = Proposition::LessThan(value(2), value(1));
        let larger = Proposition::LessThan(value(1), value(2));
        assert!(has_concrete_scalar_model(&tables, &[&sum, &larger], &[]));
        assert!(has_concrete_scalar_model(
            &tables,
            &[&full, &sum, &saturated],
            &[]
        ));
        assert!(!has_concrete_scalar_model(&tables, &[&sum, &smaller], &[]));
        let product = Proposition::Equal(
            value(2),
            ScalarTerm::SaturatingIntegerMultiply {
                scalar_type: integer,
                left: Box::new(value(1)),
                right: Box::new(literal(2)),
            },
        );
        let difference = Proposition::Equal(
            value(2),
            ScalarTerm::SaturatingIntegerSubtract {
                scalar_type: integer,
                left: Box::new(value(1)),
                right: Box::new(literal(2)),
            },
        );
        assert!(has_concrete_scalar_model(
            &tables,
            &[&full, &product, &saturated],
            &[]
        ));
        assert!(has_concrete_scalar_model(
            &tables,
            &[
                &Proposition::Equal(value(1), literal(1)),
                &difference,
                &Proposition::Equal(value(2), literal(0))
            ],
            &[]
        ));
    }

    #[test]
    fn declaration_identity_congruence_accepts_reachable_and_rejects_contradiction_or_non_scalar() {
        use semantic_vocabulary::{
            ClauseCarrier, ClauseDeclaration, ClauseIdentity, ClauseOperand, ClauseValue, PlaceId,
            ScalarType, StructuralCaseSubject, StructuralTypeId,
        };

        let tables = MachineTables::default();
        let decl = ClauseDeclaration::selected("byte_buffer", "bytes_equal", "bytes_equal");
        let slice_type = StructuralTypeId::new(1).unwrap();
        let flag_subject = StructuralCaseSubject::new(PlaceId::new(1).unwrap(), Vec::new());
        let lit_a = StructuralCaseSubject::new(PlaceId::new(2).unwrap(), Vec::new());
        let lit_b = StructuralCaseSubject::new(PlaceId::new(3).unwrap(), Vec::new());
        let res_1 = ValueId::new(1).unwrap();
        let res_2 = ValueId::new(2).unwrap();

        let make_call_identity =
            |right_lit: &StructuralCaseSubject, result_value: ValueId| -> Proposition {
                Proposition::DeclarationIdentity(ClauseIdentity {
                    values: vec![
                        ClauseValue {
                            carrier: ClauseCarrier::Structural(slice_type),
                            operand: ClauseOperand::Input(flag_subject.clone()),
                        },
                        ClauseValue {
                            carrier: ClauseCarrier::Structural(slice_type),
                            operand: ClauseOperand::Input(right_lit.clone()),
                        },
                        ClauseValue {
                            carrier: ClauseCarrier::Scalar(ScalarType::BooleanBits(
                                semantic_vocabulary::BooleanWidth::BYTE,
                            )),
                            operand: ClauseOperand::Application {
                                declaration: decl,
                                arguments: vec![0, 1],
                            },
                        },
                        ClauseValue {
                            carrier: ClauseCarrier::Scalar(ScalarType::BooleanBits(
                                semantic_vocabulary::BooleanWidth::BYTE,
                            )),
                            operand: ClauseOperand::Scalar(ScalarTerm::value(
                                result_value,
                                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                            )),
                        },
                    ],
                    left: 2,
                    right: 3,
                })
            };

        // Positive: distinct calls `bytes_equal(flag, lit_a) == res_1` (false)
        // and `bytes_equal(flag, lit_b) == res_2` (true) are jointly satisfiable.
        let call_a = make_call_identity(&lit_a, res_1);
        let call_b = make_call_identity(&lit_b, res_2);
        let res_1_false = Proposition::Equal(
            ScalarTerm::value(
                res_1,
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            ),
            ScalarTerm::Boolean(false),
        );
        let res_2_true = Proposition::Equal(
            ScalarTerm::value(
                res_2,
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            ),
            ScalarTerm::Boolean(true),
        );
        assert!(has_concrete_scalar_model(
            &tables,
            &[&call_a, &call_b, &res_1_false, &res_2_true],
            &[]
        ));

        // Negative: identical calls `bytes_equal(flag, lit_a) == res_1` and
        // `bytes_equal(flag, lit_a) == res_2` cannot yield `res_1 == false` and
        // `res_2 == true` because of congruence.
        let call_a_dup = make_call_identity(&lit_a, res_2);
        assert!(
            !has_concrete_scalar_model(
                &tables,
                &[&call_a, &call_a_dup, &res_1_false, &res_2_true],
                &[]
            ),
            "conflicting results for congruent DeclarationIdentity calls must be rejected"
        );

        // Exercise every prefix, including the changes of match subject.
        // Calling the model directly requires success without proof search.
        let mut cascade = Vec::new();
        let mut parent = None;
        for index in 0..30u64 {
            let result = ValueId::new(index + 10).unwrap();
            let literal = StructuralCaseSubject::new(PlaceId::new(10 + index).unwrap(), Vec::new());
            cascade.push(make_call_identity(&literal, result));
            let flag = |expected| {
                Proposition::Equal(
                    ScalarTerm::value(
                        result,
                        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                    ),
                    ScalarTerm::Boolean(expected),
                )
            };
            let mode = |raw| Proposition::StructuralCaseMembership {
                subject: flag_subject.clone(),
                case: semantic_vocabulary::StructuralCaseId::new(raw).unwrap(),
            };
            let current = index / 10 + 1;
            cascade.push(Proposition::Conjunction(vec![mode(current), flag(true)]));
            let assumptions: Vec<_> = cascade.iter().collect();
            parent = Some(
                super::find_concrete_scalar_model(
                    &tables,
                    &assumptions,
                    &[],
                    &[index as usize * 2 + 1],
                    parent.as_ref(),
                )
                .expect("reachable call arm"),
            );
            cascade.pop();
            cascade.push(Proposition::Disjunction(vec![
                flag(false),
                mode(current % 3 + 1),
                mode((current + 1) % 3 + 1),
            ]));
        }
        let integer = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let scalar = ScalarType::Integer(integer);
        let literal = ScalarTerm::Integer {
            scalar_type: integer,
            value: IntegerValue::Unsigned(7),
        };
        let mut equal_arguments = vec![res_1_false.clone(), res_2_true.clone()];
        for (result, argument) in [(res_1, 3), (res_2, 4)] {
            let term = ScalarTerm::value(ValueId::new(argument).unwrap(), scalar);
            let mut call = make_call_identity(&lit_a, result);
            let Proposition::DeclarationIdentity(identity) = &mut call else {
                unreachable!()
            };
            identity.values[1] = ClauseValue {
                carrier: ClauseCarrier::Scalar(scalar),
                operand: ClauseOperand::Scalar(term.clone()),
            };
            equal_arguments.push(call);
            equal_arguments.push(Proposition::Equal(term, literal.clone()));
        }
        let context = super::PropositionContext::default();
        let mut activity = crate::ProofSearchActivity::default();
        let mut prover = crate::prove::Prover::new(
            &context,
            &equal_arguments,
            &[],
            &tables.values,
            &mut activity,
        );
        assert!(!prover.has_reachable_scalar_model());
        prover.recycle_scratch();
        for (second, expected) in [(call_b, true), (call_a_dup, false)] {
            let assumptions = [
                call_a.clone(),
                second,
                res_1_false.clone(),
                res_2_true.clone(),
            ];
            let mut activity = crate::ProofSearchActivity::default();
            let mut prover = crate::prove::Prover::new(
                &context,
                &assumptions,
                &[],
                &tables.values,
                &mut activity,
            );
            assert_eq!(prover.has_reachable_scalar_model(), expected);
            assert!(!prover.has_speculative_scalar_counterexample(&res_2_true));
            prover.recycle_scratch();
        }

        // Negative (fail closed): structural non-scalar DeclarationIdentity must
        // return false so the full prover runs.
        let structural_eq = Proposition::DeclarationIdentity(ClauseIdentity {
            values: vec![
                ClauseValue {
                    carrier: ClauseCarrier::Structural(slice_type),
                    operand: ClauseOperand::Input(lit_a),
                },
                ClauseValue {
                    carrier: ClauseCarrier::Structural(slice_type),
                    operand: ClauseOperand::Input(lit_b),
                },
            ],
            left: 0,
            right: 1,
        });
        assert!(
            !has_concrete_scalar_model(&tables, &[&structural_eq], &[]),
            "non-scalar structural DeclarationIdentity must fail closed"
        );
    }

    #[test]
    fn nested_choices_are_undone_with_their_parent_arm() {
        let pin = |raw, value| Proposition::Equal(flag(raw), ScalarTerm::Boolean(value));
        let choice = Proposition::Disjunction(vec![
            Proposition::Conjunction(vec![
                pin(1, true),
                Proposition::Disjunction(vec![pin(1, false), pin(2, true)]),
                Proposition::Disjunction(vec![pin(1, false), pin(2, false)]),
            ]),
            Proposition::Conjunction(vec![pin(1, true), pin(2, false)]),
        ]);
        assert!(
            super::find_concrete_scalar_model(
                &MachineTables::default(),
                &[&choice],
                &[],
                &[],
                None
            )
            .is_some()
        );
    }

    #[test]
    fn nested_pipeline_guards_follow_only_the_selected_mode() {
        use semantic_vocabulary::{PlaceId, StructuralCaseId, StructuralCaseSubject};
        let tables = MachineTables::default();
        let pin = |raw, value| Proposition::Equal(flag(raw), ScalarTerm::Boolean(value));
        let mode = |raw| Proposition::StructuralCaseMembership {
            subject: StructuralCaseSubject::new(PlaceId::new(1).unwrap(), Vec::new()),
            case: StructuralCaseId::new(raw).unwrap(),
        };
        let mut formulas = vec![mode(3)];
        for index in 0..24 {
            let operand = 10 + index;
            let result = 50 + index;
            formulas.push(Proposition::Disjunction(vec![
                Proposition::Conjunction(vec![mode(1), pin(result, false)]),
                Proposition::Conjunction(vec![mode(2), pin(result, false)]),
                Proposition::Conjunction(vec![
                    mode(3),
                    pin(result, true),
                    Proposition::Disjunction(vec![
                        Proposition::Conjunction(vec![
                            pin(operand, index % 3 == 0),
                            pin(100 + index, true),
                        ]),
                        Proposition::Conjunction(vec![
                            pin(operand, index % 3 == 0),
                            pin(100 + index, false),
                        ]),
                    ]),
                ]),
            ]));
        }
        let mut assumptions: Vec<_> = formulas.iter().collect();
        let start = std::time::Instant::now();
        let witness = super::find_concrete_scalar_model(&tables, &assumptions, &[], &[], None)
            .expect("nested guards admit a pipeline witness");
        assert!(start.elapsed() < std::time::Duration::from_millis(5));
        let conflict = pin(10, false);
        assumptions.push(&conflict);
        assert!(
            super::find_concrete_scalar_model(&tables, &assumptions, &[], &[], Some(&witness))
                .is_none()
        );
    }

    #[test]
    fn mrv_disjunction_solver_and_witness_inheritance_handle_cascading_arms_and_reject_impossible()
    {
        use super::find_concrete_scalar_model;
        use semantic_vocabulary::{PlaceId, ScalarType, StructuralCaseId, StructuralCaseSubject};

        let tables = MachineTables::default();
        let mode_subject = StructuralCaseSubject::new(PlaceId::new(1).unwrap(), Vec::new());
        let case_status = StructuralCaseId::new(1).unwrap();
        let case_bench = StructuralCaseId::new(2).unwrap();
        let case_qualify = StructuralCaseId::new(3).unwrap();
        let is_status = ValueId::new(1).unwrap();
        let is_bench = ValueId::new(2).unwrap();
        let is_qualify = ValueId::new(3).unwrap();
        let eq_flag = |raw: u64| ValueId::new(raw).unwrap();

        let bool_eq = |value: ValueId, flag: bool| {
            Proposition::Equal(
                ScalarTerm::value(
                    value,
                    ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                ),
                ScalarTerm::Boolean(flag),
            )
        };
        let mode_is = |case: StructuralCaseId| Proposition::StructuralCaseMembership {
            subject: mode_subject.clone(),
            case,
        };

        // Three interdependent sum-type match invariants (`is_status`, `is_bench`,
        // `is_qualify`) in an order that causes blind greedy forward picking to
        // fail when `is_qualify == true` is pinned.
        let inv_status = Proposition::Disjunction(vec![
            Proposition::Conjunction(vec![mode_is(case_status), bool_eq(is_status, true)]),
            Proposition::Conjunction(vec![mode_is(case_bench), bool_eq(is_status, false)]),
            Proposition::Conjunction(vec![mode_is(case_qualify), bool_eq(is_status, false)]),
        ]);
        let inv_bench = Proposition::Disjunction(vec![
            Proposition::Conjunction(vec![mode_is(case_status), bool_eq(is_bench, false)]),
            Proposition::Conjunction(vec![mode_is(case_bench), bool_eq(is_bench, true)]),
            Proposition::Conjunction(vec![mode_is(case_qualify), bool_eq(is_bench, false)]),
        ]);
        let inv_qualify = Proposition::Disjunction(vec![
            Proposition::Conjunction(vec![mode_is(case_status), bool_eq(is_qualify, false)]),
            Proposition::Conjunction(vec![mode_is(case_bench), bool_eq(is_qualify, false)]),
            Proposition::Conjunction(vec![mode_is(case_qualify), bool_eq(is_qualify, true)]),
        ]);

        // Add 12 cascading fallthrough disjunctions plus arm 13 (`is_qualify && eq_13`).
        let mut owned_props: Vec<Proposition> = vec![inv_status, inv_bench, inv_qualify];
        for flag_raw in 10..16u64 {
            owned_props.push(Proposition::Disjunction(vec![
                bool_eq(is_status, false),
                bool_eq(eq_flag(flag_raw), false),
            ]));
        }
        for flag_raw in 16..22u64 {
            owned_props.push(Proposition::Disjunction(vec![
                bool_eq(is_bench, false),
                bool_eq(eq_flag(flag_raw), false),
            ]));
        }
        owned_props.push(bool_eq(is_qualify, true));
        owned_props.push(bool_eq(eq_flag(30), true));
        let arm_13_refs: Vec<&Proposition> = owned_props.iter().collect();

        // Positive: MRV unit propagation solves `inv_qualify -> mode=Qualify ->
        // is_status=false, is_bench=false` and produces a concrete witness.
        let witness_13 =
            find_concrete_scalar_model(&tables, &arm_13_refs, &[], &[arm_13_refs.len() - 1], None)
                .expect("reachable cascading arm must produce a validated witness");

        // Positive (dominator witness inheritance): child arm 14 adds fallthrough
        // `is_qualify == false || eq_30 == false` and new seed `eq_31 == true`,
        // inheriting `witness_13` with a 1-variable flip of `eq_30`.
        let mut child_props = owned_props.clone();
        child_props.pop(); // remove `eq_30 == true`
        child_props.push(Proposition::Disjunction(vec![
            bool_eq(is_qualify, false),
            bool_eq(eq_flag(30), false),
        ]));
        child_props.push(bool_eq(eq_flag(31), true));
        let child_refs: Vec<&Proposition> = child_props.iter().collect();
        assert!(
            find_concrete_scalar_model(
                &tables,
                &child_refs,
                &[],
                &[child_refs.len() - 1],
                Some(&witness_13),
            )
            .is_some(),
            "child arm must inherit parent witness and pass verify_all"
        );

        // Negative: genuinely contradictory arm (`is_status == true && is_qualify == true`)
        // MUST be rejected even when given a parent witness.
        let mut impossible_props = owned_props;
        impossible_props.push(bool_eq(is_status, true));
        let impossible_refs: Vec<&Proposition> = impossible_props.iter().collect();
        assert!(
            find_concrete_scalar_model(
                &tables,
                &impossible_refs,
                &[],
                &[impossible_refs.len() - 1],
                Some(&witness_13),
            )
            .is_none(),
            "contradictory cascading disjunction must return None even with parent witness"
        );
    }

    #[test]
    fn repeated_pure_call_cannot_change_boolean_result() {
        assert_eq!(
            warning_count_with_equation(
                r#"
machine check(flag: u64) -> bool8 reaches none { flag == 1u64 }
machine entry(flag: u64) -> u64 {
    let first: bool8 = check(flag);
    let second: bool8 = check(flag);
    transition {
        first -> 1u64,
        second -> 2u64,
        _ -> 0u64
    }
}
"#,
                Some(1)
            ),
            1
        );
    }

    #[test]
    fn thirty_reachable_mode_and_call_arms_have_no_warnings() {
        use std::fmt::Write;
        let mut source = String::from(
            r#"
data Mode [copy] { case Status; case Bench; case Qualify; }
machine equal(flag: u64, key: u64) -> bool8 reaches none { flag == key }
machine entry(mode: Mode, flag: u64) -> u64 {
    let status: bool8 = match mode { Mode::Status -> true, Mode::Bench -> false, Mode::Qualify -> false };
    let bench: bool8 = match mode { Mode::Status -> false, Mode::Bench -> true, Mode::Qualify -> false };
    let qualify: bool8 = match mode { Mode::Status -> false, Mode::Bench -> false, Mode::Qualify -> true };
    let choice: u64 = match {
"#,
        );
        for index in 0..30 {
            let mode = ["status", "bench", "qualify"][index / 10];
            writeln!(source, "{mode} && equal(flag, {index}u64) -> {index}u64,").unwrap();
        }
        source.push_str("_ -> 30u64 }; choice }");
        assert_eq!(warning_count_with_equation(&source, Some(2)), 0);
    }

    fn warning_count(source: &str) -> usize {
        warning_count_with_equation(source, None)
    }

    fn warning_count_with_equation(source: &str, arity: Option<u64>) -> usize {
        let mut input = crate::test_pipeline::lower_entry_with_core(source);
        // Plain helper calls have no selected-member equation. Supply
        // the Stage 06 AppliedOperation input over the callee formals.
        if let Some(arity) = arity {
            use semantic_vocabulary::{
                ClauseCarrier, ClauseDeclaration, ClauseIdentity, ClauseOperand, ClauseValue,
            };
            let entry = input
                .module
                .machines
                .iter()
                .max_by_key(|body| body.blocks.len())
                .unwrap();
            let tables = input.tables.machines.get_mut(entry.id).unwrap();
            let terminal_check_tables::edges::Callee::Declared(
                semantic_vocabulary::TargetMachineCallable::Machine(callee),
            ) = tables.invocations.iter().next().unwrap().1.callee
            else {
                panic!("expected declared call")
            };
            let integer = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
            let scalar = |raw, ty| ClauseValue {
                carrier: ClauseCarrier::Scalar(ty),
                operand: ClauseOperand::Scalar(ScalarTerm::value(ValueId::new(raw).unwrap(), ty)),
            };
            let mut values: Vec<_> = (1..=arity).map(|raw| scalar(raw, integer)).collect();
            values.push(ClauseValue {
                carrier: ClauseCarrier::Scalar(ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                )),
                operand: ClauseOperand::Application {
                    declaration: ClauseDeclaration::selected("test", "check", "check"),
                    arguments: (0..arity as u32).collect(),
                },
            });
            values.push(scalar(
                arity + 1,
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            ));
            tables
                .applied_operations
                .push(terminal_check_tables::AppliedOperation {
                    callee,
                    site: None,
                    statement: Proposition::DeclarationIdentity(ClauseIdentity {
                        values,
                        left: arity as u32,
                        right: arity as u32 + 1,
                    }),
                });
        }
        let checked =
            crate::discharge(&mut input, &mut crate::ProofSearchActivity::default()).unwrap();
        let machine = input
            .module
            .machines
            .iter()
            .max_by_key(|body| body.blocks.len())
            .expect("entry machine");
        let tables = input.tables.machines.get(machine.id).expect("tables");
        let sources = input.sources.get(machine.id).expect("sources");
        if arity == Some(2) {
            let graph = super::Graph::new(machine.id, machine, tables).unwrap();
            let mut knowledge = super::KnowledgeIndex::new(&graph, tables).unwrap();
            let mut cache = super::WitnessCache::new(graph.block_count());
            let mut witnessed = 0;
            let started = std::time::Instant::now();
            for branch in &sources.branches {
                let Some((known, seeds)) = knowledge
                    .narrowed_borrowed_for_block_entry(
                        &graph,
                        tables,
                        machine.id,
                        super::Construct::Obligation(super::ObligationId::new(1).unwrap()),
                        branch.block,
                    )
                    .unwrap()
                else {
                    continue;
                };
                let parent = cache.lookup_dominating(&graph, branch.decided_in);
                let witness = super::find_concrete_scalar_model(
                    tables,
                    &known.assumptions,
                    &known.axioms,
                    &seeds,
                    parent,
                )
                .unwrap_or_else(|| panic!("missing witness for {:?}", branch.block));
                cache.record(branch.block, branch.decided_in, witness);
                witnessed += 1;
            }
            eprintln!("{witnessed} witnesses in {:?}", started.elapsed());
            assert!(witnessed >= 30);
        }
        let warnings = checked
            .machines
            .get(machine.id)
            .expect("checked machine")
            .branch_warnings
            .materialize(
                machine,
                tables,
                &sources.branches,
                &mut crate::ProofSearchActivity::default(),
            );
        warnings.len()
    }

    #[test]
    fn chained_guards_warn_only_on_the_repeated_arm() {
        use std::fmt::Write;
        let mut source = String::from(
            "machine entry(group: u64, scoped: bool8) -> u64 { let guard0: bool8 = !scoped;",
        );
        for index in 0..25 {
            let operator = if index % 2 == 0 { "||" } else { "&&" };
            writeln!(
                source,
                "let guard{}: bool8 = guard{index} {operator} (group < {}u64);",
                index + 1,
                index + 1
            )
            .unwrap();
        }
        source.push_str("transition { guard25 -> 1u64, guard25 -> 2u64, _ -> 0u64 } }");
        assert_eq!(warning_count(&source), 1);
    }

    #[test]
    fn unreachable_cascading_branch_still_emits_warning_through_analysis() {
        let count = warning_count(
            r#"
data Mode [copy] {
    case Status;
    case Bench;
    case Qualify;
}

machine entry(mode: Mode) -> u64
    requires !(mode in Mode::Qualify)
{
    let is_status: bool8 = match mode {
        Mode::Status -> true,
        Mode::Bench -> false,
        Mode::Qualify -> false
    };
    let is_qualify: bool8 = match mode {
        Mode::Status -> false,
        Mode::Bench -> false,
        Mode::Qualify -> true
    };
    transition {
        is_qualify -> 99u64,
        is_status -> 1u64,
        _ -> 2u64
    }
}
"#,
        );
        assert_eq!(
            count, 1,
            "exactly the ruled-out `is_qualify` arm must emit an unreachable-branch warning (and reachable sibling arms must not)"
        );
    }
}
