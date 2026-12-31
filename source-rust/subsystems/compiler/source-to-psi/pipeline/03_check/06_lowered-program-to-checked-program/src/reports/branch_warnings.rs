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
        activity: &mut ProofSearchActivity,
    ) -> Option<&[KnowledgeId]> {
        let PointRefutation {
            point,
            rows: cached,
            full_checked,
        } = &mut self.points[index];
        if cached.is_none() {
            #[cfg(test)]
            {
                self.searches += 1;
            }
            let (rows, is_full) = refutation_entry(
                self.context,
                self.graph,
                self.tables,
                self.machine,
                block,
                *point,
                knowledge,
                activity,
            );
            *cached = Some(rows);
            *full_checked = is_full;
        }
        cached.as_ref().and_then(|rows| rows.as_deref())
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
            let Some(rows) = self.refuted_entry(entry, branch.block, knowledge_ref, activity)
            else {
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
    activity: &mut ProofSearchActivity,
) -> (Option<Vec<KnowledgeId>>, bool) {
    let Some(probe) = ObligationId::new(1) else {
        return (None, false);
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
            Ok(Some((known, seed_positions))) => (
                refutation_from_borrowed_hypotheses(
                    context,
                    tables,
                    machine,
                    probe,
                    known,
                    &seed_positions,
                    activity,
                ),
                false,
            ),
            Ok(None) => (None, false),
            Err(_) => (None, false),
        }
    } else {
        let Some(known) = hypotheses(graph, tables, machine, probe, point).ok() else {
            return (None, true);
        };
        (
            refutation_from_hypotheses(context, tables, probe, known, activity),
            true,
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
        refutation_from_borrowed_hypotheses(context, tables, machine, probe, known, &[], activity)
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

/// Validates a `DeclarationIdentity` pure-call equation (`f(args..) == result`)
/// and extracts its declaration, argument operands, and scalar result term.
/// Non-scalar or structural identities fail closed (`None`).
struct CallApplicationFact<'a> {
    declaration: semantic_vocabulary::ClauseDeclaration,
    values: &'a [semantic_vocabulary::ClauseValue],
    arguments: &'a [u32],
    result: &'a ScalarTerm,
}

enum CallArgumentOperand<'a> {
    Input(&'a semantic_vocabulary::StructuralCaseSubject),
    Scalar(&'a ScalarTerm),
}

fn extract_call_argument_operand(
    operand: &semantic_vocabulary::ClauseOperand,
) -> Option<CallArgumentOperand<'_>> {
    use semantic_vocabulary::ClauseOperand;
    match operand {
        ClauseOperand::Input(subject) => Some(CallArgumentOperand::Input(subject)),
        ClauseOperand::Scalar(term) => Some(CallArgumentOperand::Scalar(term)),
        ClauseOperand::ProjectedInput(_)
        | ClauseOperand::Formal(_)
        | ClauseOperand::Application { .. }
        | ClauseOperand::MathematicalApplication { .. }
        | ClauseOperand::FloatMeaning(_)
        | ClauseOperand::ByteContents(_)
        | ClauseOperand::Construction { .. }
        | ClauseOperand::CaseTest { .. } => None,
    }
}

fn extract_call_application(
    identity: &semantic_vocabulary::ClauseIdentity,
) -> Option<CallApplicationFact<'_>> {
    use semantic_vocabulary::{ClauseCarrier, ClauseOperand};
    identity.validate().ok()?;
    for (application_side, result_side) in [
        (identity.left, identity.right),
        (identity.right, identity.left),
    ] {
        let application_value = identity.values.get(application_side as usize)?;
        let result_value = identity.values.get(result_side as usize)?;
        let ClauseOperand::Application {
            declaration,
            arguments,
        } = &application_value.operand
        else {
            continue;
        };
        let ClauseCarrier::Scalar(_) = result_value.carrier else {
            continue;
        };
        let ClauseOperand::Scalar(result) = &result_value.operand else {
            continue;
        };
        if !arguments.iter().all(|&argument_index| {
            identity
                .values
                .get(argument_index as usize)
                .is_some_and(|value| extract_call_argument_operand(&value.operand).is_some())
        }) {
            return None;
        }
        return Some(CallApplicationFact {
            declaration: *declaration,
            values: &identity.values,
            arguments,
            result,
        });
    }
    None
}

fn proposition_contains_declaration_identity(proposition: &Proposition) -> bool {
    let mut stack = vec![proposition];
    while let Some(node) = stack.pop() {
        match node {
            Proposition::DeclarationIdentity(_) => return true,
            Proposition::Conjunction(parts) | Proposition::Disjunction(parts) => {
                stack.extend(parts.iter());
            }
            Proposition::Implication {
                premise,
                conclusion,
            } => {
                stack.push(premise);
                stack.push(conclusion);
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
    false
}

fn collect_call_identities_and_strip<'a>(
    proposition: &'a Proposition,
    calls: &mut Vec<CallApplicationFact<'a>>,
    out: &mut Vec<Proposition>,
) -> bool {
    match proposition {
        Proposition::Conjunction(parts) => parts
            .iter()
            .all(|part| collect_call_identities_and_strip(part, calls, out)),
        Proposition::DeclarationIdentity(identity) => {
            let Some(fact) = extract_call_application(identity) else {
                return false;
            };
            calls.push(fact);
            true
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
        | Proposition::ModelSpecificWritten { .. } => {
            if proposition_contains_declaration_identity(proposition) {
                return false;
            }
            out.push(proposition.clone());
            true
        }
    }
}

fn scalar_literals_provably_distinct(left: &ScalarTerm, right: &ScalarTerm) -> bool {
    if let (ScalarTerm::Boolean(left_flag), ScalarTerm::Boolean(right_flag)) = (left, right) {
        return left_flag != right_flag;
    }
    if let (
        ScalarTerm::Integer {
            scalar_type: left_integer,
            value: left_value,
        },
        ScalarTerm::Integer {
            scalar_type: right_integer,
            value: right_value,
        },
    ) = (left, right)
        && left_integer == right_integer
    {
        return left_integer
            .compare(*left_value, *right_value)
            .is_some_and(|ordering| ordering != std::cmp::Ordering::Equal);
    }
    false
}

fn proposition_mentions_structural_case(proposition: &Proposition) -> bool {
    match proposition {
        Proposition::StructuralCaseMembership { .. } => true,
        Proposition::Conjunction(parts) | Proposition::Disjunction(parts) => {
            parts.iter().any(proposition_mentions_structural_case)
        }
        Proposition::Implication {
            premise,
            conclusion,
        } => {
            proposition_mentions_structural_case(premise)
                || proposition_mentions_structural_case(conclusion)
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
    }
}

fn structural_case_paths_conflict(
    first_subject: &semantic_vocabulary::StructuralCaseSubject,
    first_case: semantic_vocabulary::StructuralCaseId,
    second_subject: &semantic_vocabulary::StructuralCaseSubject,
) -> bool {
    if first_subject.root() != second_subject.root() {
        return false;
    }
    let first_path = first_subject.path();
    let second_path = second_subject.path();
    second_path.len() > first_path.len()
        && second_path[..first_path.len()] == *first_path
        && matches!(
            second_path[first_path.len()],
            semantic_vocabulary::CanonicalStructuralPathSegment::Case(selected_case)
                if selected_case != first_case
        )
}

fn rewrite_structural_cases_to_tags(
    proposition: &Proposition,
    pinned_cases: &[(
        semantic_vocabulary::StructuralCaseSubject,
        semantic_vocabulary::StructuralCaseId,
    )],
    subjects: &mut Vec<(
        semantic_vocabulary::StructuralCaseSubject,
        semantic_vocabulary::ValueId,
    )>,
    next_raw_id: &mut u64,
    tag_integer: semantic_vocabulary::IntegerType,
) -> Option<Proposition> {
    let tag_scalar = semantic_vocabulary::ScalarType::Integer(tag_integer);
    match proposition {
        Proposition::StructuralCaseMembership { subject, case } => {
            if let Some((_, pinned_case)) = pinned_cases
                .iter()
                .find(|(known_subject, _)| known_subject == subject)
            {
                return Some(if pinned_case == case {
                    Proposition::Truth
                } else {
                    Proposition::Falsehood
                });
            }
            if pinned_cases.iter().any(|(known_subject, known_case)| {
                structural_case_paths_conflict(known_subject, *known_case, subject)
            }) {
                return Some(Proposition::Falsehood);
            }
            let tag_id = if let Some((_, existing_id)) = subjects
                .iter()
                .find(|(known_subject, _)| known_subject == subject)
            {
                *existing_id
            } else {
                let allocated = semantic_vocabulary::ValueId::new(*next_raw_id)?;
                *next_raw_id = next_raw_id.checked_add(1)?;
                subjects.push((subject.clone(), allocated));
                allocated
            };
            let literal = ScalarTerm::integer(
                tag_integer,
                semantic_vocabulary::IntegerValue::Unsigned(case.get().into()),
            )
            .ok()?;
            Some(Proposition::Equal(
                ScalarTerm::value(tag_id, tag_scalar),
                literal,
            ))
        }
        Proposition::Conjunction(parts) => {
            let mut simplified = Vec::with_capacity(parts.len());
            for part in parts {
                let rewritten = rewrite_structural_cases_to_tags(
                    part,
                    pinned_cases,
                    subjects,
                    next_raw_id,
                    tag_integer,
                )?;
                if matches!(rewritten, Proposition::Falsehood) {
                    return Some(Proposition::Falsehood);
                }
                if matches!(rewritten, Proposition::Truth) {
                    continue;
                }
                if let Proposition::Conjunction(ref nested) = rewritten {
                    simplified.extend(nested.iter().cloned());
                } else {
                    simplified.push(rewritten);
                }
            }
            Some(if simplified.is_empty() {
                Proposition::Truth
            } else if simplified.len() == 1 {
                simplified.pop().expect("single conjunct")
            } else {
                Proposition::Conjunction(simplified)
            })
        }
        Proposition::Disjunction(arms) => {
            let mut simplified = Vec::with_capacity(arms.len());
            for arm in arms {
                let rewritten = rewrite_structural_cases_to_tags(
                    arm,
                    pinned_cases,
                    subjects,
                    next_raw_id,
                    tag_integer,
                )?;
                if matches!(rewritten, Proposition::Truth) {
                    return Some(Proposition::Truth);
                }
                if matches!(rewritten, Proposition::Falsehood) {
                    continue;
                }
                simplified.push(rewritten);
            }
            Some(if simplified.is_empty() {
                Proposition::Falsehood
            } else if simplified.len() == 1 {
                simplified.pop().expect("single disjunct")
            } else {
                Proposition::Disjunction(simplified)
            })
        }
        Proposition::Implication {
            premise,
            conclusion,
        } => {
            let rewritten_premise = rewrite_structural_cases_to_tags(
                premise,
                pinned_cases,
                subjects,
                next_raw_id,
                tag_integer,
            )?;
            let rewritten_conclusion = rewrite_structural_cases_to_tags(
                conclusion,
                pinned_cases,
                subjects,
                next_raw_id,
                tag_integer,
            )?;
            if matches!(rewritten_premise, Proposition::Falsehood)
                || matches!(rewritten_conclusion, Proposition::Truth)
            {
                return Some(Proposition::Truth);
            }
            if matches!(rewritten_premise, Proposition::Truth) {
                return Some(rewritten_conclusion);
            }
            Some(Proposition::Implication {
                premise: Box::new(rewritten_premise),
                conclusion: Box::new(rewritten_conclusion),
            })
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
        | Proposition::ModelSpecificWritten { .. } => Some(proposition.clone()),
    }
}

/// Checks concrete reachability of hypotheses containing pure-call
/// `DeclarationIdentity` facts by Ackermannizing call congruence into pure
/// scalar implications and delegating 100% of scalar evaluation and guided
/// model search to `Prover::has_reachable_scalar_model` (`counterexample::guided`).
/// Fails closed (`false`) on any non-scalar or unsupported `DeclarationIdentity`.
pub(crate) fn has_call_counterexample(
    values: crate::known::ProofValues<'_>,
    assumptions: &[&Proposition],
    axioms: &[&Proposition],
    goal: &Proposition,
) -> bool {
    if !matches!(goal, Proposition::Falsehood) {
        return false;
    }
    let mut calls: Vec<CallApplicationFact<'_>> = Vec::new();
    let mut scalar_assumptions: Vec<Proposition> = Vec::with_capacity(assumptions.len());
    let mut scalar_axioms: Vec<Proposition> = Vec::with_capacity(axioms.len());
    for &proposition in assumptions {
        if !collect_call_identities_and_strip(proposition, &mut calls, &mut scalar_assumptions) {
            return false;
        }
    }
    for &proposition in axioms {
        if !collect_call_identities_and_strip(proposition, &mut calls, &mut scalar_axioms) {
            return false;
        }
    }

    // Emit Ackermann congruence constraints for pairs of calls to the same
    // declaration whose arguments are not already syntactically distinct inputs
    // or distinct closed scalar literals.
    for (index, left_call) in calls.iter().enumerate() {
        for right_call in &calls[..index] {
            if left_call.declaration != right_call.declaration
                || left_call.arguments.len() != right_call.arguments.len()
            {
                continue;
            }
            let mut distinct = false;
            let mut scalar_guards: Vec<Proposition> = Vec::new();
            for (&left_index, &right_index) in
                left_call.arguments.iter().zip(right_call.arguments.iter())
            {
                let (Some(left_operand), Some(right_operand)) = (
                    left_call
                        .values
                        .get(left_index as usize)
                        .and_then(|value| extract_call_argument_operand(&value.operand)),
                    right_call
                        .values
                        .get(right_index as usize)
                        .and_then(|value| extract_call_argument_operand(&value.operand)),
                ) else {
                    return false;
                };
                match (left_operand, right_operand) {
                    (
                        CallArgumentOperand::Input(left_input),
                        CallArgumentOperand::Input(right_input),
                    ) => {
                        if left_input != right_input {
                            distinct = true;
                            break;
                        }
                    }
                    (
                        CallArgumentOperand::Scalar(left_scalar),
                        CallArgumentOperand::Scalar(right_scalar),
                    ) => {
                        if left_scalar.scalar_type() != right_scalar.scalar_type() {
                            distinct = true;
                            break;
                        }
                        if scalar_literals_provably_distinct(left_scalar, right_scalar) {
                            distinct = true;
                            break;
                        }
                        if left_scalar != right_scalar {
                            scalar_guards.push(Proposition::Equal(
                                left_scalar.clone(),
                                right_scalar.clone(),
                            ));
                        }
                    }
                    (CallArgumentOperand::Input(_), CallArgumentOperand::Scalar(_))
                    | (CallArgumentOperand::Scalar(_), CallArgumentOperand::Input(_)) => {
                        distinct = true;
                        break;
                    }
                }
            }
            if distinct {
                continue;
            }
            if left_call.result.scalar_type() != right_call.result.scalar_type() {
                return false;
            }
            let result_equality =
                Proposition::Equal(left_call.result.clone(), right_call.result.clone());
            if scalar_guards.is_empty() {
                scalar_assumptions.push(result_equality);
            } else {
                let premise = if scalar_guards.len() == 1 {
                    scalar_guards.pop().expect("single guard")
                } else {
                    Proposition::Conjunction(scalar_guards)
                };
                scalar_assumptions.push(Proposition::Implication {
                    premise: Box::new(premise),
                    conclusion: Box::new(result_equality),
                });
            }
        }
    }

    // Simplify top-level pinned `StructuralCaseMembership` facts and lower any
    // remaining structural cases (including inside disjunctions) to fresh `u64`
    // tag variables so the unified guided scalar solver handles sum-type
    // invariants directly and without redundant dead-arm branching.
    if scalar_assumptions
        .iter()
        .chain(scalar_axioms.iter())
        .any(proposition_mentions_structural_case)
    {
        let mut pinned_cases: Vec<(
            semantic_vocabulary::StructuralCaseSubject,
            semantic_vocabulary::StructuralCaseId,
        )> = Vec::new();
        for proposition in scalar_assumptions.iter().chain(scalar_axioms.iter()) {
            if let Proposition::StructuralCaseMembership { subject, case } = proposition {
                if let Some((_, existing_case)) = pinned_cases
                    .iter()
                    .find(|(known_subject, _)| known_subject == subject)
                {
                    if existing_case != case {
                        return false;
                    }
                } else {
                    pinned_cases.push((subject.clone(), *case));
                }
            }
        }
        for (outer_subject, outer_case) in &pinned_cases {
            if pinned_cases.iter().any(|(inner_subject, _)| {
                structural_case_paths_conflict(outer_subject, *outer_case, inner_subject)
            }) {
                return false;
            }
        }
        let mut highest_id = values.count() as u64;
        for proposition in scalar_assumptions.iter().chain(scalar_axioms.iter()) {
            proposition.visit_value_ids(|value_id| {
                highest_id = highest_id.max(value_id.get());
            });
        }
        let Ok(tag_integer) =
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
        else {
            return false;
        };
        let tag_scalar = semantic_vocabulary::ScalarType::Integer(tag_integer);
        let Some(mut next_raw_id) = highest_id.checked_add(1) else {
            return false;
        };
        let mut case_subjects = Vec::new();
        let mut rewritten_assumptions = Vec::with_capacity(scalar_assumptions.len());
        for proposition in &scalar_assumptions {
            let Some(rewritten) = rewrite_structural_cases_to_tags(
                proposition,
                &pinned_cases,
                &mut case_subjects,
                &mut next_raw_id,
                tag_integer,
            ) else {
                return false;
            };
            if matches!(rewritten, Proposition::Falsehood) {
                return false;
            }
            if matches!(rewritten, Proposition::Truth) {
                continue;
            }
            if let Proposition::Conjunction(ref parts) = rewritten {
                rewritten_assumptions.extend(parts.iter().cloned());
            } else {
                rewritten_assumptions.push(rewritten);
            }
        }
        scalar_assumptions = rewritten_assumptions;
        let mut rewritten_axioms = Vec::with_capacity(scalar_axioms.len());
        for proposition in &scalar_axioms {
            let Some(rewritten) = rewrite_structural_cases_to_tags(
                proposition,
                &pinned_cases,
                &mut case_subjects,
                &mut next_raw_id,
                tag_integer,
            ) else {
                return false;
            };
            if matches!(rewritten, Proposition::Falsehood) {
                return false;
            }
            if matches!(rewritten, Proposition::Truth) {
                continue;
            }
            if let Proposition::Conjunction(ref parts) = rewritten {
                rewritten_axioms.extend(parts.iter().cloned());
            } else {
                rewritten_axioms.push(rewritten);
            }
        }
        scalar_axioms = rewritten_axioms;
        if case_subjects.len() > 1 {
            let Ok(zero_literal) = ScalarTerm::integer(
                tag_integer,
                semantic_vocabulary::IntegerValue::Unsigned(0u64.into()),
            ) else {
                return false;
            };
            for (outer_subject, outer_id) in &case_subjects {
                let outer_path = outer_subject.path();
                for (inner_subject, inner_id) in &case_subjects {
                    if inner_subject.root() != outer_subject.root() {
                        continue;
                    }
                    let inner_path = inner_subject.path();
                    if inner_path.len() > outer_path.len()
                        && inner_path[..outer_path.len()] == *outer_path
                        && let semantic_vocabulary::CanonicalStructuralPathSegment::Case(
                            selected_case,
                        ) = inner_path[outer_path.len()]
                    {
                        let Ok(selected_literal) = ScalarTerm::integer(
                            tag_integer,
                            semantic_vocabulary::IntegerValue::Unsigned(selected_case.get().into()),
                        ) else {
                            return false;
                        };
                        scalar_assumptions.push(Proposition::Disjunction(vec![
                            Proposition::Equal(
                                ScalarTerm::value(*inner_id, tag_scalar),
                                zero_literal.clone(),
                            ),
                            Proposition::Equal(
                                ScalarTerm::value(*outer_id, tag_scalar),
                                selected_literal,
                            ),
                        ]));
                    }
                }
            }
        }
    }

    // Collect every referenced `(ValueId, ScalarType)` across the reduced
    // scalar hypotheses so `Prover` and `counterexample::guided` have complete
    // value types even when called with an empty `MachineTables::default()`.
    let mut value_pairs: Vec<(
        semantic_vocabulary::ValueId,
        semantic_vocabulary::ScalarType,
    )> = Vec::new();
    let mut max_raw_id = values.count();
    let mut conflict = false;
    let mut note_scalar_type =
        |value_id: semantic_vocabulary::ValueId, scalar_type: semantic_vocabulary::ScalarType| {
            if let Ok(raw) = usize::try_from(value_id.get()) {
                max_raw_id = max_raw_id.max(raw);
            }
            if let Some((_, existing)) = value_pairs
                .iter()
                .find(|(known_id, _)| *known_id == value_id)
            {
                let compatible = *existing == scalar_type
                    || (matches!(existing, semantic_vocabulary::ScalarType::BooleanBits(_))
                        && matches!(scalar_type, semantic_vocabulary::ScalarType::BooleanBits(_)));
                if !compatible {
                    conflict = true;
                }
            } else {
                value_pairs.push((value_id, scalar_type));
            }
        };
    for proposition in scalar_assumptions.iter().chain(scalar_axioms.iter()) {
        proposition.visit_scalar_terms(|term| {
            if let ScalarTerm::Value { id, scalar_type } = term {
                note_scalar_type(*id, *scalar_type);
            }
        });
        proposition.visit_integer_math_terms(|math| {
            if let semantic_vocabulary::IntegerMathTerm::MathValue { source_type, value } = math {
                note_scalar_type(
                    *value,
                    semantic_vocabulary::ScalarType::Integer(*source_type),
                );
            }
        });
    }
    if conflict {
        return false;
    }
    let Ok(context) = PropositionContext::from_value_types(value_pairs.iter().copied()) else {
        return false;
    };
    let mut dense_types: Vec<semantic_vocabulary::ScalarType> = Vec::new();
    let effective_values = if value_pairs
        .iter()
        .all(|(value_id, _)| values.scalar_type(*value_id).is_some())
    {
        values
    } else {
        let placeholder =
            semantic_vocabulary::ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE);
        dense_types.resize(max_raw_id, placeholder);
        for raw_id in 1..=values.count() {
            if let Some(value_id) = semantic_vocabulary::ValueId::new(raw_id as u64)
                && let Some(scalar_type) = values.scalar_type(value_id)
                && raw_id - 1 < dense_types.len()
            {
                dense_types[raw_id - 1] = scalar_type;
            }
        }
        for &(value_id, scalar_type) in &value_pairs {
            if let Ok(slot_index) = usize::try_from(value_id.get() - 1)
                && slot_index < dense_types.len()
            {
                dense_types[slot_index] = scalar_type;
            }
        }
        crate::known::ProofValues::ScalarTypes(&dense_types)
    };

    let mut activity = ProofSearchActivity::default();
    let prover = prove::Prover::new(
        &context,
        &scalar_assumptions,
        &scalar_axioms,
        effective_values,
        &mut activity,
    )
    .with_skip_call_counterexample();
    prover.has_reachable_scalar_model()
}

#[cfg(test)]
struct ScalarModelWitness;

#[cfg(test)]
fn find_concrete_scalar_model(
    tables: &MachineTables,
    assumptions: &[&Proposition],
    axioms: &[&Proposition],
    _seed_positions: &[usize],
    _parent_witness: Option<&ScalarModelWitness>,
) -> Option<ScalarModelWitness> {
    has_concrete_scalar_model(tables, assumptions, axioms).then_some(ScalarModelWitness)
}

#[cfg(test)]
pub(crate) fn has_concrete_scalar_model(
    tables: &MachineTables,
    assumptions: &[&Proposition],
    axioms: &[&Proposition],
) -> bool {
    has_call_counterexample(
        (&tables.values).into(),
        assumptions,
        axioms,
        &Proposition::Falsehood,
    )
}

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
                    scalar_type: ScalarType::BooleanBits(_),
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
                || result.scalar_type() != second.scalar_type()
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
            let result_type = result.scalar_type();
            let context = PropositionContext::from_value_types(
                [*first_id, *second_id, shared].map(|id| (id, result_type)),
            )
            .ok()?;
            let call = ScalarTerm::value(shared, result_type);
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
    activity: &mut ProofSearchActivity,
) -> Option<Vec<KnowledgeId>> {
    if !seed_positions.is_empty()
        && is_trivially_satisfiable_branch(
            tables,
            &known.assumptions,
            &known.assumption_rows,
            &known.axioms,
            seed_positions,
        )
    {
        return None;
    }
    // Fast-path refutation through the unified `DominatorTrailState` SoA engine.
    if let Some(trail_proof) = activity.scratch.worker().flat.prove(
        context,
        (&tables.values).into(),
        &Proposition::Falsehood,
        prove::PropositionSlice::Borrowed(&known.assumptions),
        prove::PropositionSlice::Borrowed(&known.axioms),
    ) {
        let owned_assumptions: Vec<Proposition> = known
            .assumptions
            .iter()
            .map(|prop| (*prop).clone())
            .collect();
        let owned_axioms: Vec<Proposition> =
            known.axioms.iter().map(|prop| (*prop).clone()).collect();
        if let Some(rows) = verify_refutation(
            context,
            probe,
            &owned_assumptions,
            &owned_axioms,
            known.assumption_rows.clone(),
            trail_proof,
        ) {
            return Some(rows);
        }
    }
    if let Some(rows) = refute_repeated_call(tables, probe, &known, activity) {
        return Some(rows);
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
        return None;
    };
    let owned_assumptions: Vec<Proposition> = known
        .assumptions
        .iter()
        .map(|prop| (*prop).clone())
        .collect();
    let owned_axioms: Vec<Proposition> = known.axioms.iter().map(|prop| (*prop).clone()).collect();
    verify_refutation(
        context,
        probe,
        &owned_assumptions,
        &owned_axioms,
        known.assumption_rows,
        proof,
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
        let tables = MachineTables::default();
        let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let u64_scalar = ScalarType::Integer(u64_ty);
        let x = ScalarTerm::value(ValueId::new(1).unwrap(), u64_scalar);
        let y = ScalarTerm::value(ValueId::new(2).unwrap(), u64_scalar);
        let z = ScalarTerm::value(ValueId::new(3).unwrap(), u64_scalar);
        let lit = |val| ScalarTerm::integer(u64_ty, IntegerValue::Unsigned(val)).unwrap();
        let x_eq_4 = Proposition::Equal(x.clone(), lit(4));
        let y_def = Proposition::Equal(
            y.clone(),
            ScalarTerm::exact_integer_add(u64_ty, x, lit(1)).unwrap(),
        );
        let z_def = Proposition::Equal(
            z.clone(),
            ScalarTerm::exact_integer_add(u64_ty, y, lit(2)).unwrap(),
        );
        let z_is_7 = Proposition::Equal(z.clone(), lit(7));
        let z_is_8 = Proposition::Equal(z, lit(8));
        assert!(has_concrete_scalar_model(
            &tables,
            &[&x_eq_4, &z_is_7],
            &[&y_def, &z_def]
        ));
        assert!(!has_concrete_scalar_model(
            &tables,
            &[&x_eq_4, &z_is_8],
            &[&y_def, &z_def]
        ));
    }

    #[test]
    fn arm_lookahead_checks_signed_endpoints_and_local_equalities() {
        let tables = MachineTables::default();
        let i8_ty = IntegerType::new(IntegerSign::Signed, 8).unwrap();
        let i8_scalar = ScalarType::Integer(i8_ty);
        let x = ScalarTerm::value(ValueId::new(1).unwrap(), i8_scalar);
        let y = ScalarTerm::value(ValueId::new(2).unwrap(), i8_scalar);
        let lit = |val| ScalarTerm::integer(i8_ty, IntegerValue::Signed(val)).unwrap();
        let x_ge_neg10 = Proposition::LessOrEqual(lit(-10), x.clone());
        let x_le_neg5 = Proposition::LessOrEqual(x.clone(), lit(-5));
        let y_eq_x = Proposition::Equal(y.clone(), x);
        let y_lt_neg4 = Proposition::LessThan(y.clone(), lit(-4));
        let y_gt_0 = Proposition::LessThan(lit(0), y);
        assert!(has_concrete_scalar_model(
            &tables,
            &[&x_ge_neg10, &x_le_neg5, &y_eq_x, &y_lt_neg4],
            &[]
        ));
        assert!(!has_concrete_scalar_model(
            &tables,
            &[&x_ge_neg10, &x_le_neg5, &y_eq_x, &y_gt_0],
            &[]
        ));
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

        let result_type = ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE);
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
                            carrier: ClauseCarrier::Scalar(result_type),
                            operand: ClauseOperand::Application {
                                declaration: decl,
                                arguments: vec![0, 1],
                            },
                        },
                        ClauseValue {
                            carrier: ClauseCarrier::Scalar(result_type),
                            operand: ClauseOperand::Scalar(ScalarTerm::value(
                                result_value,
                                result_type,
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
            ScalarTerm::value(res_1, result_type),
            ScalarTerm::Boolean(false),
        );
        let res_2_true = Proposition::Equal(
            ScalarTerm::value(res_2, result_type),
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
                    ScalarTerm::value(result, result_type),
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
            let result_type = input
                .module
                .machine(callee)
                .unwrap()
                .result
                .scalar_ref()
                .unwrap()
                .scalar_type;
            let integer = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
            let scalar = |raw, ty| ClauseValue {
                carrier: ClauseCarrier::Scalar(ty),
                operand: ClauseOperand::Scalar(ScalarTerm::value(ValueId::new(raw).unwrap(), ty)),
            };
            let mut values: Vec<_> = (1..=arity).map(|raw| scalar(raw, integer)).collect();
            values.push(ClauseValue {
                carrier: ClauseCarrier::Scalar(result_type),
                operand: ClauseOperand::Application {
                    declaration: ClauseDeclaration::selected("test", "check", "check"),
                    arguments: (0..arity as u32).collect(),
                },
            });
            values.push(scalar(arity + 1, result_type));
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
