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
        cached.as_ref()?.as_deref()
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
        let mut impossible = Vec::new();
        let tables = self.tables;
        for branch in branches {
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
                impossible.push(ImpossibleArm {
                    block: branch.block,
                    premises,
                });
            }
        }
        if let Some(index) = owned_index {
            activity.scratch.return_knowledge(index);
        }
        impossible
    }
}

/// Refutation search at a branch arm entry. Narrowing to the connected
/// components of the knowledge rows newly introduced at `block` avoids
/// searching unrelated dominating facts that were already present before the
/// branch: if an unrelated component were already contradictory, `refuted_before`
/// would suppress the warning anyway.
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
enum ConcreteValue {
    Bool(bool),
    Signed(i128),
    Unsigned(u128),
}

#[derive(Clone, Copy)]
struct ModelVar<'a> {
    id: Option<semantic_vocabulary::ValueId>,
    opaque: Option<&'a ScalarTerm>,
    scalar_type: semantic_vocabulary::ScalarType,
    assigned: Option<ConcreteValue>,
    min_signed: i128,
    max_signed: i128,
    min_unsigned: u128,
    max_unsigned: u128,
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
        if var.opaque == Some(term) {
            return Some(idx);
        }
    }
    None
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
    opaque_out: &mut Vec<(&'a ScalarTerm, semantic_vocabulary::ScalarType)>,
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
                Proposition::Truth => {}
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
                Proposition::Falsehood
                | Proposition::Atom(_)
                | Proposition::CpuSupports(_)
                | Proposition::DeclarationIdentity(_)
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
                        opaque_out.push((term, *scalar_type));
                    }
                    semantic_vocabulary::ScalarType::Integer(int_type)
                        if int_type.bits().is_some() =>
                    {
                        opaque_out.push((term, *scalar_type));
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
                    opaque_out.push((term, semantic_vocabulary::ScalarType::Integer(*scalar_type)));
                }
                ScalarTerm::BooleanField { width, .. } => {
                    opaque_out.push((term, semantic_vocabulary::ScalarType::BooleanBits(*width)));
                }
                ScalarTerm::StructuralRead {
                    path, scalar_type, ..
                } => {
                    match *scalar_type {
                        semantic_vocabulary::ScalarType::BooleanBits(_) => {
                            opaque_out.push((term, *scalar_type));
                        }
                        semantic_vocabulary::ScalarType::Integer(int_type)
                            if int_type.bits().is_some() =>
                        {
                            opaque_out.push((term, *scalar_type));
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
                            opaque_out.push((term, *scalar_type));
                        }
                        semantic_vocabulary::ScalarType::Integer(int_type)
                            if int_type.bits().is_some() =>
                        {
                            opaque_out.push((term, *scalar_type));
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
                        term,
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

#[derive(Clone)]
struct CaseVar<'a> {
    subject: &'a semantic_vocabulary::StructuralCaseSubject,
    assigned: Option<semantic_vocabulary::StructuralCaseId>,
    observed_cases: Vec<semantic_vocabulary::StructuralCaseId>,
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
        | Proposition::DeclarationIdentity(_)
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
pub(crate) fn has_concrete_scalar_model(
    tables: &MachineTables,
    assumptions: &[&Proposition],
    axioms: &[&Proposition],
) -> bool {
    let fail_collect = || false;
    let mut raw_vars: Vec<(
        semantic_vocabulary::ValueId,
        semantic_vocabulary::ScalarType,
    )> = Vec::new();
    let mut raw_opaque: Vec<(&ScalarTerm, semantic_vocabulary::ScalarType)> = Vec::new();
    let mut raw_cases: Vec<(
        &semantic_vocabulary::StructuralCaseSubject,
        semantic_vocabulary::StructuralCaseId,
    )> = Vec::new();
    for &prop in assumptions {
        if !collect_prop_value_ids(prop, &mut raw_vars, &mut raw_opaque, &mut raw_cases) {
            return fail_collect();
        }
    }
    for &prop in axioms {
        if !collect_prop_value_ids(prop, &mut raw_vars, &mut raw_opaque, &mut raw_cases) {
            return fail_collect();
        }
    }
    let mut case_vars: Vec<CaseVar<'_>> = Vec::new();
    for (subject, case) in raw_cases {
        if let Some(existing) = case_vars.iter_mut().find(|entry| entry.subject == subject) {
            if !existing.observed_cases.contains(&case) {
                existing.observed_cases.push(case);
            }
        } else {
            case_vars.push(CaseVar {
                subject,
                assigned: None,
                observed_cases: vec![case],
            });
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
        opaque: Option<&'a ScalarTerm>,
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
    for (term, prop_type) in raw_opaque {
        if let Some(existing_idx) = find_opaque_var(&vars, term) {
            if !scalar_types_match(vars[existing_idx].scalar_type, prop_type) {
                return fail_collect();
            }
            continue;
        }
        let Some(var) = make_var(None, Some(term), prop_type) else {
            return fail_collect();
        };
        vars.push(var);
    }
    raw_vars.sort_unstable_by_key(|(id, _)| *id);
    for (id, prop_type) in raw_vars {
        if let Some(last) = vars.last()
            && last.id == Some(id)
        {
            if !scalar_types_match(last.scalar_type, prop_type) {
                return fail_collect();
            }
            continue;
        }
        if let Some(row) = tables.values.get(id)
            && !scalar_types_match(row.scalar_type, prop_type)
        {
            return fail_collect();
        }
        let Some(var) = make_var(Some(id), None, prop_type) else {
            return fail_collect();
        };
        vars.push(var);
    }
    if vars.len() + case_vars.len() > 512 {
        return fail_collect();
    }
    // Pin direct literal equalities, tighten interval bounds, and record relational constraints.
    let mut is_defined = vec![false; vars.len()];
    let mut relations: Vec<VarRelation> = Vec::new();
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
    let mut disjunctions: Vec<&[Proposition]> = Vec::new();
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
                            | ScalarTerm::SaturatingIntegerAdd { .. }
                            | ScalarTerm::WrappingIntegerSubtract { .. }
                            | ScalarTerm::SaturatingIntegerSubtract { .. }
                            | ScalarTerm::WrappingIntegerMultiply { .. }
                            | ScalarTerm::SaturatingIntegerMultiply { .. }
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
            | Proposition::DeclarationIdentity(_)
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
            if !branches.is_empty() {
                disjunctions.push(branches.as_slice());
            }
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
            return false;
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
        return false;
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
        return false;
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
                let Proposition::Equal(lhs, rhs) = prop else {
                    continue;
                };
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
        if !assumptions
            .iter()
            .copied()
            .chain(axioms.iter().copied())
            .all(|prop| eval_proposition(prop, candidate, cases) == Some(true))
        {
            return false;
        }
        let opaque_end = candidate.partition_point(|var| var.id.is_none());
        let has_dynamic_read = candidate[..opaque_end].iter().any(|var| {
            matches!(
                var.opaque,
                Some(ScalarTerm::StructuralRead { path, .. }) if !is_static_structural_read(path)
            )
        });
        if !has_dynamic_read {
            return true;
        }
        use semantic_vocabulary::{CanonicalStructuralPathSegment, ScalarReadProjection};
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
        for i in 0..opaque_end {
            if let Some(ScalarTerm::DeclarationApplication {
                declaration: decl_i,
                arguments: args_i,
                ..
            }) = candidate[i].opaque
            {
                for j in (i + 1)..opaque_end {
                    if let Some(ScalarTerm::DeclarationApplication {
                        declaration: decl_j,
                        arguments: args_j,
                        ..
                    }) = candidate[j].opaque
                        && decl_i == decl_j
                        && args_i.len() == args_j.len()
                        && args_i.iter().zip(args_j.iter()).all(|(a, b)| {
                            match (
                                eval_scalar_term(a, candidate),
                                eval_scalar_term(b, candidate),
                            ) {
                                (Some(va), Some(vb)) => va == vb,
                                (Some(_), None) | (None, Some(_)) | (None, None) => true,
                            }
                        })
                        && candidate[i].assigned != candidate[j].assigned
                    {
                        return false;
                    }
                }
                continue;
            }
            let Some(ScalarTerm::StructuralRead {
                root: root_i,
                path: path_i,
                ..
            }) = candidate[i].opaque
            else {
                continue;
            };
            for j in 0..opaque_end {
                if i == j {
                    continue;
                }
                if let Some(ScalarTerm::StructuralRead {
                    root: root_j,
                    path: path_j,
                    ..
                }) = candidate[j].opaque
                {
                    if j > i
                        && root_i == root_j
                        && path_i.len() == path_j.len()
                        && path_i
                            .iter()
                            .zip(path_j.iter())
                            .all(|(a, b)| step_matches(a, b))
                        && candidate[i].assigned != candidate[j].assigned
                    {
                        return false;
                    }
                } else if let Some(
                    ScalarTerm::BooleanField { root: root_j, .. }
                    | ScalarTerm::IntegerField { root: root_j, .. },
                ) = candidate[j].opaque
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
    // Keep seeds 0..8 pure (no implication mutation) and try implication-guided
    // seeds 8..10 only if all 8 pure seeds fail.
    let max_seeds: u8 = if implications.is_empty() { 8 } else { 10 };
    let mut assign_order: Vec<usize> = Vec::with_capacity(base_vars.len());
    let mut in_degree: Vec<usize> = Vec::with_capacity(base_vars.len());
    let mut eq_queue: Vec<usize> = Vec::new();
    let mut candidate: Vec<ModelVar<'_>> = Vec::with_capacity(base_vars.len());
    let mut candidate_cases: Vec<CaseVar<'_>> = Vec::with_capacity(base_cases.len());
    let mut seed_relations: Vec<VarRelation> = Vec::new();
    let mut seed_conjuncts: Vec<&Proposition> = Vec::new();
    let mut seed_defined: Vec<bool> = Vec::new();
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
            let mut branch_ok = true;
            for (disj_idx, branches) in disjunctions.iter().enumerate() {
                // Try starting from `(seed + disj_idx) % branches.len()` and pick the
                // first disjunct compatible with constraints accumulated so far.
                let start = (seed as usize).wrapping_add(disj_idx) % branches.len();
                let mut picked = false;
                for offset in 0..branches.len() {
                    let branch = &branches[(start + offset) % branches.len()];
                    let mut try_vars = candidate.clone();
                    let mut try_cases = candidate_cases.clone();
                    let mut try_rels = seed_relations.clone();
                    let mut try_def = seed_defined.clone();
                    let mut extra: Vec<&Proposition> = Vec::new();
                    let mut stack = vec![branch];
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
                        picked = true;
                        break;
                    }
                }
                if !picked {
                    branch_ok = false;
                    break;
                }
            }
            if !branch_ok {
                continue;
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
        for entry in &mut candidate_cases {
            if entry.assigned.is_none() && !entry.observed_cases.is_empty() {
                let pick = (seed as usize) % entry.observed_cases.len();
                entry.assigned = Some(entry.observed_cases[pick]);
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
            return true;
        }
        if assigned_ok && (seed == 0 || seed == 3 || seed == 6) {
            let mut repaired = false;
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
                    repaired = true;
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
                    repaired = true;
                    break;
                }
            }
            if repaired {
                return true;
            }
        }
    }
    false
}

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
    if has_concrete_scalar_model(tables, &known.assumptions, &known.axioms) {
        return None;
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
    let proof = proof_res.ok()?;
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
        IntegerSign, IntegerType, IntegerValue, Proposition, ScalarTerm, ScalarType, ValueId,
    };
    use terminal_check_tables::MachineTables;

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
}
