// Finds unreachable authored branches via kernel-accepted refutations for advisory warnings, without ever discharging program obligations.

use proof_admission::{
    AcceptedFactRoute, EvidenceRoute, Obligation, ObligationClass, ProofEvidenceEnvelope,
    ProofSystemMarker, verify_obligation,
};
use semantic_vocabulary::{
    BlockId, EvidenceIdentity, MachineId, ObligationId, Proposition, PropositionContext,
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
        match index.narrowed_borrowed_for_block_entry(
            graph,
            tables,
            machine,
            Construct::Obligation(probe),
            block,
        ) {
            Ok(Some((known, seed_positions))) => (
                refutation_from_borrowed_hypotheses(
                    context,
                    tables,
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
        refutation_from_borrowed_hypotheses(context, tables, probe, known, &[], activity)
    } else {
        let known = hypotheses(graph, tables, machine, probe, point).ok()?;
        refutation_from_hypotheses(context, tables, probe, known, activity)
    }
}

fn is_trivially_satisfiable_branch(
    tables: &MachineTables,
    assumptions: &[&Proposition],
    assumption_rows: &[KnowledgeId],
    axioms: &[Proposition],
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
            let mut mentioned = false;
            seed_proposition.visit_value_ids(|value| {
                if !mentioned
                    && (other_assumptions_mention(value)
                        || axioms
                            .iter()
                            .any(|axiom| axiom.any_value_id(|other| other == value)))
                {
                    mentioned = true;
                }
            });
            return !mentioned;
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
    for axiom in axioms {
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
        !other_assumptions_mention(value)
            && axioms
                .iter()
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

fn refutation_from_borrowed_hypotheses(
    context: &PropositionContext,
    tables: &MachineTables,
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
    let mut prover = prove::Prover::new_borrowed(
        context,
        &known.assumptions,
        &known.axioms,
        &tables.values,
        activity,
    );
    let proof = prover.prove_advisory_falsehood(seed_positions).ok()?;
    let owned_assumptions: Vec<Proposition> = known
        .assumptions
        .iter()
        .map(|prop| (*prop).clone())
        .collect();
    verify_refutation(
        context,
        probe,
        &owned_assumptions,
        &known.axioms,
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
    let proof = prover.prove_advisory_falsehood(&[]).ok()?;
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
