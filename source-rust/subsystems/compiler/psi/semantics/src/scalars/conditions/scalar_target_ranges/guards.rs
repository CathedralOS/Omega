// Extracts dominating conditional-branch and merge-block guards into indicator
// steps and propositions for target-dependent scalar range and call checks.

use super::*;
use terminal_psi::Terminator;

#[derive(Clone, Copy)]
pub(super) enum Comparison {
    Equal,
    Less,
}

pub(super) struct Test {
    pub(super) left: ValueId,
    pub(super) right: ValueId,
    pub(super) comparison: Comparison,
    pub(super) positive: bool, // False when the branch requires the negation of `left <cmp> right`.
    pub(super) cut: Point,     // `(block, op_index)` where the comparison operation lives.
}

pub(super) enum Guard {
    Constant(bool),
    Comparison(Test),
    Parameter {
        value: ValueId,
        at: Point,
        positive: bool,
    },
}

pub(super) struct Branch {
    pub(super) entered: BlockId, // Single-predecessor successor entered only when `condition == when_true`.
    pub(super) condition: ValueId,
    pub(super) at: Point, // Terminator cut of the branching block.
    pub(super) when_true: bool,
}

pub(super) fn branches(machine: &TerminalMachine) -> Vec<Branch> {
    if !machine
        .blocks
        .iter()
        .any(|block| matches!(block.terminator, Terminator::Conditional { .. }))
    {
        return Vec::new();
    }
    let mut targets = machine
        .blocks
        .iter()
        .flat_map(|block| block.terminator.successor_target_iter())
        .collect::<Vec<_>>();
    if targets.len() > 1 {
        targets.sort_unstable();
    }
    let mut result = Vec::new();
    for block in &machine.blocks {
        let Terminator::Conditional {
            condition,
            when_true,
            when_false,
        } = &block.terminator
        else {
            continue;
        };
        for (taken, edge) in [(true, when_true), (false, when_false)] {
            // Only a single-predecessor, non-entry target guarantees that every
            // execution reaching a dominated block traversed this exact edge.
            if edge.target == machine.entry
                || target_has_multiple_predecessors(&targets, edge.target)
            {
                continue;
            }
            result.push(Branch {
                entered: edge.target,
                condition: *condition,
                at: (block.id, block.operations.len()),
                when_true: taken,
            });
        }
    }
    result
}

fn target_has_multiple_predecessors(targets: &[BlockId], target: BlockId) -> bool {
    let Some(&first) = targets.first() else {
        return false;
    };
    if target < first {
        return false;
    }
    let last_index = targets.len() - 1;
    let last = targets[last_index];
    if target > last {
        return false;
    }
    if target == first {
        return targets.get(1) == Some(&target);
    }
    if last_index <= 1 {
        return false;
    }
    if target == last {
        return targets[last_index - 1] == target;
    }
    let start = 1 + targets[1..last_index].partition_point(|row| *row < target);
    targets.get(start) == Some(&target) && targets.get(start + 1) == Some(&target)
}

impl GroundRange<'_, '_, '_> {
    pub(super) fn guard_indicators(&self, block: BlockId, branches: &[Branch]) -> Vec<Step> {
        if block == self.index.machine().entry || branches.is_empty() {
            return Vec::new();
        }
        let mut ground = GroundRange {
            module: self.module,
            rows: self.rows,
            index: self.index,
            storage: self.storage,
            dominators: self.dominators,
            branches: self.branches,
            allow_interval_bounds: false,
            boundary_results: self.boundary_results,
            active: Vec::new(),
            steps: Vec::new(),
            remaining: 4096,
        };
        let Some(tree) = self.tree() else {
            return Vec::new();
        };
        for branch in branches
            .iter()
            .filter(|branch| tree.dominates(branch.entered, block))
        {
            let start = ground.steps.len();
            if ground
                .indicator(branch.condition, branch.at, branch.when_true, 0)
                .is_some()
            {
                ground.steps.push(Step::Multiply);
            } else {
                // An unknown runtime guard supplies no restriction.
                ground.steps.truncate(start);
            }
        }
        ground.steps
    }

    /// Guard indicators for a positive-range requirement (`[1, max]`), where
    /// zero lies outside the required interval. On an unreachable path where an
    /// indicator is `0`, `x * g + (1 - g)` yields `1`; on a reachable path
    /// where `g == 1`, it leaves `x` unchanged.
    pub(super) fn positive_guard_indicators(
        &self,
        block: BlockId,
        branches: &[Branch],
    ) -> Vec<Step> {
        if block == self.index.machine().entry || branches.is_empty() {
            return Vec::new();
        }
        let Some(tree) = self.tree() else {
            return Vec::new();
        };
        let mut combined = Vec::new();
        let mut probe = GroundRange {
            module: self.module,
            rows: self.rows,
            index: self.index,
            storage: self.storage,
            dominators: self.dominators,
            branches: self.branches,
            allow_interval_bounds: false,
            boundary_results: self.boundary_results,
            active: Vec::new(),
            steps: Vec::new(),
            remaining: 4096,
        };
        for branch in branches
            .iter()
            .filter(|branch| tree.dominates(branch.entered, block))
        {
            probe.active.clear();
            probe.steps.clear();
            probe.remaining = 4096;
            if probe
                .indicator(branch.condition, branch.at, branch.when_true, 0)
                .is_some()
            {
                // x -> x * g + (1 - g)
                combined.extend_from_slice(&probe.steps);
                combined.push(Step::Multiply);
                combined.push(Step::Observation(ScalarRangeObservation::Literal(
                    BigInt::from_u64(1),
                )));
                combined.extend_from_slice(&probe.steps);
                combined.push(Step::Subtract);
                combined.push(Step::Add);
            }
        }
        combined
    }

    fn indicator(
        &mut self,
        condition: ValueId,
        at: Point,
        positive: bool,
        depth: usize,
    ) -> Option<()> {
        let Guard::Comparison(Test {
            left,
            right,
            comparison,
            positive,
            cut,
        }) = self.guard(condition, at, positive, depth)?
        else {
            return None;
        };
        if !positive {
            self.steps
                .push(Step::Observation(ScalarRangeObservation::Literal(
                    BigInt::from_u64(1),
                )));
        }
        let value_type = self.index.value_type(left)?;
        self.value(left, value_type, cut, depth + 1)?;
        self.value(right, value_type, cut, depth + 1)?;
        self.steps.push(match comparison {
            Comparison::Equal => Step::Equal,
            Comparison::Less => Step::LessThan,
        });
        if !positive {
            self.steps.push(Step::Subtract);
        }
        Some(())
    }

    pub(super) fn guard(
        &mut self,
        condition: ValueId,
        at: Point,
        positive: bool,
        depth: usize,
    ) -> Option<Guard> {
        self.visit(depth)?;
        if self.index.definition_sites(condition).next().is_none() {
            return Some(Guard::Parameter {
                value: condition,
                at,
                positive,
            });
        }
        let (source, position) = self.definition(condition, at)?;
        let operation = &source.operations[position];
        let cut = (source.id, position);
        let (left, right, comparison, positive) = match operation.kind {
            OperationKind::BooleanConstant { value } => {
                return Some(Guard::Constant(value == positive));
            }
            OperationKind::BooleanNot { operand } => {
                return self.guard(operand, cut, !positive, depth + 1);
            }
            OperationKind::BooleanEqual { left, right } => {
                for (tested, constant) in [(left, right), (right, left)] {
                    if let Some((owner, pos)) = self.definition(constant, cut)
                        && let OperationKind::BooleanConstant { value } = owner.operations[pos].kind
                    {
                        return self.guard(tested, cut, value == positive, depth + 1);
                    }
                }
                return None;
            }
            OperationKind::IntegerEqual { left, right } => {
                (left, right, Comparison::Equal, positive)
            }
            OperationKind::IntegerLessThan { left, right } => {
                (left, right, Comparison::Less, positive)
            }
            // Normalize `left <= right` to `!(right < left)` so downstream
            // indicator and predicate builders only handle `Equal` and `Less`.
            OperationKind::IntegerLessOrEqual { left, right } => {
                (right, left, Comparison::Less, !positive)
            }
            _ => return None,
        };
        Some(Guard::Comparison(Test {
            left,
            right,
            comparison,
            positive,
            cut,
        }))
    }

    /// Only exact target operands can name a Boolean deployment guard. A
    /// runtime alternative supplies no premise about which branch executes.
    pub(super) fn call_guards(&mut self, block: BlockId, branches: &[Branch]) -> Vec<Proposition> {
        if block == self.index.machine().entry {
            return Vec::new();
        }
        if self.tree().is_none() {
            return Vec::new();
        }
        let mut guards = Vec::new();
        for branch in branches {
            if !self
                .tree()
                .is_some_and(|tree| tree.dominates(branch.entered, block))
            {
                continue;
            }
            self.remaining = 4096;
            if let Some(predicate) =
                self.predicate(branch.condition, branch.at, branch.when_true, branches, 0)
            {
                guards.push(predicate);
            }
        }
        guards.extend(self.merge_guards(block, branches));
        guards
    }

    /// A block several edges enter is reached along one of them, so it
    /// holds the disjunction of what each entering path established. A
    /// conjunction guard's refused arm is such a block: each operand's
    /// false edge enters it. An entering path with no exact condition
    /// leaves the merge unguarded.
    fn merge_guards(&mut self, block: BlockId, branches: &[Branch]) -> Vec<Proposition> {
        let machine = self.index.machine();
        if block == machine.entry || self.tree().is_none() {
            return Vec::new();
        }
        let mut guards = Vec::new();
        for merge in &machine.blocks {
            if merge.id == machine.entry
                || !self
                    .tree()
                    .is_some_and(|tree| tree.dominates(merge.id, block))
            {
                continue;
            }
            let mut entering = Vec::new();
            let mut edges = 0_usize;
            for source in &machine.blocks {
                let count = source.terminator.scalar_arguments_to(merge.id).count();
                if count > 0 {
                    entering.push(source);
                    edges += count;
                }
            }
            if edges < 2 {
                continue;
            }
            self.remaining = 4096;
            let mut alternatives = Vec::new();
            let mut guarded = true;
            for source in entering {
                // A back edge re-enters a merge some forward edge already
                // entered under its own conditions.
                if !self
                    .tree()
                    .is_some_and(|tree| !(tree.dominates(merge.id, source.id)))
                {
                    continue;
                }
                let cut = (source.id, source.operations.len());
                let mut terms = Vec::new();
                if let Terminator::Conditional {
                    condition,
                    when_true,
                    when_false,
                } = &source.terminator
                {
                    let when = when_true.target == merge.id;
                    if when != (when_false.target == merge.id)
                        && let Some(selected) = self.predicate(*condition, cut, when, branches, 0)
                    {
                        terms.push(selected);
                    }
                }
                for branch in branches {
                    if self
                        .tree()
                        .is_some_and(|tree| tree.dominates(branch.entered, source.id))
                        && let Some(selected) = self.predicate(
                            branch.condition,
                            branch.at,
                            branch.when_true,
                            branches,
                            0,
                        )
                    {
                        terms.push(selected);
                    }
                }
                if terms.is_empty() {
                    guarded = false;
                    break;
                }
                alternatives.push(Proposition::Conjunction(terms));
            }
            if guarded && !alternatives.is_empty() {
                guards.push(Proposition::Disjunction(alternatives));
            }
        }
        guards
    }

    fn predicate(
        &mut self,
        condition: ValueId,
        at: Point,
        positive: bool,
        branches: &[Branch],
        depth: usize,
    ) -> Option<Proposition> {
        match self.guard(condition, at, positive, depth)? {
            Guard::Constant(true) => Some(Proposition::Truth),
            Guard::Constant(false) => Some(Proposition::Falsehood),
            Guard::Comparison(test) => {
                let left = self.exact_operand(test.left, test.cut)?;
                let right = self.exact_operand(test.right, test.cut)?;
                let predicate = match test.comparison {
                    Comparison::Equal => Proposition::Equal(left, right),
                    Comparison::Less => Proposition::LessThan(left, right),
                };
                Some(if test.positive {
                    predicate
                } else {
                    Proposition::Implication {
                        premise: Box::new(predicate),
                        conclusion: Box::new(Proposition::Falsehood),
                    }
                })
            }
            Guard::Parameter {
                value,
                at,
                positive,
            } => self.incoming_predicate(value, at, positive, branches, depth),
        }
    }

    fn incoming_predicate(
        &mut self,
        value: ValueId,
        at: Point,
        positive: bool,
        branches: &[Branch],
        depth: usize,
    ) -> Option<Proposition> {
        // A joined Boolean must have come along one of its incoming
        // edges. Keep each incoming value paired with the conditions
        // on the path that supplied it. Losing an alternative would
        // allow a reachable call to escape its prerequisite.
        let (owner, ordinal) = self.index.block_parameter(value)?;
        let arrivals = self.index.incoming_values(value)?;
        if arrivals.is_empty() || !self.tree()?.dominates(owner, at.0) {
            return None;
        }
        let mut alternatives = Vec::new();
        for (source, argument) in arrivals {
            let cut = (source.id, source.operations.len());
            let mut terms = vec![self.predicate(argument, cut, positive, branches, depth + 1)?];
            if let Terminator::Conditional {
                condition,
                when_true,
                when_false,
            } = &source.terminator
            {
                let carries = |edge: &terminal_psi::SuccessorEdge| {
                    edge.target == owner && edge.arguments.get(ordinal) == Some(&argument)
                };
                let when = carries(when_true);
                if when != carries(when_false)
                    && let Some(selected) =
                        self.predicate(*condition, cut, when, branches, depth + 1)
                {
                    terms.push(selected);
                }
            }
            for branch in branches {
                if self.tree()?.dominates(branch.entered, source.id)
                    && let Some(selected) = self.predicate(
                        branch.condition,
                        branch.at,
                        branch.when_true,
                        branches,
                        depth + 1,
                    )
                {
                    terms.push(selected);
                }
            }
            alternatives.push(Proposition::Conjunction(terms));
        }
        Some(Proposition::Disjunction(alternatives))
    }

    pub(super) fn exact_operand(&mut self, id: ValueId, cut: Point) -> Option<ScalarTerm> {
        let value_type = self.index.value_type(id)?;
        let ScalarType::Integer(integer) = value_type else {
            return None;
        };
        self.steps.clear();
        self.value(id, value_type, cut, 0)?;
        let [Step::Observation(observation)] = self.steps.as_slice() else {
            return None;
        };
        match observation {
            ScalarRangeObservation::Application(application) => Some(ScalarTerm::Application {
                application: *application,
                scalar_type: value_type,
            }),
            ScalarRangeObservation::Literal(literal) => {
                let value = match integer.sign() {
                    semantic_vocabulary::IntegerSign::Signed => {
                        IntegerValue::Signed(literal.to_i128()?)
                    }
                    semantic_vocabulary::IntegerSign::Unsigned => {
                        IntegerValue::Unsigned(literal.to_u128()?)
                    }
                };
                ScalarTerm::integer(integer, value).ok()
            }
            _ => None,
        }
    }
}
