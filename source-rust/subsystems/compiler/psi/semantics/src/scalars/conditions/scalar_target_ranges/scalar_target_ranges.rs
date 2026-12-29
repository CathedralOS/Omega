// Ground arithmetic range extraction for operations whose bounds depend on
// target-selected scalar applications (such as layout sizes and alignments).
// We walk each proof-bearing scalar leaf in a machine, trace its goal term back
// through SSA definitions, block-parameter unions, dominating branch guards,
// storage reads, and callee/boundary `ensures` clauses, and emit a postfix
// `IntegerBoundStep` program (`TargetScalarRange`) that the target evaluator
// checks once concrete application values are known.
//
// We short-circuit early if the module declares no scalar applications or the
// machine never observes one via `requires`, `ReadScalarApplication`, or a
// callee's `ensures`. When a range uses a boundary call's `ensures` clause, we
// re-check the expression with `BoundaryResults::Ignored` so we do not emit a
// redundant target range if ordinary dominating bounds already prove it.
//
// Scope boundary: this module only extracts finite ground bound programs for
// target-dependent arithmetic. Loop-carried storage values require an inductive
// proof and return `None`, symbolic layout observations are skipped, and
// `ExactShiftLeftRepresentable` is left to the ordinary checker.

mod calls;
pub use calls::{
    array_extent_literal_conditions, array_extent_literal_conditions_in, layout_call_conditions,
    layout_call_conditions_in, layout_return_conditions_in,
};
mod guards;
mod storage;

use bignum::BigInt;
use numerics::integer_bounds::IntegerBoundStep;
use semantic_vocabulary::{
    BlockId, IntegerValue, ObligationId, Proposition, ScalarConditionRole, ScalarTerm, ScalarType,
    ValueId,
};
use std::cell::OnceCell;

use crate::descriptors::row_source::DescriptorRowSource;
use terminal_psi::{
    Block, Operation, OperationKind, ProofDeclarationId, ScalarConditionSubject, ScalarConditions,
    ScalarRangeCondition, ScalarRangeObservation, ScalarRangeRequirement, TargetMachineCallable,
    TerminalMachine, TerminalModule,
};

use crate::{
    CanonicalScalarGoal, MachineScalarIndex, ValueTypes, proof_bearing_scalar_leaf_semantics,
};

type Step = IntegerBoundStep<ScalarRangeObservation>;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TargetScalarRange {
    pub obligation: ObligationId, // Unique per machine; duplicates fail validation at the end of extraction.
    pub owner: ProofDeclarationId,
    requirement: ScalarRangeRequirement,
    steps: Vec<Step>, // Postfix stack program over `IntegerBoundStep`, optionally multiplied by branch guards.
}

impl TargetScalarRange {
    pub fn retain(&self, conditions: &mut ScalarConditions) -> Result<(), &'static str> {
        conditions.retain_range(
            ScalarConditionSubject::Declaration(self.owner),
            ScalarConditionRole::Prerequisite,
            self.requirement.clone(),
            self.steps.clone(),
        )
    }

    pub fn matches(&self, conditions: &ScalarConditions, actual: &ScalarRangeCondition) -> bool {
        matches!(actual, ScalarRangeCondition::Range {
            subject: ScalarConditionSubject::Declaration(owner),
            role: ScalarConditionRole::Prerequisite,
            requirement,
            ..
        } if *owner == self.owner && *requirement == self.requirement)
            && conditions.steps(actual) == Ok(self.steps.as_slice())
    }
}

pub fn target_scalar_ranges(
    module: &TerminalModule,
    machine: &TerminalMachine,
    types: &(impl ValueTypes + ?Sized),
) -> Result<Vec<TargetScalarRange>, &'static str> {
    target_scalar_ranges_from(&DescriptorRowSource::new(module), machine, types)
}

/// `target_scalar_ranges`, reading the machine's borrowed-storage rows from
/// the module's shared analyses, so ranging every machine adapts each body
/// once.
pub fn target_scalar_ranges_in(
    analyses: &crate::ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    types: &(impl ValueTypes + ?Sized),
) -> Result<Vec<TargetScalarRange>, &'static str> {
    target_scalar_ranges_from(&DescriptorRowSource::of(analyses), machine, types)
}

fn target_scalar_ranges_from(
    rows: &DescriptorRowSource<'_, '_>,
    machine: &TerminalMachine,
    types: &(impl ValueTypes + ?Sized),
) -> Result<Vec<TargetScalarRange>, &'static str> {
    let module = rows.module();
    if module.scalars.scalar_applications.declarations().is_empty() {
        return Ok(Vec::new());
    }
    let observes = |predicate: &Proposition| {
        let mut found = false;
        predicate
            .visit_scalar_terms(|term| found |= matches!(term, ScalarTerm::Application { .. }));
        found
    };
    // An expression can only acquire its first target input from a read, a
    // checked entry clause or a callee's normal-result clause.
    if !machine.requires.iter().any(&observes)
        && !machine.operations().any(|operation| {
            matches!(operation.kind, OperationKind::ReadScalarApplication { .. })
                || matches!(&operation.kind, OperationKind::BoundaryCall { boundary, .. }
                    if module.boundary_machine(*boundary).is_some_and(|header| header.scalar_ensures.iter().any(&observes)))
                || operation
                    .kind
                    .direct_callee()
                    .and_then(|id| module.machine(id))
                    .is_some_and(|callee| callee.ensures.iter().any(|clause| observes(&clause.proposition)))
        })
    {
        return Ok(Vec::new());
    }
    let owner = module
        .scalars
        .scalar_applications
        .proof_scope
        .callable_declaration(TargetMachineCallable::Machine(machine.id));
    let mut ranges = Vec::new();
    let index = MachineScalarIndex::new(machine);
    let values = OnceCell::new();
    let storage = storage::StorageQueries::new(&values);
    let dominators = OnceCell::new();
    let branches = OnceCell::new();
    for block in &machine.blocks {
        let guard_steps = OnceCell::new();
        let positive_guard_steps = OnceCell::new();
        for (position, operation) in block.operations.iter().enumerate() {
            let Some(semantics) = proof_bearing_scalar_leaf_semantics(operation, types)
                .map_err(|_| "target arithmetic lost its canonical scalar operation")?
            else {
                continue;
            };
            let (expression, requirement, zero_admitted) = match semantics.canonical_goal() {
                CanonicalScalarGoal::ExactArithmeticRepresentable {
                    integer_type,
                    expression,
                } => {
                    let requirement =
                        match (integer_type.minimum_value(), integer_type.maximum_value()) {
                            (Some(minimum), Some(maximum)) => ScalarRangeRequirement::Fixed {
                                minimum: mathematical_integer(minimum),
                                maximum: mathematical_integer(maximum),
                            },
                            _ if integer_type.is_address() => ScalarRangeRequirement::AddressModel,
                            (None, Some(_) | None) | (Some(_), None) => continue,
                        };
                    (expression, requirement, true)
                }
                CanonicalScalarGoal::ExactCastRepresentable {
                    target_type,
                    operand,
                    ..
                } => {
                    let requirement =
                        match (target_type.minimum_value(), target_type.maximum_value()) {
                            (Some(minimum), Some(maximum)) => ScalarRangeRequirement::Fixed {
                                minimum: mathematical_integer(minimum),
                                maximum: mathematical_integer(maximum),
                            },
                            _ if target_type.is_address() => ScalarRangeRequirement::AddressModel,
                            (None, Some(_) | None) | (Some(_), None) => continue,
                        };
                    (operand, requirement, true)
                }
                CanonicalScalarGoal::ExactDivisionDefined {
                    integer_type,
                    right: divisor,
                    ..
                }
                | CanonicalScalarGoal::NonzeroDivisor {
                    integer_type,
                    divisor,
                } => {
                    if integer_type.sign() != semantic_vocabulary::IntegerSign::Unsigned {
                        continue;
                    }
                    let Some(maximum) = integer_type.maximum_value() else {
                        continue;
                    };
                    (
                        divisor,
                        ScalarRangeRequirement::Fixed {
                            minimum: BigInt::from_u64(1),
                            maximum: mathematical_integer(maximum),
                        },
                        false,
                    )
                }
                CanonicalScalarGoal::ExactShiftCount {
                    value_type, count, ..
                } => {
                    let Some(bits) = value_type.bits().filter(|bits| *bits > 0) else {
                        continue;
                    };
                    (
                        count,
                        ScalarRangeRequirement::Fixed {
                            minimum: BigInt::from_u64(0),
                            maximum: BigInt::from_u64(u64::from(bits - 1)),
                        },
                        true,
                    )
                }
                CanonicalScalarGoal::ExactShiftLeftRepresentable { .. } => continue,
            };
            let ground_range = |boundary_results| GroundRange {
                module,
                rows,
                index: &index,
                storage: &storage,
                dominators: &dominators,
                branches: &branches,
                allow_interval_bounds: true,
                boundary_results,
                active: Default::default(),
                steps: Vec::new(),
                remaining: 4096,
            };
            let before = (block.id, position);
            let mut ground = ground_range(BoundaryResults::Available);
            if ground.term(expression, before, 0).is_none()
                || !ground.steps.iter().any(|step| {
                    matches!(
                        step,
                        Step::Observation(ScalarRangeObservation::Application(_))
                    )
                })
            {
                continue;
            }
            // A target-dependent promise is optional when the caller already
            // proves its operation using a dominating test or ordinary bounds.
            if ground.boundary_results == BoundaryResults::Used
                && ground_range(BoundaryResults::Ignored).proves_fixed_range(
                    expression,
                    before,
                    &requirement,
                )
            {
                continue;
            }
            if zero_admitted {
                // An integer carrier includes zero. Multiplication by each necessary
                // branch indicator leaves the operation's range on reachable paths.
                let guards = guard_steps.get_or_init(|| {
                    ground.guard_indicators(
                        block.id,
                        branches.get_or_init(|| guards::branches(machine)),
                    )
                });
                ground.steps.extend_from_slice(guards);
            } else {
                let guards = positive_guard_steps.get_or_init(|| {
                    ground.positive_guard_indicators(
                        block.id,
                        branches.get_or_init(|| guards::branches(machine)),
                    )
                });
                ground.steps.extend_from_slice(guards);
            }
            ranges.push(TargetScalarRange {
                obligation: semantics.obligation(),
                owner: owner.ok_or("target arithmetic has no exact declaration owner")?,
                requirement,
                steps: ground.steps,
            });
        }
    }
    if ranges.len() > 1 {
        ranges.sort_unstable_by_key(|range| range.obligation);
        if ranges
            .windows(2)
            .any(|pair| pair[0].obligation == pair[1].obligation)
        {
            return Err("target arithmetic reuses an obligation identity");
        }
    }
    Ok(ranges)
}

type Point = (BlockId, usize);

#[derive(Clone, Copy, PartialEq, Eq)]
enum BoundaryResults {
    Ignored,
    Available,
    Used,
}

struct GroundRange<'a, 'machine, 'm> {
    module: &'machine TerminalModule,
    /// Where the machine's borrowed-storage rows come from when a read
    /// needs them.
    rows: &'machine DescriptorRowSource<'machine, 'm>,
    index: &'a MachineScalarIndex<'machine>,
    storage: &'a storage::StorageQueries<'machine>,
    dominators: &'a OnceCell<Option<crate::control_graph::DominatorTree>>,
    branches: &'a OnceCell<Vec<guards::Branch>>,
    allow_interval_bounds: bool, // False when exact term equality is required without widening to carrier intervals.
    boundary_results: BoundaryResults,
    active: Vec<ValueId>, // Cycle-detection stack of SSA values currently being expanded.
    steps: Vec<Step>,
    remaining: usize, // Fuel budget (4096 visits) to cap worst-case DAG expansion; depth is also capped at 64.
}

impl<'machine> GroundRange<'_, 'machine, '_> {
    fn proves_fixed_range(
        &mut self,
        expression: &ScalarTerm,
        before: Point,
        requirement: &ScalarRangeRequirement,
    ) -> bool {
        let ScalarRangeRequirement::Fixed { minimum, maximum } = requirement else {
            return false;
        };
        self.term(expression, before, 0).is_some()
            && numerics::integer_bounds::evaluate(&self.steps, &mut |observation| match observation
            {
                ScalarRangeObservation::Literal(value) => Ok(value.clone()),
                _ => Err("the ordinary bound still needs target evaluation".into()),
            })
            .is_ok_and(|(low, high)| low >= *minimum && high <= *maximum)
    }

    fn visit(&mut self, depth: usize) -> Option<()> {
        self.remaining = self.remaining.checked_sub(1)?;
        (depth < 64).then_some(())
    }

    fn term(&mut self, term: &ScalarTerm, before: Point, depth: usize) -> Option<()> {
        self.visit(depth)?;
        let step = match term {
            ScalarTerm::Value { id, scalar_type } => {
                return self.value(*id, *scalar_type, before, depth + 1);
            }
            ScalarTerm::Application {
                application,
                scalar_type,
            } => {
                let declaration = self
                    .module
                    .scalars
                    .scalar_applications
                    .declaration(*application)?;
                if declaration.scalar_type() != Some(*scalar_type) {
                    return None;
                }
                if let terminal_psi::ScalarApplication::LayoutObservation { subject, .. } =
                    declaration
                    && crate::layout_is_symbolic(&self.module.types.structural_types, *subject)
                {
                    return None;
                }
                Step::Observation(ScalarRangeObservation::Application(*application))
            }
            ScalarTerm::IntegerWiden { operand, .. }
            | ScalarTerm::IntegerExactCast { operand, .. } => {
                self.term(operand, before, depth + 1)?;
                return Some(());
            }
            ScalarTerm::ExactIntegerAdd { left, right, .. }
            | ScalarTerm::ExactIntegerSubtract { left, right, .. }
            | ScalarTerm::ExactIntegerMultiply { left, right, .. } => {
                self.term(left, before, depth + 1)?;
                self.term(right, before, depth + 1)?;
                match term {
                    ScalarTerm::ExactIntegerAdd { .. } => Step::Add,
                    ScalarTerm::ExactIntegerSubtract { .. } => Step::Subtract,
                    _ => Step::Multiply,
                }
            }
            ScalarTerm::ExactIntegerDivide {
                scalar_type, left, ..
            } if self.allow_interval_bounds
                && scalar_type.sign() == semantic_vocabulary::IntegerSign::Unsigned =>
            {
                // For unsigned exact division, the divisor is proved nonzero separately,
                // so 0 <= left / right <= left.
                self.steps
                    .push(Step::Observation(ScalarRangeObservation::Literal(
                        BigInt::from_u64(0),
                    )));
                self.term(left, before, depth + 1)?;
                Step::Interval
            }
            ScalarTerm::ExactIntegerRemainder {
                scalar_type, right, ..
            } if self.allow_interval_bounds
                && scalar_type.sign() == semantic_vocabulary::IntegerSign::Unsigned =>
            {
                // For unsigned exact remainder, the divisor is proved nonzero separately,
                // so 0 <= left % right <= right - 1.
                self.steps
                    .push(Step::Observation(ScalarRangeObservation::Literal(
                        BigInt::from_u64(0),
                    )));
                self.term(right, before, depth + 1)?;
                self.steps
                    .push(Step::Observation(ScalarRangeObservation::Literal(
                        BigInt::from_u64(1),
                    )));
                self.steps.push(Step::Subtract);
                Step::Interval
            }
            _ => Step::Observation(ScalarRangeObservation::Literal(mathematical_integer(
                term.integer_value()?.1,
            ))),
        };
        self.steps.push(step);
        Some(())
    }

    fn value(
        &mut self,
        id: ValueId,
        value_type: ScalarType,
        before: Point,
        depth: usize,
    ) -> Option<()> {
        self.visit(depth)?;
        if self.active.contains(&id) {
            return None;
        }
        self.active.push(id);
        let result = self.value_origin(id, value_type, before, depth);
        self.active.pop();
        result
    }

    fn definition(&self, id: ValueId, before: Point) -> Option<(&'machine Block, usize)> {
        let mut sites = self.index.definition_sites(id);
        let (block, position) = sites.next()?;
        if sites.next().is_some() {
            return None;
        }
        let (owner, limit) = before;
        let dominates = if owner == block.id {
            position < limit
        } else {
            self.tree()?.dominates(block.id, owner)
        };
        dominates.then_some((block, position))
    }

    fn tree(&self) -> Option<&crate::control_graph::DominatorTree> {
        self.dominators
            .get_or_init(|| {
                let machine = self.index.machine();
                crate::control_graph::validate_control_graph(machine).ok()?;
                Some(crate::control_graph::dominators(machine))
            })
            .as_ref()
    }

    fn value_origin(
        &mut self,
        id: ValueId,
        value_type: ScalarType,
        before: Point,
        depth: usize,
    ) -> Option<()> {
        if self.index.value_type(id)? != value_type {
            return None;
        }
        let exact = if self.index.definition_sites(id).next().is_some() {
            let (block, position) = self.definition(id, before)?;
            let start = self.steps.len();
            let result = self.operation(
                &block.operations[position],
                block,
                position,
                value_type,
                depth,
            );
            if result.is_none() {
                self.steps.truncate(start);
            }
            result
        } else if let Some(incoming) = self.index.incoming_values(id) {
            if incoming.is_empty() {
                None
            } else {
                let start = self.steps.len();
                let mut ok = true;
                for (ordinal, (source, value)) in incoming.into_iter().enumerate() {
                    if self
                        .value(
                            value,
                            value_type,
                            (source.id, source.operations.len()),
                            depth + 1,
                        )
                        .is_none()
                    {
                        ok = false;
                        break;
                    }
                    if ordinal != 0 {
                        self.steps.push(Step::Union);
                    }
                }
                if ok {
                    Some(())
                } else {
                    self.steps.truncate(start);
                    None
                }
            }
        } else {
            let machine = self.index.machine();
            let formal = machine
                .parameters
                .iter()
                .find(|parameter| parameter.id == id)?;
            let name = ScalarTerm::value(formal.id, formal.scalar_type);
            machine.requires.iter().find_map(|predicate| {
                self.equated(
                    predicate,
                    &name,
                    &|term| Some(term.clone()),
                    before,
                    depth + 1,
                )
            })
        };
        if exact.is_some() {
            return Some(());
        }
        if !self.allow_interval_bounds {
            return None;
        }
        self.bounded_value(id, value_type, before, depth)
    }

    fn bounded_value(
        &mut self,
        id: ValueId,
        value_type: ScalarType,
        before: Point,
        depth: usize,
    ) -> Option<()> {
        let (min, max) = carrier_bounds(value_type)?;
        self.steps.push(Step::Bounds {
            low: min.clone(),
            high: max.clone(),
        });
        let machine = self.index.machine();
        if let Some(formal) = machine
            .parameters
            .iter()
            .find(|parameter| parameter.id == id)
        {
            let name = ScalarTerm::value(formal.id, formal.scalar_type);
            for predicate in &machine.requires {
                self.apply_inequalities(
                    predicate,
                    &name,
                    &|term| Some(term.clone()),
                    before,
                    &min,
                    &max,
                    depth + 1,
                );
            }
        }
        self.apply_branch_bounds(id, before, &min, &max, depth + 1);
        Some(())
    }

    fn apply_branch_bounds(
        &mut self,
        id: ValueId,
        before: Point,
        min: &BigInt,
        max: &BigInt,
        depth: usize,
    ) {
        let machine = self.index.machine();
        if before.0 == machine.entry {
            return;
        }
        let dominating: Vec<(ValueId, Point, bool)> = {
            let branches = self.branches.get_or_init(|| guards::branches(machine));
            if branches.is_empty() {
                return;
            }
            let Some(tree) = self.tree() else {
                return;
            };
            branches
                .iter()
                .filter(|branch| tree.dominates(branch.entered, before.0))
                .map(|branch| (branch.condition, branch.at, branch.when_true))
                .collect()
        };
        for (condition, at, when_true) in dominating {
            let Some(guards::Guard::Comparison(test)) = self.guard(condition, at, when_true, 0)
            else {
                continue;
            };
            let (other, is_upper, strict, equal) = if test.left == id && test.right != id {
                match (test.comparison, test.positive) {
                    (guards::Comparison::Equal, true) => (test.right, false, false, true),
                    (guards::Comparison::Less, true) => (test.right, true, true, false),
                    (guards::Comparison::Less, false) => (test.right, false, false, false),
                    (guards::Comparison::Equal, false) => continue,
                }
            } else if test.right == id && test.left != id {
                match (test.comparison, test.positive) {
                    (guards::Comparison::Equal, true) => (test.left, false, false, true),
                    (guards::Comparison::Less, true) => (test.left, false, true, false),
                    (guards::Comparison::Less, false) => (test.left, true, false, false),
                    (guards::Comparison::Equal, false) => continue,
                }
            } else {
                continue;
            };
            let Some(other_ty) = self.index.value_type(other) else {
                continue;
            };
            let start = self.steps.len();
            if equal {
                if self.value(other, other_ty, test.cut, depth + 1).is_some() {
                    self.steps.push(Step::Intersect);
                } else {
                    self.steps.truncate(start);
                }
            } else if is_upper {
                self.steps
                    .push(Step::Observation(ScalarRangeObservation::Literal(
                        min.clone(),
                    )));
                if self.value(other, other_ty, test.cut, depth + 1).is_some() {
                    if strict {
                        self.steps
                            .push(Step::Observation(ScalarRangeObservation::Literal(
                                BigInt::from_u64(1),
                            )));
                        self.steps.push(Step::Subtract);
                    }
                    self.steps.push(Step::Interval);
                    self.steps.push(Step::Intersect);
                } else {
                    self.steps.truncate(start);
                }
            } else if self.value(other, other_ty, test.cut, depth + 1).is_some() {
                if strict {
                    self.steps
                        .push(Step::Observation(ScalarRangeObservation::Literal(
                            BigInt::from_u64(1),
                        )));
                    self.steps.push(Step::Add);
                }
                self.steps
                    .push(Step::Observation(ScalarRangeObservation::Literal(
                        max.clone(),
                    )));
                self.steps.push(Step::Interval);
                self.steps.push(Step::Intersect);
            } else {
                self.steps.truncate(start);
            }
        }
    }

    fn apply_inequalities(
        &mut self,
        predicate: &Proposition,
        name: &ScalarTerm,
        rename: &impl Fn(&ScalarTerm) -> Option<ScalarTerm>,
        before: Point,
        min: &BigInt,
        max: &BigInt,
        depth: usize,
    ) {
        if self.visit(depth).is_none() {
            return;
        }
        match predicate {
            Proposition::Conjunction(parts) => {
                for part in parts {
                    self.apply_inequalities(part, name, rename, before, min, max, depth + 1);
                }
            }
            Proposition::Equal(lhs, rhs) if lhs == name && lhs != rhs => {
                let start = self.steps.len();
                if rename(rhs)
                    .and_then(|bound| self.term(&bound, before, depth + 1))
                    .is_some()
                {
                    self.steps.push(Step::Intersect);
                } else {
                    self.steps.truncate(start);
                }
            }
            Proposition::Equal(lhs, rhs) if rhs == name && lhs != rhs => {
                let start = self.steps.len();
                if rename(lhs)
                    .and_then(|bound| self.term(&bound, before, depth + 1))
                    .is_some()
                {
                    self.steps.push(Step::Intersect);
                } else {
                    self.steps.truncate(start);
                }
            }
            Proposition::LessOrEqual(lhs, rhs) | Proposition::LessThan(lhs, rhs) => {
                let strict = matches!(predicate, Proposition::LessThan(..));
                if lhs == name && lhs != rhs {
                    let start = self.steps.len();
                    self.steps
                        .push(Step::Observation(ScalarRangeObservation::Literal(
                            min.clone(),
                        )));
                    if rename(rhs)
                        .and_then(|bound| self.term(&bound, before, depth + 1))
                        .is_some()
                    {
                        if strict {
                            self.steps
                                .push(Step::Observation(ScalarRangeObservation::Literal(
                                    BigInt::from_u64(1),
                                )));
                            self.steps.push(Step::Subtract);
                        }
                        self.steps.push(Step::Interval);
                        self.steps.push(Step::Intersect);
                    } else {
                        self.steps.truncate(start);
                    }
                } else if rhs == name && lhs != rhs {
                    let start = self.steps.len();
                    if rename(lhs)
                        .and_then(|bound| self.term(&bound, before, depth + 1))
                        .is_some()
                    {
                        if strict {
                            self.steps
                                .push(Step::Observation(ScalarRangeObservation::Literal(
                                    BigInt::from_u64(1),
                                )));
                            self.steps.push(Step::Add);
                        }
                        self.steps
                            .push(Step::Observation(ScalarRangeObservation::Literal(
                                max.clone(),
                            )));
                        self.steps.push(Step::Interval);
                        self.steps.push(Step::Intersect);
                    } else {
                        self.steps.truncate(start);
                    }
                }
            }
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::Equal(..)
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
            | Proposition::DeclarationIdentity(_)
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. }
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => {}
        }
    }

    fn operation(
        &mut self,
        operation: &Operation,
        block: &Block,
        position: usize,
        value_type: ScalarType,
        depth: usize,
    ) -> Option<()> {
        let before = (block.id, position);
        match &operation.kind {
            OperationKind::IntegerConstant { value } => {
                self.steps
                    .push(Step::Observation(ScalarRangeObservation::Literal(
                        mathematical_integer(*value),
                    )));
                Some(())
            }
            OperationKind::ReadScalarApplication { application } => self.term(
                &ScalarTerm::Application {
                    application: *application,
                    scalar_type: value_type,
                },
                before,
                depth + 1,
            ),
            OperationKind::StorageAlignment { source } => {
                if !self.allow_interval_bounds {
                    return None;
                }
                let machine = self.index.machine();
                let (low, high) = crate::storage_alignment_bounds(
                    &self.module.types.structural_types,
                    machine,
                    source.place,
                    &source.path,
                );
                self.steps.push(Step::Bounds {
                    low: BigInt::from_u64(low),
                    high: BigInt::from_u64(high.unwrap_or(u64::MAX)),
                });
                Some(())
            }
            OperationKind::PrimitiveScalarRead { .. }
            | OperationKind::ScalarStructuralField { .. } => {
                let machine = self.index.machine();
                let at = (block.id, u32::try_from(position).ok()?);
                let sources = self.storage.sources(
                    self.rows,
                    machine,
                    at,
                    operation.result.scalar_ref()?.id,
                    value_type,
                )?;
                for (ordinal, ((block, position), term)) in sources.into_iter().enumerate() {
                    self.term(&term, (block, position as usize), depth + 1)?;
                    if ordinal != 0 {
                        self.steps.push(Step::Union);
                    }
                }
                Some(())
            }
            OperationKind::BoundaryCall {
                boundary,
                arguments,
                ..
            } if operation.static_reach_binding.is_none()
                && self.boundary_results != BoundaryResults::Ignored =>
            {
                let header = self.module.boundary_machine(*boundary)?;
                self.call_result(
                    header.scalar_contract_result()?,
                    &header.scalar_contract_parameters()?,
                    arguments,
                    header.scalar_ensures.iter(),
                    value_type,
                    before,
                    depth,
                )?;
                self.boundary_results = BoundaryResults::Used;
                Some(())
            }
            _ if operation.module_invocation().is_some() => {
                let invocation = operation.module_invocation()?;
                if invocation.required_contract.is_some()
                    || operation.static_reach_binding.is_some()
                {
                    return None;
                }
                let callee = self.module.machine(invocation.callee)?;
                self.call_result(
                    callee.result.scalar()?,
                    &callee.parameters,
                    invocation.arguments,
                    callee.ensures.iter().map(|clause| &clause.proposition),
                    value_type,
                    before,
                    depth,
                )
            }
            _ => {
                let semantics =
                    proof_bearing_scalar_leaf_semantics(operation, self.index).ok()??;
                self.term(semantics.denotation(), before, depth + 1)
            }
        }
    }

    /// A boundary contributes its public normal-result contract. A private
    /// provider body is never authority for the caller's bounds.
    fn call_result<'c>(
        &mut self,
        result: terminal_psi::ValueDeclaration,
        parameters: &[terminal_psi::ValueDeclaration],
        arguments: &[ValueId],
        clauses: impl Iterator<Item = &'c Proposition> + Clone,
        value_type: ScalarType,
        before: Point,
        depth: usize,
    ) -> Option<()> {
        if result.scalar_type != value_type || parameters.len() != arguments.len() {
            return None;
        }
        let rename = |expression: &ScalarTerm| {
            let mut complete = true;
            let mut expression = expression.clone();
            expression.remap_value_ids(|id| {
                let actual = parameters
                    .iter()
                    .position(|formal| formal.id == id)
                    .and_then(|index| arguments.get(index));
                if actual.is_none() {
                    complete = false;
                }
                actual.copied().unwrap_or(id)
            });
            complete.then_some(expression)
        };
        let name = ScalarTerm::value(result.id, value_type);
        if clauses
            .clone()
            .find_map(|clause| self.equated(clause, &name, &rename, before, depth + 1))
            .is_some()
        {
            return Some(());
        }
        if !self.allow_interval_bounds {
            return None;
        }
        let (min, max) = carrier_bounds(value_type)?;
        self.steps.push(Step::Bounds {
            low: min.clone(),
            high: max.clone(),
        });
        for clause in clauses {
            self.apply_inequalities(clause, &name, &rename, before, &min, &max, depth + 1);
        }
        Some(())
    }

    // A checked input or normal-result clause can name a ground expression.
    // A disjunction gives a bound only when every alternative supplies one.
    fn equated(
        &mut self,
        predicate: &Proposition,
        name: &ScalarTerm,
        rename: &impl Fn(&ScalarTerm) -> Option<ScalarTerm>,
        before: Point,
        depth: usize,
    ) -> Option<()> {
        self.visit(depth)?;
        let start = self.steps.len();
        let found = match predicate {
            Proposition::Equal(lhs, rhs) if lhs == name && lhs != rhs => {
                self.term(&rename(rhs)?, before, depth + 1)
            }
            Proposition::Equal(lhs, rhs) if rhs == name && lhs != rhs => {
                self.term(&rename(lhs)?, before, depth + 1)
            }
            Proposition::IntegerMathEqual(lhs, rhs)
                if math_matches_scalar(lhs, name) && lhs != rhs =>
            {
                self.math_term(rhs, rename, before, depth + 1)
            }
            Proposition::IntegerMathEqual(lhs, rhs)
                if math_matches_scalar(rhs, name) && lhs != rhs =>
            {
                self.math_term(lhs, rename, before, depth + 1)
            }
            Proposition::Conjunction(parts) => parts
                .iter()
                .find_map(|part| self.equated(part, name, rename, before, depth + 1)),
            Proposition::Disjunction(parts) if !parts.is_empty() => {
                parts.iter().enumerate().try_for_each(|(ordinal, part)| {
                    self.equated(part, name, rename, before, depth + 1)?;
                    if ordinal != 0 {
                        self.steps.push(Step::Union);
                    }
                    Some(())
                })
            }
            _ => None,
        };
        if found.is_none() {
            self.steps.truncate(start);
        }
        found
    }

    fn math_term(
        &mut self,
        term: &semantic_vocabulary::IntegerMathTerm,
        rename: &impl Fn(&ScalarTerm) -> Option<ScalarTerm>,
        before: Point,
        depth: usize,
    ) -> Option<()> {
        use semantic_vocabulary::IntegerMathTerm;
        self.visit(depth)?;
        match term {
            IntegerMathTerm::IntegerLiteral(lit) => {
                let mag = BigInt::from_u128(lit.magnitude());
                let value = if lit.negative() { mag.negate() } else { mag };
                self.steps
                    .push(Step::Observation(ScalarRangeObservation::Literal(value)));
                Some(())
            }
            IntegerMathTerm::MathValue { source_type, value } => {
                let scalar = ScalarTerm::value(*value, ScalarType::Integer(*source_type));
                self.term(&rename(&scalar)?, before, depth + 1)
            }
            IntegerMathTerm::Embed(scalar) => self.term(&rename(scalar)?, before, depth + 1),
            IntegerMathTerm::Add(left, right)
            | IntegerMathTerm::Subtract(left, right)
            | IntegerMathTerm::Multiply(left, right) => {
                self.math_term(left, rename, before, depth + 1)?;
                self.math_term(right, rename, before, depth + 1)?;
                self.steps.push(match term {
                    IntegerMathTerm::Add(..) => Step::Add,
                    IntegerMathTerm::Subtract(..) => Step::Subtract,
                    _ => Step::Multiply,
                });
                Some(())
            }
            _ => None,
        }
    }
}

fn math_matches_scalar(math: &semantic_vocabulary::IntegerMathTerm, name: &ScalarTerm) -> bool {
    use semantic_vocabulary::IntegerMathTerm;
    matches!(
        (math, name),
        (
            IntegerMathTerm::MathValue { source_type, value },
            ScalarTerm::Value {
                id,
                scalar_type: ScalarType::Integer(ty),
            }
        ) if value == id && source_type == ty
    ) || matches!(math, IntegerMathTerm::Embed(inner) if inner.as_ref() == name)
}

fn carrier_bounds(value_type: ScalarType) -> Option<(BigInt, BigInt)> {
    let integer = value_type.as_integer()?;
    Some((
        mathematical_integer(integer.minimum_value()?),
        mathematical_integer(integer.maximum_value()?),
    ))
}

fn mathematical_integer(value: IntegerValue) -> BigInt {
    match value {
        IntegerValue::Unsigned(value) => BigInt::from_u128(value),
        IntegerValue::Signed(value) => BigInt::from_i128(value),
    }
}
