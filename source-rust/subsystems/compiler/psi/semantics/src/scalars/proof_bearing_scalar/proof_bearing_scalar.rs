// Semantics and schema cohort for proof-bearing integer scalar leaf operations
// (`Exact` arithmetic/shifts/casts, plus wrapping/saturating division and
// remainder) and their `TrappingInteger` counterparts.
//
// Each operation tag is bound to a single `ProofBearingScalarLeafSchema` row in
// `ProofBearingScalarSemanticRow::ALL` and cross-checked once (via `OnceLock`)
// against `numerics::integer_policy::integer_policy_bridge` so the schema's goal
// shape cannot drift from the arithmetic-policy catalog. From a checked operation
// we construct its `ScalarTerm` denotation, derive the `CanonicalScalarGoal`
// from that term (in `canonical_goal.rs`), and emit `result == denotation` as
// the normal-path result equation. `TrappingInteger` operations reuse the exact
// same schema row and denotation builder so their completion predicate is
// guaranteed to match the `Exact` primitive's canonical goal.
//
// Scope boundary: this module only derives per-operation goals and result
// equations; it does not discharge proof obligations, track control-flow facts,
// or handle goal-free scalar leaves (which live in `leaf_operations/`).

use numerics::{
    arithmetic::ArithmeticDomain,
    integer_policy::{
        IntegerFormationCondition, IntegerPolicyBridge, IntegerPolicyPrimitive,
        integer_policy_bridge,
    },
};
use semantic_vocabulary::{
    IntegerType, ObligationId, Proposition, ScalarTerm, ScalarType, ValueId,
};
use terminal_psi::{Operation, OperationKind};

use crate::{
    OperationSemanticError, ScalarLeafCrashPolicy, ScalarLeafDenotation, ScalarLeafFactShape,
    ScalarLeafFrontierPolicy, ScalarLeafGoalShape, ScalarLeafOperandShape, ScalarLeafResultShape,
    ScalarLeafSchema, ScalarLeafWorkPolicy, ValueTypes,
};

pub(crate) mod canonical_goal;
use crate::operations::OperationSemanticTag;
use crate::scalars::scalar_leaf_semantics::integer_type;
use crate::scalars::scalar_leaf_semantics::value_term;
pub use canonical_goal::CanonicalScalarGoal;

pub(crate) type ProofBearingScalarLeafSchema = ScalarLeafSchema;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct ProofBearingIntegerPolicyBinding {
    primitive: IntegerPolicyPrimitive,
    policy: ArithmeticDomain,
}

impl ProofBearingIntegerPolicyBinding {
    pub const fn bridge(self) -> IntegerPolicyBridge {
        integer_policy_bridge(self.primitive, self.policy)
    }
}

pub(crate) const fn proof_bearing_integer_policy_binding(
    tag: OperationSemanticTag,
) -> Option<ProofBearingIntegerPolicyBinding> {
    let (primitive, policy) = match tag {
        OperationSemanticTag::ExactIntegerAdd => {
            (IntegerPolicyPrimitive::Add, ArithmeticDomain::Exact)
        }
        OperationSemanticTag::ExactIntegerSubtract => {
            (IntegerPolicyPrimitive::Subtract, ArithmeticDomain::Exact)
        }
        OperationSemanticTag::ExactIntegerMultiply => {
            (IntegerPolicyPrimitive::Multiply, ArithmeticDomain::Exact)
        }
        OperationSemanticTag::ExactIntegerDivide => {
            (IntegerPolicyPrimitive::Divide, ArithmeticDomain::Exact)
        }
        OperationSemanticTag::WrappingIntegerDivide => {
            (IntegerPolicyPrimitive::Divide, ArithmeticDomain::Wrapping)
        }
        OperationSemanticTag::SaturatingIntegerDivide => {
            (IntegerPolicyPrimitive::Divide, ArithmeticDomain::Saturating)
        }
        OperationSemanticTag::ExactIntegerRemainder => {
            (IntegerPolicyPrimitive::Remainder, ArithmeticDomain::Exact)
        }
        OperationSemanticTag::WrappingIntegerRemainder => (
            IntegerPolicyPrimitive::Remainder,
            ArithmeticDomain::Wrapping,
        ),
        OperationSemanticTag::SaturatingIntegerRemainder => (
            IntegerPolicyPrimitive::Remainder,
            ArithmeticDomain::Saturating,
        ),
        OperationSemanticTag::ExactIntegerShiftLeft => {
            (IntegerPolicyPrimitive::ShiftLeft, ArithmeticDomain::Exact)
        }
        OperationSemanticTag::ExactIntegerShiftRight => {
            (IntegerPolicyPrimitive::ShiftRight, ArithmeticDomain::Exact)
        }
        _ => return None,
    };
    Some(ProofBearingIntegerPolicyBinding { primitive, policy })
}

fn catalog_goal_shape(binding: ProofBearingIntegerPolicyBinding) -> Option<ScalarLeafGoalShape> {
    let bridge = binding.bridge();
    match (binding.primitive, bridge.formation_conditions) {
        (
            IntegerPolicyPrimitive::Add
            | IntegerPolicyPrimitive::Subtract
            | IntegerPolicyPrimitive::Multiply,
            [IntegerFormationCondition::ResultRepresentable],
        ) => Some(ScalarLeafGoalShape::ExactArithmeticRepresentable),
        (
            IntegerPolicyPrimitive::Divide | IntegerPolicyPrimitive::Remainder,
            [
                IntegerFormationCondition::NonZeroDivisor,
                IntegerFormationCondition::ResultRepresentable,
            ],
        ) => Some(ScalarLeafGoalShape::ExactDivisionDefined),
        (
            IntegerPolicyPrimitive::Divide | IntegerPolicyPrimitive::Remainder,
            [IntegerFormationCondition::NonZeroDivisor],
        ) => Some(ScalarLeafGoalShape::NonzeroDivisor),
        (
            IntegerPolicyPrimitive::ShiftLeft,
            [
                IntegerFormationCondition::ShiftCountWithinWidth,
                IntegerFormationCondition::ResultRepresentable,
            ],
        ) => Some(ScalarLeafGoalShape::ExactShiftLeftRepresentable),
        (
            IntegerPolicyPrimitive::ShiftRight,
            [IntegerFormationCondition::ShiftCountWithinWidth],
        ) => Some(ScalarLeafGoalShape::ExactShiftCount),
        _ => None,
    }
}

const fn proof_bearing_scalar_leaf(
    operands: ScalarLeafOperandShape,
    denotation: ScalarLeafDenotation,
    goal: ScalarLeafGoalShape,
) -> ProofBearingScalarLeafSchema {
    ProofBearingScalarLeafSchema {
        result: ScalarLeafResultShape::DeclaredInteger,
        operands,
        denotation,
        goal,
        fact: ScalarLeafFactShape::ResultEquation,
        crash: ScalarLeafCrashPolicy::CrashesUnlessGoal,
        work: ScalarLeafWorkPolicy::ConsumeOne,
        frontier: ScalarLeafFrontierPolicy::PreserveLocal,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct ProofBearingScalarSemanticRow {
    tag: OperationSemanticTag,
    schema: ProofBearingScalarLeafSchema,
}

impl ProofBearingScalarSemanticRow {
    pub const fn tag(self) -> OperationSemanticTag {
        self.tag
    }
}

macro_rules! proof_bearing_scalar_rows {
    ($( $tag:ident => ($operands:ident, $denotation:ident, $goal:ident) ),+ $(,)?) => {
        impl ProofBearingScalarSemanticRow {
            pub const fn for_tag(tag: OperationSemanticTag) -> Option<Self> {
                match tag {
                    $( OperationSemanticTag::$tag => Some(Self {
                        tag,
                        schema: proof_bearing_scalar_leaf(
                            ScalarLeafOperandShape::$operands,
                            ScalarLeafDenotation::$denotation,
                            ScalarLeafGoalShape::$goal,
                        ),
                    }), )+
                    _ => None,
                }
            }

            pub const ALL: [Self; proof_bearing_scalar_rows!(@count $( $tag )+)] = [
                $( Self {
                    tag: OperationSemanticTag::$tag,
                    schema: proof_bearing_scalar_leaf(
                        ScalarLeafOperandShape::$operands,
                        ScalarLeafDenotation::$denotation,
                        ScalarLeafGoalShape::$goal,
                    ),
                } ),+
            ];
        }

        crate::operations::operation_semantic_cohort! {
            rows: ProofBearingScalarSemanticRow,
            tags: PROOF_BEARING_SCALAR_TAGS,
            is_tag: is_proof_bearing_scalar_tag,
            exact_row: exact_proof_bearing_scalar_semantic_row_in,
            reject_unexpected: reject_unexpected_proof_bearing_scalar_rows,
            missing: MissingProofBearingScalarRow,
            duplicate: DuplicateProofBearingScalarRow,
            unexpected: UnexpectedProofBearingScalarRow,
            $( $tag ),+
        }
    };
    (@count $( $variant:ident )+) => {
        <[()]>::len(&[$(proof_bearing_scalar_rows!(@unit $variant)),+])
    };
    (@unit $variant:ident) => { () };
}

proof_bearing_scalar_rows! {
    IntegerExactCast => (ExactCastInteger, IntegerExactCast, ExactCastRepresentable),
    ExactIntegerShiftLeft => (IntegerShift, ExactIntegerShiftLeft, ExactShiftLeftRepresentable),
    ExactIntegerShiftRight => (IntegerShift, ExactIntegerShiftRight, ExactShiftCount),
    ExactIntegerAdd => (BinaryInteger, ExactIntegerAdd, ExactArithmeticRepresentable),
    ExactIntegerSubtract => (BinaryInteger, ExactIntegerSubtract, ExactArithmeticRepresentable),
    ExactIntegerMultiply => (BinaryInteger, ExactIntegerMultiply, ExactArithmeticRepresentable),
    ExactIntegerDivide => (BinaryInteger, ExactIntegerDivide, ExactDivisionDefined),
    ExactIntegerRemainder => (BinaryInteger, ExactIntegerRemainder, ExactDivisionDefined),
    WrappingIntegerDivide => (BinaryInteger, WrappingIntegerDivide, NonzeroDivisor),
    WrappingIntegerRemainder => (BinaryInteger, WrappingIntegerRemainder, NonzeroDivisor),
    SaturatingIntegerDivide => (BinaryInteger, SaturatingIntegerDivide, NonzeroDivisor),
    SaturatingIntegerRemainder => (BinaryInteger, SaturatingIntegerRemainder, NonzeroDivisor),
}

fn canonical_schema(tag: OperationSemanticTag) -> Option<ProofBearingScalarLeafSchema> {
    ProofBearingScalarSemanticRow::for_tag(tag).map(|row| row.schema)
}

pub(crate) fn validate_proof_bearing_scalar_semantic_rows(
    rows: &[ProofBearingScalarSemanticRow],
) -> Result<(), OperationSemanticError> {
    reject_unexpected_proof_bearing_scalar_rows(rows)?;
    for tag in PROOF_BEARING_SCALAR_TAGS {
        let row = exact_proof_bearing_scalar_semantic_row_in(tag, rows)?
            .expect("the requested tag belongs to the proof-bearing scalar cohort");
        if Some(row.schema) != canonical_schema(tag) {
            return Err(OperationSemanticError::ProofBearingScalarSchemaMismatch(
                tag,
            ));
        }
        if let Some(binding) = proof_bearing_integer_policy_binding(tag)
            && catalog_goal_shape(binding) != Some(row.schema.goal)
        {
            return Err(OperationSemanticError::ProofBearingScalarSchemaMismatch(
                tag,
            ));
        }
    }
    Ok(())
}

fn ensure_canonical_proof_bearing_scalar_rows_valid() -> Result<(), OperationSemanticError> {
    static VALIDATED: std::sync::OnceLock<Result<(), OperationSemanticError>> =
        std::sync::OnceLock::new();
    VALIDATED
        .get_or_init(|| {
            validate_proof_bearing_scalar_semantic_rows(&ProofBearingScalarSemanticRow::ALL)
        })
        .clone()
}

pub(crate) fn proof_bearing_scalar_semantic_row(
    operation: &OperationKind,
) -> Result<Option<ProofBearingScalarSemanticRow>, OperationSemanticError> {
    let Some(row) =
        ProofBearingScalarSemanticRow::for_tag(OperationSemanticTag::for_operation(operation))
    else {
        return Ok(None);
    };
    ensure_canonical_proof_bearing_scalar_rows_valid()?;
    Ok(Some(row))
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProofBearingScalarLeafSemantics {
    tag: OperationSemanticTag,
    schema: ProofBearingScalarLeafSchema,
    obligation: ObligationId, // Caller-owned proof obligation discharged by `canonical_goal`.
    canonical_goal: CanonicalScalarGoal, // Always matches `schema.goal`; verified before construction.
    denotation: ScalarTerm,
    result_equation: Proposition, // `Equal(result_value, denotation)` valid only when `canonical_goal` holds.
}

impl ProofBearingScalarLeafSemantics {
    pub const fn tag(&self) -> OperationSemanticTag {
        self.tag
    }

    pub const fn schema(&self) -> ProofBearingScalarLeafSchema {
        self.schema
    }

    pub const fn obligation(&self) -> ObligationId {
        self.obligation
    }

    pub const fn canonical_goal(&self) -> &CanonicalScalarGoal {
        &self.canonical_goal
    }

    pub const fn denotation(&self) -> &ScalarTerm {
        &self.denotation
    }

    pub const fn result_equation(&self) -> &Proposition {
        &self.result_equation
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ProofBearingInputs {
    Unary(ValueId),
    Binary(ValueId, ValueId),
}

fn proof_bearing_inputs(operation: &OperationKind) -> Option<(ProofBearingInputs, ObligationId)> {
    match operation {
        OperationKind::IntegerExactCast {
            operand,
            obligation,
        } => Some((ProofBearingInputs::Unary(*operand), *obligation)),
        OperationKind::ExactIntegerShiftLeft {
            value,
            count,
            obligation,
        }
        | OperationKind::ExactIntegerShiftRight {
            value,
            count,
            obligation,
        } => Some((ProofBearingInputs::Binary(*value, *count), *obligation)),
        OperationKind::ExactIntegerAdd {
            left,
            right,
            obligation,
        }
        | OperationKind::ExactIntegerSubtract {
            left,
            right,
            obligation,
        }
        | OperationKind::ExactIntegerMultiply {
            left,
            right,
            obligation,
        }
        | OperationKind::ExactIntegerDivide {
            left,
            right,
            obligation,
        }
        | OperationKind::ExactIntegerRemainder {
            left,
            right,
            obligation,
        }
        | OperationKind::WrappingIntegerDivide {
            left,
            right,
            obligation,
        }
        | OperationKind::WrappingIntegerRemainder {
            left,
            right,
            obligation,
        }
        | OperationKind::SaturatingIntegerDivide {
            left,
            right,
            obligation,
        }
        | OperationKind::SaturatingIntegerRemainder {
            left,
            right,
            obligation,
        } => Some((ProofBearingInputs::Binary(*left, *right), *obligation)),
        _ => None,
    }
}

fn require_integer_type(
    tag: OperationSemanticTag,
    scalar_type: ScalarType,
) -> Result<IntegerType, OperationSemanticError> {
    match scalar_type {
        ScalarType::Integer(integer_type) => Ok(integer_type),
        ScalarType::BooleanBits(_) | ScalarType::IeeeFloat(_) | ScalarType::Callable(_) => {
            Err(OperationSemanticError::OperandShapeMismatch(tag))
        }
    }
}

/// Return the exact term and the checked operand carrier used in its failure rule.
/// Arithmetic observes the right operand, shifts the count and conversions the source.
fn build_denotation(
    tag: OperationSemanticTag,
    schema: ProofBearingScalarLeafSchema,
    inputs: ProofBearingInputs,
    result_type: IntegerType,
    value_types: &(impl ValueTypes + ?Sized),
) -> Result<(ScalarTerm, IntegerType), OperationSemanticError> {
    let invalid = || OperationSemanticError::DenotationShapeMismatch(tag);
    let built = match (schema.operands, schema.denotation, inputs) {
        (
            ScalarLeafOperandShape::ExactCastInteger,
            ScalarLeafDenotation::IntegerExactCast,
            ProofBearingInputs::Unary(operand),
        ) => {
            let operand = value_term(operand, value_types)?;
            let source_type = integer_type(&operand).ok_or_else(invalid)?;
            let term = ScalarTerm::integer_exact_cast(source_type, result_type, operand)
                .map_err(OperationSemanticError::InvalidProposition)?;
            (term, source_type)
        }
        (
            ScalarLeafOperandShape::IntegerShift,
            ScalarLeafDenotation::ExactIntegerShiftLeft,
            ProofBearingInputs::Binary(value, count),
        )
        | (
            ScalarLeafOperandShape::IntegerShift,
            ScalarLeafDenotation::ExactIntegerShiftRight,
            ProofBearingInputs::Binary(value, count),
        ) => {
            let value = value_term(value, value_types)?;
            let count = value_term(count, value_types)?;
            if integer_type(&value) != Some(result_type) {
                return Err(OperationSemanticError::OperandShapeMismatch(tag));
            }
            let count_type = integer_type(&count).ok_or_else(invalid)?;
            let term = match schema.denotation {
                ScalarLeafDenotation::ExactIntegerShiftLeft => {
                    ScalarTerm::exact_integer_shift_left(result_type, count_type, value, count)
                }
                ScalarLeafDenotation::ExactIntegerShiftRight => {
                    ScalarTerm::exact_integer_shift_right(result_type, count_type, value, count)
                }
                _ => unreachable!("matched exact-shift denotation"),
            }
            .map_err(OperationSemanticError::InvalidProposition)?;
            (term, count_type)
        }
        (
            ScalarLeafOperandShape::BinaryInteger,
            denotation,
            ProofBearingInputs::Binary(left, right),
        ) => {
            let left = value_term(left, value_types)?;
            let right = value_term(right, value_types)?;
            let operand_shape = || OperationSemanticError::OperandShapeMismatch(tag);
            let left_type = integer_type(&left).ok_or_else(operand_shape)?;
            let right_type = integer_type(&right).ok_or_else(operand_shape)?;
            let operands_match = match denotation {
                ScalarLeafDenotation::ExactIntegerAdd => {
                    result_type.admits_exact_add_operands(left_type, right_type)
                }
                ScalarLeafDenotation::ExactIntegerSubtract => {
                    result_type.admits_exact_subtract_operands(left_type, right_type)
                }
                _ => left_type == result_type && right_type == result_type,
            };
            if !operands_match {
                return Err(OperationSemanticError::OperandShapeMismatch(tag));
            }
            let constructor = match denotation {
                ScalarLeafDenotation::ExactIntegerAdd => ScalarTerm::exact_integer_add,
                ScalarLeafDenotation::ExactIntegerSubtract => ScalarTerm::exact_integer_subtract,
                ScalarLeafDenotation::ExactIntegerMultiply => ScalarTerm::exact_integer_multiply,
                ScalarLeafDenotation::ExactIntegerDivide => ScalarTerm::exact_integer_divide,
                ScalarLeafDenotation::ExactIntegerRemainder => ScalarTerm::exact_integer_remainder,
                ScalarLeafDenotation::WrappingIntegerDivide => ScalarTerm::wrapping_integer_divide,
                ScalarLeafDenotation::WrappingIntegerRemainder => {
                    ScalarTerm::wrapping_integer_remainder
                }
                ScalarLeafDenotation::SaturatingIntegerDivide => {
                    ScalarTerm::saturating_integer_divide
                }
                ScalarLeafDenotation::SaturatingIntegerRemainder => {
                    ScalarTerm::saturating_integer_remainder
                }
                _ => return Err(invalid()),
            };
            let term = constructor(result_type, left, right)
                .map_err(OperationSemanticError::InvalidProposition)?;
            (term, right_type)
        }
        _ => return Err(OperationSemanticError::OperandShapeMismatch(tag)),
    };
    Ok(built)
}

pub fn proof_bearing_scalar_leaf_semantics(
    operation: &Operation,
    value_types: &(impl ValueTypes + ?Sized),
) -> Result<Option<ProofBearingScalarLeafSemantics>, OperationSemanticError> {
    let Some(row) = proof_bearing_scalar_semantic_row(&operation.kind)? else {
        return Ok(None);
    };
    let tag = row.tag();
    let result = operation
        .result
        .scalar_ref()
        .ok_or(OperationSemanticError::MissingScalarResult(tag))?;
    let result_type = require_integer_type(tag, result.scalar_type)?;
    let (inputs, obligation) = proof_bearing_inputs(&operation.kind)
        .ok_or(OperationSemanticError::OperandShapeMismatch(tag))?;
    let (denotation, _) = build_denotation(tag, row.schema, inputs, result_type, value_types)?;
    let canonical_goal = CanonicalScalarGoal::for_term(&denotation)?.ok_or(
        OperationSemanticError::ProofBearingScalarSchemaMismatch(tag),
    )?;
    if canonical_goal.shape() != row.schema.goal
        || row.schema.fact != ScalarLeafFactShape::ResultEquation
        || row.schema.crash != ScalarLeafCrashPolicy::CrashesUnlessGoal
        || row.schema.work != ScalarLeafWorkPolicy::ConsumeOne
        || row.schema.frontier != ScalarLeafFrontierPolicy::PreserveLocal
    {
        return Err(OperationSemanticError::ProofBearingScalarSchemaMismatch(
            tag,
        ));
    }
    Ok(Some(ProofBearingScalarLeafSemantics {
        tag,
        schema: row.schema,
        obligation,
        canonical_goal,
        denotation: denotation.clone(),
        result_equation: Proposition::Equal(
            ScalarTerm::value(result.id, result.scalar_type),
            denotation,
        ),
    }))
}

pub(crate) fn proof_bearing_scalar_leaf_denotation(
    operation: &Operation,
    value_types: &(impl ValueTypes + ?Sized),
) -> Result<Option<ScalarTerm>, OperationSemanticError> {
    let Some(row) = proof_bearing_scalar_semantic_row(&operation.kind)? else {
        return Ok(None);
    };
    let tag = row.tag();
    let result = operation
        .result
        .scalar_ref()
        .ok_or(OperationSemanticError::MissingScalarResult(tag))?;
    let result_type = require_integer_type(tag, result.scalar_type)?;
    let (inputs, _) = proof_bearing_inputs(&operation.kind)
        .ok_or(OperationSemanticError::OperandShapeMismatch(tag))?;
    let (denotation, _) = build_denotation(tag, row.schema, inputs, result_type, value_types)?;
    let canonical_goal = CanonicalScalarGoal::for_term(&denotation)?.ok_or(
        OperationSemanticError::ProofBearingScalarSchemaMismatch(tag),
    )?;
    if canonical_goal.shape() != row.schema.goal
        || row.schema.fact != ScalarLeafFactShape::ResultEquation
        || row.schema.crash != ScalarLeafCrashPolicy::CrashesUnlessGoal
        || row.schema.work != ScalarLeafWorkPolicy::ConsumeOne
        || row.schema.frontier != ScalarLeafFrontierPolicy::PreserveLocal
    {
        return Err(OperationSemanticError::ProofBearingScalarSchemaMismatch(
            tag,
        ));
    }
    Ok(Some(denotation))
}

/// What one `TrappingInteger` operation means: it completes exactly
/// where the Exact primitive it names is defined, and then computes that
/// primitive's result.
///
/// numeric_values.md, "Overflow policies": the operation "is its own
/// `Trap` site" under "the primitive's exact crash predicate", and
/// "Policy operators": "On normal return the result equals the
/// operation-specific mathematical denotation of the unsuffixed
/// primitive". So the crash predicate is the negation of the Exact
/// primitive's canonical goal, and the result equation is the Exact
/// primitive's, both built by the one Exact row for that primitive.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TrappingIntegerSemantics {
    result_type: IntegerType,
    operand_type: IntegerType, // Right operand (arithmetic), count (shift), or source (convert) for failure rules.
    completes: CanonicalScalarGoal, // Negation of this goal is the `Trap` crash predicate.
    result_equation: Proposition, // Holds on the normal (non-trapping) successor.
}

impl TrappingIntegerSemantics {
    /// The result carrier and the right operand, shift count or conversion source
    /// whose checked type specifies this primitive's failure rule.
    pub const fn failure_carriers(&self) -> (IntegerType, IntegerType) {
        (self.result_type, self.operand_type)
    }

    /// The condition under which the operation does not trap.
    pub const fn completes(&self) -> &CanonicalScalarGoal {
        &self.completes
    }

    /// What the result equals on the normal successor.
    pub const fn result_equation(&self) -> &Proposition {
        &self.result_equation
    }

    pub(crate) fn into_result_equation(self) -> Proposition {
        self.result_equation
    }
}

/// Derive a Trapping operation's completion predicate and normal result
/// from the same canonical primitive used by its Exact counterpart.
pub fn trapping_integer_semantics(
    operation: &Operation,
    value_types: &(impl ValueTypes + ?Sized),
) -> Result<Option<TrappingIntegerSemantics>, OperationSemanticError> {
    use terminal_psi::TrappingIntegerOperation as Trapping;
    let OperationKind::TrappingInteger {
        operation: trapping,
    } = operation.kind
    else {
        return Ok(None);
    };
    let tag = OperationSemanticTag::TrappingInteger;
    let (exact, inputs) = match trapping {
        Trapping::Add { left, right } => (
            OperationSemanticTag::ExactIntegerAdd,
            ProofBearingInputs::Binary(left, right),
        ),
        Trapping::Subtract { left, right } => (
            OperationSemanticTag::ExactIntegerSubtract,
            ProofBearingInputs::Binary(left, right),
        ),
        Trapping::Multiply { left, right } => (
            OperationSemanticTag::ExactIntegerMultiply,
            ProofBearingInputs::Binary(left, right),
        ),
        Trapping::Divide { left, right } => (
            OperationSemanticTag::ExactIntegerDivide,
            ProofBearingInputs::Binary(left, right),
        ),
        Trapping::Remainder { left, right } => (
            OperationSemanticTag::ExactIntegerRemainder,
            ProofBearingInputs::Binary(left, right),
        ),
        Trapping::ShiftLeft { value, count } => (
            OperationSemanticTag::ExactIntegerShiftLeft,
            ProofBearingInputs::Binary(value, count),
        ),
        Trapping::ShiftRight { value, count } => (
            OperationSemanticTag::ExactIntegerShiftRight,
            ProofBearingInputs::Binary(value, count),
        ),
        Trapping::Convert { operand } => (
            OperationSemanticTag::IntegerExactCast,
            ProofBearingInputs::Unary(operand),
        ),
    };
    let schema =
        canonical_schema(exact).ok_or(OperationSemanticError::OperandShapeMismatch(tag))?;
    let result = operation
        .result
        .scalar_ref()
        .ok_or(OperationSemanticError::MissingScalarResult(tag))?;
    let result_type = require_integer_type(tag, result.scalar_type)?;
    let (denotation, operand_type) =
        build_denotation(exact, schema, inputs, result_type, value_types)?;
    let completes = CanonicalScalarGoal::for_term(&denotation)?.ok_or(
        OperationSemanticError::ProofBearingScalarSchemaMismatch(exact),
    )?;
    if completes.shape() != schema.goal {
        return Err(OperationSemanticError::ProofBearingScalarSchemaMismatch(
            exact,
        ));
    }
    Ok(Some(TrappingIntegerSemantics {
        result_type,
        operand_type,
        completes,
        result_equation: Proposition::Equal(
            ScalarTerm::value(result.id, result.scalar_type),
            denotation,
        ),
    }))
}

#[cfg(test)]
mod formation_tests;

#[cfg(test)]
mod cohort_tests {
    use super::*;

    #[test]
    fn every_proof_bearing_scalar_row_matches_for_tag_and_validates() {
        validate_proof_bearing_scalar_semantic_rows(&ProofBearingScalarSemanticRow::ALL)
            .expect("every declared proof-bearing scalar row must match its schema validator");
        for row in ProofBearingScalarSemanticRow::ALL {
            assert_eq!(ProofBearingScalarSemanticRow::for_tag(row.tag()), Some(row));
        }
    }
}
