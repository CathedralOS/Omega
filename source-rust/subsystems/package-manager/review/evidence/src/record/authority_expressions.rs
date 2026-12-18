// Closed structural runtime-requirement expression vocabulary used by crash review.

use super::contracts::PackageReviewArithmeticDomain;

pub type PackageReviewPrimitiveType = symbols::PrimitiveType;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PackageReviewStructuralPredicatePathSegment {
    Referent,
    Field(String),
    Case(String),
    FixedIndex(u64),
    RuntimeIndex(PackageReviewRuntimeIndex),
}

// Copies the checker's runtime-index coordinates verbatim.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PackageReviewRuntimeIndex {
    Parameter { position: u32 },
    AssignmentIndex { depth: u32 },
    StructuralField(PackageReviewStructuralParameterField),
    Local { position: u32 },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackageReviewStructuralParameterField {
    pub(crate) parameter_position: u32,
    pub(crate) path: Vec<PackageReviewStructuralPredicatePathSegment>,
}

impl PackageReviewStructuralParameterField {}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PackageReviewIntegerComparisonKind {
    Equal,
    LessThan,
    LessOrEqual,
}

pub type PackageReviewIeeeFloatComparisonKind = semantic_vocabulary::IeeeFloatComparisonKind;

pub type PackageReviewIntegerBinaryKind = semantic_vocabulary::IntegerBinaryKind;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct PackageReviewIntegerLiteralLanding {
    pub(crate) landed_type: PackageReviewPrimitiveType,
    pub(crate) arithmetic_domain: PackageReviewArithmeticDomain,
}

impl PackageReviewIntegerLiteralLanding {}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackageReviewIntegerLiteral {
    pub(crate) canonical_text: String,
    pub(crate) landing: Option<PackageReviewIntegerLiteralLanding>,
}

impl PackageReviewIntegerLiteral {}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackageReviewIntegerRange {
    pub(crate) minimum: String,
    pub(crate) maximum: String,
}

impl PackageReviewIntegerRange {}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PackageReviewScalarExpression {
    Parameter {
        position: usize,
        primitive_type: PackageReviewPrimitiveType,
    },
    Local {
        position: usize,
        primitive_type: PackageReviewPrimitiveType,
    },
    StructuralParameterField {
        parameter_position: u32,
        path: Vec<PackageReviewStructuralPredicatePathSegment>,
        primitive_type: PackageReviewPrimitiveType,
    },
    // Measures live carrier extent rather than allocated capacity.
    StructuralParameterByteLength {
        parameter_position: u32,
        path: Vec<PackageReviewStructuralPredicatePathSegment>,
    },
    // Retains ordered element selections and the final scalar projection so each index keeps its own extent obligation.
    StructuralParameterIndexedRead {
        parameter_position: u32,
        path: Vec<PackageReviewStructuralPredicatePathSegment>,
        index: Box<PackageReviewScalarExpression>,
        inner_indexes: Vec<PackageReviewScalarExpression>,
        element_path: Vec<PackageReviewStructuralPredicatePathSegment>,
        primitive_type: PackageReviewPrimitiveType,
    },
    IntegerLiteral(PackageReviewIntegerLiteral),
    IntegerBinary {
        kind: PackageReviewIntegerBinaryKind,
        primitive_type: PackageReviewPrimitiveType,
        left: Box<PackageReviewScalarExpression>,
        right: Box<PackageReviewScalarExpression>,
    },
    IntegerBitwiseNot {
        primitive_type: PackageReviewPrimitiveType,
        operand: Box<PackageReviewScalarExpression>,
    },
    IntegerWiden {
        primitive_type: PackageReviewPrimitiveType,
        operand: Box<PackageReviewScalarExpression>,
    },
    IntegerExactCast {
        primitive_type: PackageReviewPrimitiveType,
        operand: Box<PackageReviewScalarExpression>,
        range: PackageReviewIntegerRange,
    },
    // Observes storage bits under the target carrier without numeric conversion.
    RepresentationView {
        primitive_type: PackageReviewPrimitiveType,
        operand: Box<PackageReviewScalarExpression>,
    },
    Boolean(Box<PackageReviewBooleanExpression>),
    Float32Literal(u32), // Exact IEEE 754 binary32 interchange bits (preserving signed zero and NaN payload).
    Float64Literal(u64), // Exact IEEE 754 binary64 interchange bits (preserving signed zero and NaN payload).
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PackageReviewBooleanExpression {
    Constant(bool),
    Parameter {
        position: usize,
    },
    Local {
        position: usize,
    },
    StructuralParameterField {
        parameter_position: u32,
        path: Vec<PackageReviewStructuralPredicatePathSegment>,
    },
    Not(Box<PackageReviewBooleanExpression>),
    Equal {
        left: Box<PackageReviewBooleanExpression>,
        right: Box<PackageReviewBooleanExpression>,
    },
    IntegerComparison {
        kind: PackageReviewIntegerComparisonKind,
        left: Box<PackageReviewScalarExpression>,
        right: Box<PackageReviewScalarExpression>,
    },
    IeeeFloatComparison {
        kind: PackageReviewIeeeFloatComparisonKind,
        primitive_type: PackageReviewPrimitiveType,
        left: PackageReviewStructuralParameterField,
        right: PackageReviewStructuralParameterField,
    },
    ScalarIeeeFloatComparison {
        kind: PackageReviewIeeeFloatComparisonKind,
        left: Box<PackageReviewScalarExpression>,
        right: Box<PackageReviewScalarExpression>,
    },
    ByteSequenceEqual {
        left: PackageReviewStructuralParameterField,
        right: PackageReviewStructuralParameterField,
    },
    // Records proof identity of whole values rather than an executable field-by-field comparison.
    StructuralIdentity {
        left: PackageReviewStructuralParameterField,
        right: PackageReviewStructuralParameterField,
    },
    StructuralCaseMembership {
        subject: PackageReviewStructuralParameterField,
        case: String,
    },
    And {
        left: Box<PackageReviewBooleanExpression>,
        right: Box<PackageReviewBooleanExpression>,
    },
    Or {
        left: Box<PackageReviewBooleanExpression>,
        right: Box<PackageReviewBooleanExpression>,
    },
}
