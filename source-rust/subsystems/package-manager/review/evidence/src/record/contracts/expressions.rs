// Denotational contract expression, static argument, evidence lane, and
// operator overload vocabulary for package review. Every form here is a
// target-neutral semantic term that can be structurally validated against a
// binder telescope without re-parsing canonical type strings or replaying
// compiler state.
//
// `PackageReviewContractStaticArgument` preserves static arguments across
// generic type/const/machine binders, structured const values, concrete
// machines, and lifetime-free closed conformance applications.
// `PackageReviewContractCallTarget` keeps nominal callables, root builtin
// slots, byte-sequence predicates, and compiler-owned opaque `ProofView` atoms
// in disjoint variants. `PackageReviewOperatorCoordinate` identifies operator
// overloads by nominal path plus canonical parameter and result dispatch strings
// (compared against framed policy requirements in `operator_policy`).

// `PackageReviewCallableSupply` classifies how a callable is supplied on the
// callable envelope, but intentionally does not carry external binding identity;
// external bindings are projected separately as executable-supply trust rows.

use crate::record::PackageReviewNominalIdentity;
use crate::record::PackageReviewTypeIdentity;
use crate::record::accessors::field_projection_accessors;
use symbols::BuiltinFunction;
mod operator_policy;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackageReviewCallableSupply {
    CheckedBody,
    Requirement,
    TopLevelRequirement,
    Boundary,
    AdmissionClaim,
    ExternalRealization,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackageReviewContractKind {
    Requires,
    Ensures,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackageReviewContractBinaryOperator {
    Add,
    And,
    BitwiseAnd,
    BitwiseOr,
    BitwiseXor,
    Divide,
    Equal,
    Greater,
    GreaterOrEqual,
    Less,
    LessOrEqual,
    Modulo,
    Multiply,
    NotEqual,
    Or,
    ShiftLeft,
    ShiftRight,
    Subtract,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackageReviewContractUnaryOperator {
    BitwiseNot,
    LogicalNot,
    Dereference,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackageReviewReferenceAccess {
    Shared,
    Mutable,
    WriteOnly,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackageReviewAtomicLoadOrdering {
    NoOrdering,
    Receive,
    GlobalOrder,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackageReviewArithmeticDomain {
    Exact,
    Wrapping,
    Saturating,
    Trapping,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackageReviewCastForm {
    Value,
    Recast(PackageReviewReferenceAccess),
    KeepDomain,
    RemoveDomain,
    AddDomain,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackageReviewLayoutQueryKind {
    Size,
    Alignment,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackageReviewContractStaticArgument {
    Type(PackageReviewTypeIdentity),
    GenericTypeBinder(u32),
    GenericType {
        base: PackageReviewTypeIdentity,
        lifetime_arguments: Vec<u32>,
        arguments: Vec<PackageReviewContractStaticArgument>,
    },
    ConstInteger(String),
    ConstBoolean(bool),
    ConstStructured {
        declared_type: PackageReviewTypeIdentity,
        canonical_value_encoding: String,
    },
    GenericConstBinder(u32),
    GenericMachineBinder(u32),
    ConcreteMachine(PackageReviewNominalIdentity),
    ConformanceApplication {
        declaration: PackageReviewNominalIdentity,
        arguments: Vec<PackageReviewContractStaticArgument>,
        trait_identity: PackageReviewNominalIdentity,
        trait_arguments: Vec<PackageReviewTypeIdentity>,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackageReviewByteSequencePredicate {
    ValidUtf8,
    NoNul,
    AsciiOnly,
    NonEmpty,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackageReviewContractCallTarget {
    Nominal(PackageReviewNominalIdentity),
    BuiltinFunction(BuiltinFunction),
    ByteSequencePredicate(PackageReviewByteSequencePredicate),
    ProofView { name: String },
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackageReviewContractEvidenceTerm {
    pub(crate) owner: PackageReviewNominalIdentity,
    pub(crate) kind: PackageReviewContractKind,
    pub(crate) lane_position: u32,
}

impl PackageReviewContractEvidenceTerm {
    field_projection_accessors!(borrowed owner: &PackageReviewNominalIdentity);
    field_projection_accessors!(copied kind: PackageReviewContractKind, lane_position: u32);
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackageReviewContractEvidenceArgument {
    pub(crate) lane_position: u32,
    pub(crate) source: PackageReviewContractEvidenceTerm,
    pub(crate) parameter: PackageReviewContractEvidenceTerm,
}

impl PackageReviewContractEvidenceArgument {
    field_projection_accessors!(copied lane_position: u32);
    field_projection_accessors!(borrowed source: &PackageReviewContractEvidenceTerm);
    field_projection_accessors!(borrowed parameter: &PackageReviewContractEvidenceTerm);
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackageReviewOperatorCoordinate {
    pub identity: PackageReviewNominalIdentity,
    pub parameter_dispatch: String, // Non-empty canonical parameter dispatch string.
    pub result_dispatch: String, // Empty when result type does not participate in overload dispatch.
}

impl PackageReviewOperatorCoordinate {
    field_projection_accessors!(borrowed identity: &PackageReviewNominalIdentity);
    pub fn result_dispatch(&self) -> &str {
        &self.result_dispatch
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackageReviewOperatorRealization {
    pub(crate) coordinate: PackageReviewOperatorCoordinate,
    pub(crate) alias: Option<String>,
}

impl PackageReviewOperatorRealization {
    field_projection_accessors!(borrowed coordinate: &PackageReviewOperatorCoordinate);

    pub fn alias(&self) -> Option<&str> {
        self.alias.as_deref()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackageReviewContractOperatorMeaning {
    Builtin,
    Declared(PackageReviewOperatorCoordinate),
}

impl PackageReviewContractCallTarget {}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackageReviewContractExpression {
    Constant {
        declared_type: PackageReviewTypeIdentity,
        meaning: Box<super::PackageReviewConstMeaning>,
    },
    LayoutQuery {
        kind: PackageReviewLayoutQueryKind,
        operand: PackageReviewTypeIdentity,
    },
    TypeEquality {
        left: PackageReviewTypeIdentity,
        right: PackageReviewTypeIdentity,
        negated: bool,
    },
    Boolean(bool),
    Integer(String),
    Float(PackageReviewFloatLiteral),
    Array(Vec<PackageReviewContractExpression>),
    Constructor {
        data: PackageReviewNominalIdentity,
        case: Option<PackageReviewNominalIdentity>,
        fields: Vec<PackageReviewConstructorField>,
    },
    Indexed {
        meaning: PackageReviewContractOperatorMeaning,
        collection: Box<PackageReviewContractExpression>,
        index: Box<PackageReviewContractExpression>,
    },
    Range {
        start: Option<Box<PackageReviewContractExpression>>,
        end: Option<Box<PackageReviewContractExpression>>,
        end_inclusive: bool,
    },
    ByteSequence(Vec<u8>),
    DomainSubject,
    Parameter(u32),
    Result,
    GenericBinder(u32),
    CallbackResultRelation {
        binder: u32,
        arguments: Vec<PackageReviewContractExpression>,
    },
    BuiltinTypeMember(symbols::BuiltinTypeMember),
    Nominal(PackageReviewNominalIdentity),
    CaseMembership {
        subject: Box<PackageReviewContractExpression>,
        case: PackageReviewNominalIdentity,
    },
    Reference {
        access: PackageReviewReferenceAccess,
        target: Box<PackageReviewContractExpression>,
    },
    AtomicLoad {
        value: Box<PackageReviewContractExpression>,
        ordering: PackageReviewAtomicLoadOrdering,
    },
    ZeroValue(PackageReviewTypeIdentity),
    CollectionLength {
        collection: Box<PackageReviewContractExpression>,
    },
    CollectionCapacity {
        collection: Box<PackageReviewContractExpression>,
    },
    Member {
        receiver: Box<PackageReviewContractExpression>,
        member: PackageReviewNominalIdentity,
        case_variant: Option<PackageReviewNominalIdentity>,
    },
    Cast {
        value: Box<PackageReviewContractExpression>,
        target: PackageReviewTypeIdentity,
        arithmetic_domain: PackageReviewArithmeticDomain,
        semantic_domain: Option<PackageReviewNominalIdentity>,
        semantic_domain_arguments: Vec<PackageReviewTypeIdentity>,
        form: PackageReviewCastForm,
    },
    Call {
        receiver: Option<Box<PackageReviewContractExpression>>,
        target: PackageReviewContractCallTarget,
        static_arguments: Vec<PackageReviewContractStaticArgument>,
        evidence_arguments: Vec<PackageReviewContractEvidenceArgument>,
        arguments: Vec<PackageReviewContractExpression>,
    },
    Binary {
        meaning: PackageReviewContractOperatorMeaning,
        operator: PackageReviewContractBinaryOperator,
        left: Box<PackageReviewContractExpression>,
        right: Box<PackageReviewContractExpression>,
    },
    Unary {
        operator: PackageReviewContractUnaryOperator,
        operand: Box<PackageReviewContractExpression>,
    },
    Match {
        subjects: Vec<PackageReviewContractExpression>,
        arms: Vec<PackageReviewMatchArm>,
    },
    SavedSubject {
        depth: u32, // Zero-based index into enclosing `Match` subject stack; must be < active subject count.
        case_component: bool, // When true, `pattern_head` must be `Some`.
        pattern_head: Option<PackageReviewNominalIdentity>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackageReviewMatchArm {
    pub patterns: Vec<PackageReviewMatchPattern>,
    pub guard: Option<PackageReviewContractExpression>,
    pub value: PackageReviewContractExpression,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackageReviewMatchPattern {
    Wildcard,
    Value(PackageReviewContractExpression),
    Destructure {
        head: Option<PackageReviewNominalIdentity>,
        application_type: Option<PackageReviewTypeIdentity>,
        fields: Vec<PackageReviewMatchField>,
        has_rest: bool,
        guard: Option<Box<PackageReviewContractExpression>>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackageReviewMatchField {
    pub field: PackageReviewNominalIdentity,
    pub case_component: bool,
    pub action: PackageReviewMatchFieldAction,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackageReviewMatchFieldAction {
    Bind,
    Equal(PackageReviewContractExpression),
    Waive,
}

// Exact IEEE-754 bit patterns so float literals compare and hash deterministically
// (including -0.0 and distinct NaN payloads) without `f32`/`f64` partial ordering.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackageReviewFloatLiteral {
    F32(u32),
    F64(u64),
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackageReviewConstructorField {
    pub field: PackageReviewNominalIdentity,
    pub value: PackageReviewContractExpression,
}

impl PackageReviewConstructorField {}
