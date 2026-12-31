// Canonical semantic catalog mapping every `OperationKind` variant to its
// stable schema identity, custody class, and optional goal-free scalar leaf schema.
//
// `operation_semantic_rows!` generates `OperationSemanticTag` and
// `OperationSemanticRow::ALL` in lockstep, and a compile-time `const` assertion
// verifies that `OperationSemanticRow::ALL[tag as usize].tag == tag`. That
// invariant lets `operation_semantic_row` index directly in O(1) without
// scanning or hashing. We also export `operation_semantic_cohort!` so
// downstream semantic tables (proof-bearing scalar rows, structural effect
// rows) declare their exact subset of tags and reject missing, duplicate, or
// out-of-cohort entries uniformly.

// This file defines the static operation taxonomy and lookup helpers only.
// Per-operation proof obligations and denotation builders live in the scalar
// and structural submodules that consume these rows.

use crate::scalars::scalar_leaf_schema::goal_free_scalar_leaf;
use crate::{
    ScalarLeafDenotation, ScalarLeafOperandShape, ScalarLeafResultShape, ScalarLeafSchema,
};
use semantic_vocabulary::{IntegerType, PropositionError, ScalarType, ValueId};
use terminal_psi::OperationKind;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum OperationSemanticCustody {
    LeafDenotation,
    CallComposition,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct OperationSemanticRow {
    pub(crate) tag: OperationSemanticTag, // Must equal this row's index in `OperationSemanticRow::ALL`.
    pub(crate) identity: &'static str, // Stable schema/algebra URI used in digests and diagnostics.
    pub(crate) custody: OperationSemanticCustody,
    pub(crate) goal_free_scalar_leaf: Option<ScalarLeafSchema>, // Present for pure scalar ops needing no proof goals.
}

impl OperationSemanticRow {
    pub const fn custody(self) -> OperationSemanticCustody {
        self.custody
    }

    pub(crate) const fn goal_free_scalar_leaf(self) -> Option<ScalarLeafSchema> {
        self.goal_free_scalar_leaf
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OperationSemanticError {
    MissingRow(OperationSemanticTag),
    DuplicateRow(OperationSemanticTag),
    MissingScalarResult(OperationSemanticTag),
    UnknownValue(ValueId),
    ResultShapeMismatch(OperationSemanticTag),
    OperandShapeMismatch(OperationSemanticTag),
    DenotationShapeMismatch(OperationSemanticTag),
    MissingProofBearingScalarRow(OperationSemanticTag),
    DuplicateProofBearingScalarRow(OperationSemanticTag),
    UnexpectedProofBearingScalarRow(OperationSemanticTag),
    ProofBearingScalarSchemaMismatch(OperationSemanticTag),
    MissingStructuralEffectRow(OperationSemanticTag),
    DuplicateStructuralEffectRow(OperationSemanticTag),
    UnexpectedStructuralEffectRow(OperationSemanticTag),
    StructuralEffectSchemaMismatch(OperationSemanticTag),
    StructuralEffectResultShapeMismatch(OperationSemanticTag),
    StructuralEffectActionShapeMismatch(OperationSemanticTag),
    NonzeroDivisorRequiresFixedInteger(IntegerType),
    NonzeroDivisorTypeMismatch {
        declared: IntegerType,
        actual: ScalarType,
    },
    ExactDivisionRequiresFixedInteger(IntegerType),
    ExactDivisionOperandTypeMismatch {
        declared: IntegerType,
        left: ScalarType,
        right: ScalarType,
    },
    ExactShiftCountRequiresFixedValueInteger(IntegerType),
    ExactShiftCountRequiresFixedCountInteger(IntegerType),
    ExactShiftCountTypeMismatch {
        declared: IntegerType,
        actual: ScalarType,
    },
    ExactShiftLeftValueTypeMismatch {
        declared: IntegerType,
        actual: ScalarType,
    },
    ExactArithmeticRequiresFixedInteger(IntegerType),
    ExactArithmeticExpressionTypeMismatch {
        declared: IntegerType,
        actual: ScalarType,
    },
    ExactArithmeticExpressionShapeMismatch,
    ExactArithmeticOperandTypeMismatch {
        declared: IntegerType,
        left: ScalarType,
        right: ScalarType,
    },
    ExactCastUnsupportedCarriers {
        source: IntegerType,
        target: IntegerType,
    },
    ExactCastOperandTypeMismatch {
        declared: IntegerType,
        actual: ScalarType,
    },
    ExactCastRequiresValueOrLiteralOperand,
    UnresolvedIntegerWidth(IntegerType),
    InvalidProposition(PropositionError),
}

macro_rules! operation_semantic_rows {
    ($( $variant:ident => ($identity:literal, $custody:ident, $schema:expr) ),+ $(,)?) => {
        #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub enum OperationSemanticTag {
            $( $variant ),+
        }

        impl OperationSemanticTag {
            pub const ALL: [Self; operation_semantic_rows!(@count $( $variant )+)] = [
                $( Self::$variant ),+
            ];

            pub const fn name(self) -> &'static str {
                match self {
                    $( Self::$variant => stringify!($variant) ),+
                }
            }

            pub const fn for_operation(operation: &OperationKind) -> Self {
                match operation {
                    $( OperationKind::$variant { .. } => Self::$variant ),+
                }
            }
        }

        impl OperationSemanticRow {
            pub const ALL: [Self; operation_semantic_rows!(@count $( $variant )+)] = [
                $( Self {
                    tag: OperationSemanticTag::$variant,
                    identity: $identity,
                    custody: OperationSemanticCustody::$custody,
                    goal_free_scalar_leaf: $schema,
                } ),+
            ];
        }
    };
    (@count $( $variant:ident )+) => {
        <[()]>::len(&[$(operation_semantic_rows!(@unit $variant)),+])
    };
    (@unit $variant:ident) => { () };
}

use ScalarLeafDenotation as Denotation;
use ScalarLeafOperandShape as Operands;
use ScalarLeafResultShape as ResultShape;

operation_semantic_rows! {
    CpuSupports => ("schema:operation:cpu-supports", LeafDenotation, None),
    ReadScalarApplication => ("schema:operation:read-scalar-application", LeafDenotation, None),
    EstablishActivationClaim => ("schema:operation:establish-activation-claim", LeafDenotation, None),
    ReleaseActivationClaim => ("schema:operation:release-activation-claim", LeafDenotation, None),
    SplitActivationClaim => ("schema:operation:split-activation-claim", LeafDenotation, None),
    MergeActivationClaim => ("schema:operation:merge-activation-claim", LeafDenotation, None),
    StorageAddress => ("schema:operation:storage-address", LeafDenotation, None),
    BorrowAt => ("schema:operation:borrow-at", LeafDenotation, None),
    UpgradeMutability => ("schema:operation:upgrade-mutability", LeafDenotation, None),
    ReclassifyStorage => ("schema:operation:reclassify-storage", LeafDenotation, None),
    ScalarSelect => ("schema:operation:scalar-select", LeafDenotation, None),
    ScalarClassify => ("schema:operation:scalar-classify", LeafDenotation, None),
    ScalarDeclassify => ("schema:operation:scalar-declassify", LeafDenotation, None),
    StorageAlignment => ("schema:operation:storage-alignment", LeafDenotation, None),
    FixedArrayLength => ("schema:operation:fixed-array-length", LeafDenotation, None),
    EstablishAccessReference => ("schema:operation:establish-placed-reference", LeafDenotation, None),
    EstablishReference => ("schema:operation:establish-reference", LeafDenotation, None),
    ReleaseReference => ("schema:operation:release-reference", LeafDenotation, None),
    EstablishPrimitiveLocal => ("schema:operation:establish-primitive-local", LeafDenotation, None),
    PrimitiveScalarRead => ("schema:operation:primitive-scalar-read", LeafDenotation, None),
    StructuralCaseMembership => ("schema:operation:structural-case-membership", LeafDenotation, None),
    StructuralLeafCopy => ("schema:operation:structural-leaf-copy", LeafDenotation, None),
    MoveStructuralValue => ("schema:operation:move-structural-value", LeafDenotation, None),
    DecomposeStructuralValue => ("schema:operation:decompose-structural-value", LeafDenotation, None),
    TransformContent => ("schema:operation:transform-content", LeafDenotation, None),
    StructuralCaseLeafCopy => ("schema:operation:structural-case-leaf-copy", LeafDenotation, None),
    WriteOnlyPrimitiveStore => ("schema:operation:write-only-primitive-store", LeafDenotation, None),
    StructuralScalarFieldStore => ("schema:operation:structural-scalar-field-store", LeafDenotation, None),
    MoveStructuralField => ("schema:operation:move-structural-field", LeafDenotation, None),
    StoreStructuralField => ("schema:operation:store-structural-field", LeafDenotation, None),
    StructuralByteSequenceFieldStore => ("schema:operation:structural-byte-sequence-field-store", LeafDenotation, None),
    StructuralByteSequenceFieldLength => ("schema:operation:structural-byte-sequence-field-length", LeafDenotation, None),
    StructuralByteSequenceFieldByteStore => ("schema:operation:structural-byte-sequence-field-byte-store", LeafDenotation, None),
    StructuralByteSequenceFieldRead => ("schema:operation:structural-byte-sequence-field-read", LeafDenotation, None),
    StructuralByteViewFieldStore => ("schema:operation:structural-byte-view-field-store", LeafDenotation, None),
    EstablishScalarCase => ("schema:operation:establish-scalar-case", LeafDenotation, None),
    EstablishStructuralCase => ("schema:operation:establish-structural-case", LeafDenotation, None),
    EstablishStructuralArray => ("schema:operation:establish-structural-array", LeafDenotation, None),
    PackedIntegerUnary => ("schema:operation:packed-integer-unary", LeafDenotation, None),
    PackedIntegerBinary => ("schema:operation:packed-integer-binary", LeafDenotation, None),
    PackedIntegerTernary => ("schema:operation:packed-integer-ternary", LeafDenotation, None),
    PackedFloatUnary => ("schema:operation:packed-float-unary", LeafDenotation, None),
    PackedFloatBinary => ("schema:operation:packed-float-binary", LeafDenotation, None),
    PackedFloatTernary => ("schema:operation:packed-float-ternary", LeafDenotation, None),
    EstablishScalarArray => ("schema:operation:establish-scalar-array", LeafDenotation, None),
    EstablishZeroedStructural => ("schema:operation:establish-zeroed-structural", LeafDenotation, None),
    EstablishStructuralLocal => ("schema:operation:establish-structural-local", LeafDenotation, None),
    EstablishByteSequenceConcatenation => ("schema:operation:establish-byte-sequence-concatenation", LeafDenotation, None),
    EstablishByteSequenceLiteral => ("schema:operation:establish-byte-sequence-literal", LeafDenotation, None),
    ByteSequenceLength => ("schema:operation:byte-sequence-length", LeafDenotation, None),
    ByteSequenceStore => ("schema:operation:byte-sequence-store", LeafDenotation, None),
    ByteSequenceWrite => ("schema:operation:byte-sequence-write", LeafDenotation, None),
    ByteSequenceRead => ("schema:operation:byte-sequence-read", LeafDenotation, None),
    ByteSequenceSubslice => ("schema:operation:byte-sequence-subslice", LeafDenotation, None),
    ByteSequencePredicate => ("schema:operation:byte-sequence-predicate", LeafDenotation, None),
    ByteSequenceEqual => ("schema:operation:byte-sequence-equal", LeafDenotation, None),
    EstablishElementView => ("schema:operation:establish-element-view", LeafDenotation, None),
    EstablishMutableElementView => ("schema:operation:establish-mutable-element-view", LeafDenotation, None),
    ElementViewLength => ("schema:operation:element-view-length", LeafDenotation, None),
    ElementViewRead => ("schema:operation:element-view-read", LeafDenotation, None),
    ElementViewWrite => ("schema:operation:element-view-write", LeafDenotation, None),
    ElementViewSubslice => ("schema:operation:element-view-subslice", LeafDenotation, None),
    ElementViewFixedArray => ("schema:operation:element-view-fixed-array", LeafDenotation, None),
    EstablishTrivialAffineLocal => ("schema:operation:establish-trivial-affine-local", LeafDenotation, None),
    EstablishRecord => ("schema:operation:establish-record", LeafDenotation, None),
    EstablishNativeCodeLayout => ("schema:operation:establish-native-code-layout", LeafDenotation, None),
    MachineAddress => ("schema:operation:machine-address", LeafDenotation, None),
    Call => ("algebra:call:call", CallComposition, None),
    CallUnit => ("algebra:call:call-unit", CallComposition, None),
    CallStructuralScalar => ("algebra:call:call-structural-scalar", CallComposition, None),
    CallStructural => ("algebra:call:call-structural", CallComposition, None),
    CallStructuralWithScalarArguments => ("algebra:call:call-structural-with-scalar-arguments", CallComposition, None),
    BoundaryCall => ("algebra:call:boundary-call", CallComposition, None),
    SelectMachine => ("schema:operation:select-machine", LeafDenotation, None),
    CallMachine => ("algebra:call:call-machine", CallComposition, None),
    PortWrite => ("schema:operation:port-write", LeafDenotation, None),
    RegisterAccess => ("schema:operation:register-access", LeafDenotation, None),
    IntegerConstant => ("schema:operation:integer-constant", LeafDenotation,
        goal_free_scalar_leaf(ResultShape::DeclaredInteger, Operands::IntegerLiteral, Denotation::IntegerConstant)),
    BooleanConstant => ("schema:operation:boolean-constant", LeafDenotation,
        goal_free_scalar_leaf(ResultShape::Boolean, Operands::BooleanLiteral, Denotation::BooleanConstant)),
    IeeeFloatConstant => ("schema:operation:ieee-float-constant", LeafDenotation,
        goal_free_scalar_leaf(ResultShape::DeclaredFloat, Operands::FloatLiteral, Denotation::FloatConstant)),
    IeeeFloatCompare => ("schema:operation:ieee-float-compare", LeafDenotation, None),
    ScalarRepresentationView => ("schema:operation:scalar-representation-view", LeafDenotation, None),
    NearestIeeeFloatFusedMultiplyAdd => ("schema:operation:nearest-ieee-float-fused-multiply-add", LeafDenotation, None),
    IntegerBitOp => ("schema:operation:integer-bit-op", LeafDenotation, None),
    ScalarStructuralField => ("schema:operation:scalar-structural-field", LeafDenotation, None),
    BooleanNot => ("schema:operation:boolean-not", LeafDenotation,
        goal_free_scalar_leaf(ResultShape::Boolean, Operands::UnaryBoolean, Denotation::BooleanNot)),
    BooleanEqual => ("schema:operation:boolean-equal", LeafDenotation,
        goal_free_scalar_leaf(ResultShape::Boolean, Operands::BinaryBoolean, Denotation::BooleanEqual)),
    IntegerEqual => ("schema:operation:integer-equal", LeafDenotation,
        goal_free_scalar_leaf(ResultShape::Boolean, Operands::BinaryInteger, Denotation::IntegerEqual)),
    IntegerLessThan => ("schema:operation:integer-less-than", LeafDenotation,
        goal_free_scalar_leaf(ResultShape::Boolean, Operands::BinaryInteger, Denotation::IntegerLessThan)),
    IntegerLessOrEqual => ("schema:operation:integer-less-or-equal", LeafDenotation,
        goal_free_scalar_leaf(ResultShape::Boolean, Operands::BinaryInteger, Denotation::IntegerLessOrEqual)),
    IntegerBitwiseNot => ("schema:operation:integer-bitwise-not", LeafDenotation,
        goal_free_scalar_leaf(ResultShape::DeclaredInteger, Operands::UnaryInteger, Denotation::IntegerBitwiseNot)),
    IntegerWiden => ("schema:operation:integer-widen", LeafDenotation,
        goal_free_scalar_leaf(ResultShape::DeclaredInteger, Operands::WideningInteger, Denotation::IntegerWiden)),
    IntegerExactCast => ("schema:operation:integer-exact-cast", LeafDenotation, None),
    IntegerBitwiseAnd => ("schema:operation:integer-bitwise-and", LeafDenotation,
        goal_free_scalar_leaf(ResultShape::DeclaredInteger, Operands::BinaryInteger, Denotation::IntegerBitwiseAnd)),
    IntegerBitwiseOr => ("schema:operation:integer-bitwise-or", LeafDenotation,
        goal_free_scalar_leaf(ResultShape::DeclaredInteger, Operands::BinaryInteger, Denotation::IntegerBitwiseOr)),
    IntegerBitwiseXor => ("schema:operation:integer-bitwise-xor", LeafDenotation,
        goal_free_scalar_leaf(ResultShape::DeclaredInteger, Operands::BinaryInteger, Denotation::IntegerBitwiseXor)),
    WrappingIntegerShiftLeft => ("schema:operation:wrapping-integer-shift-left", LeafDenotation,
        goal_free_scalar_leaf(ResultShape::DeclaredInteger, Operands::IntegerShift, Denotation::WrappingIntegerShiftLeft)),
    WrappingIntegerShiftRight => ("schema:operation:wrapping-integer-shift-right", LeafDenotation,
        goal_free_scalar_leaf(ResultShape::DeclaredInteger, Operands::IntegerShift, Denotation::WrappingIntegerShiftRight)),
    ExactIntegerShiftLeft => ("schema:operation:exact-integer-shift-left", LeafDenotation, None),
    ExactIntegerShiftRight => ("schema:operation:exact-integer-shift-right", LeafDenotation, None),
    ExactIntegerAdd => ("schema:operation:exact-integer-add", LeafDenotation, None),
    ExactIntegerSubtract => ("schema:operation:exact-integer-subtract", LeafDenotation, None),
    ExactIntegerMultiply => ("schema:operation:exact-integer-multiply", LeafDenotation, None),
    ExactIntegerDivide => ("schema:operation:exact-integer-divide", LeafDenotation, None),
    ExactIntegerRemainder => ("schema:operation:exact-integer-remainder", LeafDenotation, None),
    WrappingIntegerDivide => ("schema:operation:wrapping-integer-divide", LeafDenotation, None),
    WrappingIntegerRemainder => ("schema:operation:wrapping-integer-remainder", LeafDenotation, None),
    SaturatingIntegerDivide => ("schema:operation:saturating-integer-divide", LeafDenotation, None),
    SaturatingIntegerRemainder => ("schema:operation:saturating-integer-remainder", LeafDenotation, None),
    WrappingIntegerAdd => ("schema:operation:wrapping-integer-add", LeafDenotation,
        goal_free_scalar_leaf(ResultShape::DeclaredInteger, Operands::BinaryInteger, Denotation::WrappingIntegerAdd)),
    SaturatingIntegerAdd => ("schema:operation:saturating-integer-add", LeafDenotation,
        goal_free_scalar_leaf(ResultShape::DeclaredInteger, Operands::BinaryInteger, Denotation::SaturatingIntegerAdd)),
    WrappingIntegerSubtract => ("schema:operation:wrapping-integer-subtract", LeafDenotation,
        goal_free_scalar_leaf(ResultShape::DeclaredInteger, Operands::BinaryInteger, Denotation::WrappingIntegerSubtract)),
    SaturatingIntegerSubtract => ("schema:operation:saturating-integer-subtract", LeafDenotation,
        goal_free_scalar_leaf(ResultShape::DeclaredInteger, Operands::BinaryInteger, Denotation::SaturatingIntegerSubtract)),
    WrappingIntegerMultiply => ("schema:operation:wrapping-integer-multiply", LeafDenotation,
        goal_free_scalar_leaf(ResultShape::DeclaredInteger, Operands::BinaryInteger, Denotation::WrappingIntegerMultiply)),
    SaturatingIntegerMultiply => ("schema:operation:saturating-integer-multiply", LeafDenotation,
        goal_free_scalar_leaf(ResultShape::DeclaredInteger, Operands::BinaryInteger, Denotation::SaturatingIntegerMultiply)),
    TrappingInteger => ("schema:operation:trapping-integer", LeafDenotation, None),
    FloatResultPolicy => ("schema:operation:float-result-policy", LeafDenotation, None),
    AtomicAccess => ("schema:operation:atomic-access", LeafDenotation, None),
    AtomicFence => ("schema:operation:atomic-fence", LeafDenotation, None),
    ActivateTaskRegister => ("schema:operation:activate-task-register", LeafDenotation, None),
    ReloadSegmentDescriptors => ("schema:operation:reload-segment-descriptors", LeafDenotation, None),
    ReadSegmentSelector => ("schema:operation:read-segment-selector", LeafDenotation, None),
    ReadTaskRegister => ("schema:operation:read-task-register", LeafDenotation, None),
    GlobalDescriptorTable => ("schema:operation:global-descriptor-table", LeafDenotation, None),
    FxState => ("schema:operation:fx-state", LeafDenotation, None),
}

#[cfg(test)]
pub(crate) fn exact_operation_semantic_row_in(
    tag: OperationSemanticTag,
    rows: &[OperationSemanticRow],
) -> Result<&OperationSemanticRow, OperationSemanticError> {
    exactly_one_row_for_tag(
        rows,
        tag,
        |row| row.tag,
        OperationSemanticError::MissingRow,
        OperationSemanticError::DuplicateRow,
    )
}

// Lock `OperationSemanticRow::ALL` to enum discriminant order so
// `operation_semantic_row` can index directly without a search.
const _: () = {
    let mut index = 0;
    while index < OperationSemanticRow::ALL.len() {
        assert!(OperationSemanticRow::ALL[index].tag as usize == index);
        index += 1;
    }
};

pub(crate) fn operation_semantic_row(
    operation: &OperationKind,
) -> Result<&'static OperationSemanticRow, OperationSemanticError> {
    let tag = OperationSemanticTag::for_operation(operation);
    Ok(&OperationSemanticRow::ALL[tag as usize])
}

pub(crate) fn exactly_one_row_for_tag<R>(
    rows: &[R],
    tag: OperationSemanticTag,
    row_tag: impl Fn(&R) -> OperationSemanticTag,
    missing: impl FnOnce(OperationSemanticTag) -> OperationSemanticError,
    duplicate: impl FnOnce(OperationSemanticTag) -> OperationSemanticError,
) -> Result<&R, OperationSemanticError> {
    let mut matches = rows.iter().filter(|row| row_tag(row) == tag);
    let row = matches.next().ok_or_else(|| missing(tag))?;
    if matches.next().is_some() {
        return Err(duplicate(tag));
    }
    Ok(row)
}

macro_rules! operation_semantic_cohort {
    (
        rows: $row:ty,
        tags: $tags:ident,
        is_tag: $is_tag:ident,
        exact_row: $exact_row:ident,
        reject_unexpected: $reject_unexpected:ident,
        missing: $missing:ident,
        duplicate: $duplicate:ident,
        unexpected: $unexpected:ident,
        $( $tag:ident ),+ $(,)?
    ) => {
        const $tags: [OperationSemanticTag;
            $crate::operations::operation_semantic_cohort!(@count $( $tag )+)] = [
            $( OperationSemanticTag::$tag ),+
        ];

        const fn $is_tag(tag: OperationSemanticTag) -> bool {
            matches!(tag, $( OperationSemanticTag::$tag )|+)
        }

        pub fn $exact_row(
            tag: OperationSemanticTag,
            rows: &[$row],
        ) -> Result<Option<&$row>, OperationSemanticError> {
            if !$is_tag(tag) {
                return Ok(None);
            }
            $crate::operations::exactly_one_row_for_tag(
                rows,
                tag,
                |row| row.tag,
                OperationSemanticError::$missing,
                OperationSemanticError::$duplicate,
            )
            .map(Some)
        }

        fn $reject_unexpected(rows: &[$row]) -> Result<(), OperationSemanticError> {
            for row in rows {
                if !$is_tag(row.tag) {
                    return Err(OperationSemanticError::$unexpected(row.tag));
                }
            }
            Ok(())
        }
    };
    (@count $( $variant:ident )+) => {
        <[()]>::len(&[ $( $crate::operations::operation_semantic_cohort!(@unit $variant) ),+ ])
    };
    (@unit $variant:ident) => { () };
}

pub(crate) use operation_semantic_cohort;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn operation_semantic_rows_direct_index_matches_exact_lookup() {
        for tag in OperationSemanticTag::ALL {
            let direct = &OperationSemanticRow::ALL[tag as usize];
            let exact = exact_operation_semantic_row_in(tag, &OperationSemanticRow::ALL)
                .expect("every operation semantic tag must have exactly one canonical row");
            assert_eq!(direct, exact);
        }

        let first = OperationSemanticRow::ALL[0];
        assert_eq!(
            exact_operation_semantic_row_in(first.tag, &[]),
            Err(OperationSemanticError::MissingRow(first.tag))
        );
        assert_eq!(
            exact_operation_semantic_row_in(first.tag, &[first, first]),
            Err(OperationSemanticError::DuplicateRow(first.tag))
        );
    }
}
