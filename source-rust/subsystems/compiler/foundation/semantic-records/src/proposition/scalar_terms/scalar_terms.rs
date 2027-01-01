// We define `ScalarType`, `ScalarTerm`, IEEE-754 float formats/values/comparisons
// (`IeeeFloatFormat`, `IeeeFloatValue`, `IeeeFloatComparisonKind`), canonical
// structural paths (`CanonicalStructuralPathSegment`, `ScalarReadProjection`),
// and typed constructors that enforce operand carrier rules at construction time
// (rejecting word operations on unbounded integers and folding `ieee_float_bits`
// on float literals directly into unsigned integer literals). Pattern macros
// (`scalar_term_unary_operand!`, `scalar_term_binary_operands!`,
// `scalar_integer_literal!`, `scalar_term_predicate_quint_pattern!`) keep
// unary/binary walks in sync across validation, cloning, hashing, and comparison.

// Constructors here check local operand types and literal admission; full tree
// validation, context-aware typing, and value-ID/place queries live in
// `validation/validation.rs` and `value_queries.rs`.

// Unbounded-integer and numeric-carrier conversion tests live in
// `numeric_carrier_tests.rs`.

use crate::proposition::{
    IntegerMathTerm, IntegerType, IntegerValue, Proposition, PropositionError,
};
use crate::{ByteSequencePredicate, PlaceId, StructuralCaseId, StructuralFieldId, ValueId};

#[path = "validation/validation.rs"]
mod validation;
mod value_queries;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub struct BooleanWidth(u16);

impl BooleanWidth {
    pub const BYTE: Self = Self(8);

    pub fn new(bits: u64) -> Option<Self> {
        u16::try_from(bits)
            .ok()
            .filter(|&width| width != 0 && width <= 4096)
            .map(Self)
    }

    pub const fn bits(self) -> u16 {
        self.0
    }

    pub const fn bytes(self) -> u16 {
        self.0.div_ceil(8)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum ScalarType {
    /// Width-independent computational Boolean (`bool`). Has no observable storage layout.
    UnsizedBoolean,
    BooleanBits(BooleanWidth),
    Integer(IntegerType),
    IeeeFloat(IeeeFloatFormat),
    Callable(crate::CallableContractId),
}

impl ScalarType {
    pub const BOOLEAN_STORAGE_BITS: u16 = BooleanWidth::BYTE.bits();

    pub fn boolean_storage_type(width: u64) -> Option<Self> {
        BooleanWidth::new(width).map(Self::BooleanBits)
    }

    pub const fn is_boolean(self) -> bool {
        matches!(self, Self::UnsizedBoolean | Self::BooleanBits(_))
    }

    pub const fn is_unsized_boolean(self) -> bool {
        matches!(self, Self::UnsizedBoolean)
    }

    pub const fn boolean_width(self) -> Option<BooleanWidth> {
        match self {
            Self::BooleanBits(width) => Some(width),
            Self::UnsizedBoolean | Self::Integer(_) | Self::IeeeFloat(_) | Self::Callable(_) => {
                None
            }
        }
    }

    /// The scalar representation of a retained numeric operand or result.
    pub fn from_numeric_type(value: numerics::intrinsics::NumericType) -> Option<Self> {
        use numerics::intrinsics::NumericType;
        match value {
            NumericType::Integer(carrier) => IntegerType::from_fixed(carrier).map(Self::Integer),
            NumericType::F32 => Some(Self::IeeeFloat(IeeeFloatFormat::Binary32)),
            NumericType::F64 => Some(Self::IeeeFloat(IeeeFloatFormat::Binary64)),
        }
    }

    pub fn as_integer(&self) -> Option<IntegerType> {
        let ScalarType::Integer(integer) = self else {
            return None;
        };
        Some(*integer)
    }

    pub fn as_ieee_float(&self) -> Option<IeeeFloatFormat> {
        let ScalarType::IeeeFloat(format) = self else {
            return None;
        };
        Some(*format)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum CanonicalStructuralPathSegment<F = StructuralFieldId, C = StructuralCaseId> {
    Field(F),
    FixedIndex(u64),
    Case(C),
    Referent,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum IeeeFloatFormat {
    Binary32,
    Binary64,
}

#[cfg(test)]
mod numeric_carrier_tests;

impl From<numerics::intrinsics::FloatFormat> for IeeeFloatFormat {
    fn from(format: numerics::intrinsics::FloatFormat) -> Self {
        match format {
            numerics::intrinsics::FloatFormat::F32 => Self::Binary32,
            numerics::intrinsics::FloatFormat::F64 => Self::Binary64,
        }
    }
}

impl IeeeFloatFormat {
    /// Every binary32 meaning embeds exactly in binary64: precision and both
    /// exponent ranges fit, and signed zeros, infinities and NaN are preserved.
    /// This is a relation between meanings, not raw representation identity.
    pub const fn can_exactly_widen_to(self, target: Self) -> bool {
        matches!((self, target), (Self::Binary32, Self::Binary64))
    }

    pub const fn byte_size(self) -> u16 {
        match self {
            Self::Binary32 => 4,
            Self::Binary64 => 8,
        }
    }

    /// The unsigned integer as wide as the format, which carries its bits.
    pub fn bits_type(self) -> IntegerType {
        IntegerType::from_fixed(numerics::integer_carrier::FixedInteger::unsigned(
            u64::from(self.byte_size()) * 8,
        ))
        .expect("32 and 64 are fixed integer widths")
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum IeeeFloatValue {
    Binary32(u32),
    Binary64(u64),
}

impl IeeeFloatValue {
    fn raw_bits(self) -> u128 {
        match self {
            Self::Binary32(bits) => u128::from(bits),
            Self::Binary64(bits) => u128::from(bits),
        }
    }

    pub const fn format(self) -> IeeeFloatFormat {
        match self {
            Self::Binary32(_) => IeeeFloatFormat::Binary32,
            Self::Binary64(_) => IeeeFloatFormat::Binary64,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum IeeeFloatComparisonKind {
    Equal,
    NotEqual,
    LessThan,
    LessOrEqual,
    NotLessThan,
    NotLessOrEqual,
}

impl IeeeFloatComparisonKind {
    pub const fn negated(self) -> Self {
        match self {
            Self::Equal => Self::NotEqual,
            Self::NotEqual => Self::Equal,
            Self::LessThan => Self::NotLessThan,
            Self::LessOrEqual => Self::NotLessOrEqual,
            Self::NotLessThan => Self::LessThan,
            Self::NotLessOrEqual => Self::LessOrEqual,
        }
    }

    pub const fn is_symmetric(self) -> bool {
        matches!(self, Self::Equal | Self::NotEqual)
    }
}

macro_rules! canonical_field_accessors {
    () => {
        pub const fn root(&self) -> PlaceId {
            self.root
        }

        pub fn path(&self) -> &[CanonicalStructuralPathSegment] {
            &self.path
        }

        pub fn rebase(&self, root: PlaceId, prefix: &[CanonicalStructuralPathSegment]) -> Self {
            let mut path = Vec::with_capacity(prefix.len() + self.path.len());
            path.extend_from_slice(prefix);
            path.extend_from_slice(&self.path);
            Self { root, path }
        }
    };
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub struct IeeeFloatStructuralField {
    pub(crate) root: PlaceId,
    pub(crate) path: Vec<CanonicalStructuralPathSegment>, // Non-empty (`new` / `validate`).
}

impl IeeeFloatStructuralField {
    pub fn new(
        root: PlaceId,
        path: Vec<CanonicalStructuralPathSegment>,
    ) -> Result<Self, PropositionError> {
        if path.is_empty() {
            return Err(PropositionError::EmptyIeeeFloatStructuralFieldPath);
        }
        Ok(Self { root, path })
    }

    canonical_field_accessors!();
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub struct StructuralCaseSubject {
    version: crate::ContentPlaceVersion,
    pub(crate) root: PlaceId,
    path: Vec<CanonicalStructuralPathSegment>, // May be empty when targeting a root sum place.
}

impl StructuralCaseSubject {
    pub fn new(root: PlaceId, path: Vec<CanonicalStructuralPathSegment>) -> Self {
        Self::with_version(crate::ContentPlaceVersion::Current, root, path)
    }

    pub fn with_version(
        version: crate::ContentPlaceVersion,
        root: PlaceId,
        path: Vec<CanonicalStructuralPathSegment>,
    ) -> Self {
        Self {
            version,
            root,
            path,
        }
    }

    pub const fn version(&self) -> crate::ContentPlaceVersion {
        self.version
    }

    pub const fn root(&self) -> PlaceId {
        self.root
    }

    pub fn path(&self) -> &[CanonicalStructuralPathSegment] {
        &self.path
    }

    pub fn rebase(&self, root: PlaceId, prefix: &[CanonicalStructuralPathSegment]) -> Self {
        let mut path = Vec::with_capacity(prefix.len() + self.path.len());
        path.extend_from_slice(prefix);
        path.extend_from_slice(&self.path);
        Self {
            version: self.version,
            root,
            path,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum ScalarReadProjection {
    Referent,
    Extent,
    /// Terminal observation of the alignment guarantee of the selected storage.
    Alignment,
    Static(CanonicalStructuralPathSegment),
    Index(Box<ScalarTerm>),
}

impl ScalarReadProjection {
    pub fn static_segment(&self) -> Option<CanonicalStructuralPathSegment> {
        match self {
            Self::Referent => Some(CanonicalStructuralPathSegment::Referent),
            Self::Static(segment) => Some(*segment),
            Self::Index(_) | Self::Extent | Self::Alignment => None,
        }
    }
}

impl From<CanonicalStructuralPathSegment> for ScalarReadProjection {
    fn from(segment: CanonicalStructuralPathSegment) -> Self {
        match segment {
            CanonicalStructuralPathSegment::Referent => Self::Referent,
            segment @ (CanonicalStructuralPathSegment::Field(_)
            | CanonicalStructuralPathSegment::FixedIndex(_)
            | CanonicalStructuralPathSegment::Case(_)) => Self::Static(segment),
        }
    }
}

#[derive(Debug, record_storage::Record)]
pub enum ScalarTerm {
    /// An erased application, interpreted by the mathematical checker.
    DeclarationApplication {
        declaration: crate::ClauseDeclaration,
        arguments: Vec<ScalarTerm>,
        scalar_type: ScalarType,
    },
    Application {
        application: crate::ScalarApplicationId,
        scalar_type: ScalarType,
    },
    StructuralRead {
        version: crate::ContentPlaceVersion,
        root: PlaceId,
        path: Vec<ScalarReadProjection>,
        scalar_type: ScalarType,
    },
    IeeeFloatLiteral(IeeeFloatValue),
    Value {
        id: ValueId,
        scalar_type: ScalarType,
    },
    BooleanField {
        version: crate::ContentPlaceVersion,
        root: PlaceId,
        path: Vec<CanonicalStructuralPathSegment>,
        width: BooleanWidth,
    },
    IntegerField {
        version: crate::ContentPlaceVersion,
        root: PlaceId,
        path: Vec<CanonicalStructuralPathSegment>,
        scalar_type: IntegerType,
    },
    IeeeFloatField {
        version: crate::ContentPlaceVersion,
        root: PlaceId,
        path: Vec<CanonicalStructuralPathSegment>,
        format: IeeeFloatFormat,
    },
    ViewExtent {
        root: PlaceId,
        path: Vec<CanonicalStructuralPathSegment>,
        scalar_type: IntegerType,
    },
    Boolean(bool),
    BooleanNot {
        operand: Box<ScalarTerm>,
    },
    BooleanEqual {
        left: Box<ScalarTerm>,
        right: Box<ScalarTerm>,
    },
    IntegerEqual {
        scalar_type: IntegerType,
        left: Box<ScalarTerm>,
        right: Box<ScalarTerm>,
    },
    IntegerLessThan {
        scalar_type: IntegerType,
        left: Box<ScalarTerm>,
        right: Box<ScalarTerm>,
    },
    IntegerLessOrEqual {
        scalar_type: IntegerType,
        left: Box<ScalarTerm>,
        right: Box<ScalarTerm>,
    },
    IntegerBitwiseAnd {
        scalar_type: IntegerType,
        left: Box<ScalarTerm>,
        right: Box<ScalarTerm>,
    },
    IntegerBitwiseNot {
        scalar_type: IntegerType,
        operand: Box<ScalarTerm>,
    },
    IntegerWiden {
        source_type: IntegerType,
        target_type: IntegerType,
        operand: Box<ScalarTerm>,
    },
    IntegerExactCast {
        source_type: IntegerType,
        target_type: IntegerType,
        operand: Box<ScalarTerm>,
    },
    IntegerBitwiseOr {
        scalar_type: IntegerType,
        left: Box<ScalarTerm>,
        right: Box<ScalarTerm>,
    },
    IntegerBitwiseXor {
        scalar_type: IntegerType,
        left: Box<ScalarTerm>,
        right: Box<ScalarTerm>,
    },
    WrappingIntegerShiftLeft {
        value_type: IntegerType,
        count_type: IntegerType,
        value: Box<ScalarTerm>,
        count: Box<ScalarTerm>,
    },
    WrappingIntegerShiftRight {
        value_type: IntegerType,
        count_type: IntegerType,
        value: Box<ScalarTerm>,
        count: Box<ScalarTerm>,
    },
    ExactIntegerShiftLeft {
        value_type: IntegerType,
        count_type: IntegerType,
        value: Box<ScalarTerm>,
        count: Box<ScalarTerm>,
    },
    ExactIntegerShiftRight {
        value_type: IntegerType,
        count_type: IntegerType,
        value: Box<ScalarTerm>,
        count: Box<ScalarTerm>,
    },
    ExactIntegerAdd {
        scalar_type: IntegerType,
        left: Box<ScalarTerm>,
        right: Box<ScalarTerm>,
    },
    ExactIntegerSubtract {
        scalar_type: IntegerType,
        left: Box<ScalarTerm>,
        right: Box<ScalarTerm>,
    },
    ExactIntegerMultiply {
        scalar_type: IntegerType,
        left: Box<ScalarTerm>,
        right: Box<ScalarTerm>,
    },
    ExactIntegerDivide {
        scalar_type: IntegerType,
        left: Box<ScalarTerm>,
        right: Box<ScalarTerm>,
    },
    ExactIntegerRemainder {
        scalar_type: IntegerType,
        left: Box<ScalarTerm>,
        right: Box<ScalarTerm>,
    },
    WrappingIntegerDivide {
        scalar_type: IntegerType,
        left: Box<ScalarTerm>,
        right: Box<ScalarTerm>,
    },
    WrappingIntegerRemainder {
        scalar_type: IntegerType,
        left: Box<ScalarTerm>,
        right: Box<ScalarTerm>,
    },
    SaturatingIntegerDivide {
        scalar_type: IntegerType,
        left: Box<ScalarTerm>,
        right: Box<ScalarTerm>,
    },
    SaturatingIntegerRemainder {
        scalar_type: IntegerType,
        left: Box<ScalarTerm>,
        right: Box<ScalarTerm>,
    },
    Integer {
        scalar_type: IntegerType,
        value: IntegerValue,
    },
    WrappingIntegerAdd {
        scalar_type: IntegerType,
        left: Box<ScalarTerm>,
        right: Box<ScalarTerm>,
    },
    SaturatingIntegerAdd {
        scalar_type: IntegerType,
        left: Box<ScalarTerm>,
        right: Box<ScalarTerm>,
    },
    WrappingIntegerSubtract {
        scalar_type: IntegerType,
        left: Box<ScalarTerm>,
        right: Box<ScalarTerm>,
    },
    SaturatingIntegerSubtract {
        scalar_type: IntegerType,
        left: Box<ScalarTerm>,
        right: Box<ScalarTerm>,
    },
    WrappingIntegerMultiply {
        scalar_type: IntegerType,
        left: Box<ScalarTerm>,
        right: Box<ScalarTerm>,
    },
    SaturatingIntegerMultiply {
        scalar_type: IntegerType,
        left: Box<ScalarTerm>,
        right: Box<ScalarTerm>,
    },
    ByteSequencePredicate {
        predicate: ByteSequencePredicate,
        root: PlaceId,
        path: Vec<CanonicalStructuralPathSegment>,
    },
    /// An integer literal whose exact value is outside the compact literal
    /// field. The carrier still records the original computational type.
    WideInteger {
        scalar_type: IntegerType,
        value: Box<bignum::BigInt>,
    },
    /// The representation bits a float value presents, read as the unsigned
    /// integer of its format's width. `|float|::to_bits` and a same-width
    /// scalar representation view (`@value as @u32`, recasts.md) observe
    /// exactly these bits: sign, exponent and payload, NaNs included. It is
    /// representation identity, not IEEE equality: two NaNs that compare
    /// unequal may share bits, and `0.0 == -0.0` does not.
    IeeeFloatBits {
        format: IeeeFloatFormat,
        operand: Box<ScalarTerm>,
    },
}

#[macro_export]
macro_rules! scalar_term_unary_operand {
    () => {
        $crate::ScalarTerm::BooleanNot { .. }
            | $crate::ScalarTerm::IntegerBitwiseNot { .. }
            | $crate::ScalarTerm::IntegerWiden { .. }
            | $crate::ScalarTerm::IntegerExactCast { .. }
            | $crate::ScalarTerm::IeeeFloatBits { .. }
    };
    ($operand:ident) => {
        $crate::ScalarTerm::BooleanNot { operand: $operand }
            | $crate::ScalarTerm::IntegerBitwiseNot {
                operand: $operand,
                ..
            }
            | $crate::ScalarTerm::IntegerWiden {
                operand: $operand,
                ..
            }
            | $crate::ScalarTerm::IntegerExactCast {
                operand: $operand,
                ..
            }
            | $crate::ScalarTerm::IeeeFloatBits {
                operand: $operand,
                ..
            }
    };
}

#[macro_export]
macro_rules! scalar_term_binary_operands {
    () => {
        $crate::ScalarTerm::BooleanEqual { .. }
            | $crate::ScalarTerm::IntegerEqual { .. }
            | $crate::ScalarTerm::IntegerLessThan { .. }
            | $crate::ScalarTerm::IntegerLessOrEqual { .. }
            | $crate::ScalarTerm::IntegerBitwiseAnd { .. }
            | $crate::ScalarTerm::IntegerBitwiseOr { .. }
            | $crate::ScalarTerm::IntegerBitwiseXor { .. }
            | $crate::ScalarTerm::WrappingIntegerShiftLeft { .. }
            | $crate::ScalarTerm::WrappingIntegerShiftRight { .. }
            | $crate::ScalarTerm::ExactIntegerShiftLeft { .. }
            | $crate::ScalarTerm::ExactIntegerShiftRight { .. }
            | $crate::ScalarTerm::ExactIntegerAdd { .. }
            | $crate::ScalarTerm::ExactIntegerSubtract { .. }
            | $crate::ScalarTerm::ExactIntegerMultiply { .. }
            | $crate::ScalarTerm::ExactIntegerDivide { .. }
            | $crate::ScalarTerm::ExactIntegerRemainder { .. }
            | $crate::ScalarTerm::WrappingIntegerDivide { .. }
            | $crate::ScalarTerm::WrappingIntegerRemainder { .. }
            | $crate::ScalarTerm::SaturatingIntegerDivide { .. }
            | $crate::ScalarTerm::SaturatingIntegerRemainder { .. }
            | $crate::ScalarTerm::WrappingIntegerAdd { .. }
            | $crate::ScalarTerm::SaturatingIntegerAdd { .. }
            | $crate::ScalarTerm::WrappingIntegerSubtract { .. }
            | $crate::ScalarTerm::SaturatingIntegerSubtract { .. }
            | $crate::ScalarTerm::WrappingIntegerMultiply { .. }
            | $crate::ScalarTerm::SaturatingIntegerMultiply { .. }
    };
    ($left:ident, $right:ident) => {
        $crate::ScalarTerm::BooleanEqual {
            left: $left,
            right: $right,
        } | $crate::ScalarTerm::IntegerEqual {
            left: $left,
            right: $right,
            ..
        } | $crate::ScalarTerm::IntegerLessThan {
            left: $left,
            right: $right,
            ..
        } | $crate::ScalarTerm::IntegerLessOrEqual {
            left: $left,
            right: $right,
            ..
        } | $crate::ScalarTerm::IntegerBitwiseAnd {
            left: $left,
            right: $right,
            ..
        } | $crate::ScalarTerm::IntegerBitwiseOr {
            left: $left,
            right: $right,
            ..
        } | $crate::ScalarTerm::IntegerBitwiseXor {
            left: $left,
            right: $right,
            ..
        } | $crate::ScalarTerm::WrappingIntegerShiftLeft {
            value: $left,
            count: $right,
            ..
        } | $crate::ScalarTerm::WrappingIntegerShiftRight {
            value: $left,
            count: $right,
            ..
        } | $crate::ScalarTerm::ExactIntegerShiftLeft {
            value: $left,
            count: $right,
            ..
        } | $crate::ScalarTerm::ExactIntegerShiftRight {
            value: $left,
            count: $right,
            ..
        } | $crate::ScalarTerm::ExactIntegerAdd {
            left: $left,
            right: $right,
            ..
        } | $crate::ScalarTerm::ExactIntegerSubtract {
            left: $left,
            right: $right,
            ..
        } | $crate::ScalarTerm::ExactIntegerMultiply {
            left: $left,
            right: $right,
            ..
        } | $crate::ScalarTerm::ExactIntegerDivide {
            left: $left,
            right: $right,
            ..
        } | $crate::ScalarTerm::ExactIntegerRemainder {
            left: $left,
            right: $right,
            ..
        } | $crate::ScalarTerm::WrappingIntegerDivide {
            left: $left,
            right: $right,
            ..
        } | $crate::ScalarTerm::WrappingIntegerRemainder {
            left: $left,
            right: $right,
            ..
        } | $crate::ScalarTerm::SaturatingIntegerDivide {
            left: $left,
            right: $right,
            ..
        } | $crate::ScalarTerm::SaturatingIntegerRemainder {
            left: $left,
            right: $right,
            ..
        } | $crate::ScalarTerm::WrappingIntegerAdd {
            left: $left,
            right: $right,
            ..
        } | $crate::ScalarTerm::SaturatingIntegerAdd {
            left: $left,
            right: $right,
            ..
        } | $crate::ScalarTerm::WrappingIntegerSubtract {
            left: $left,
            right: $right,
            ..
        } | $crate::ScalarTerm::SaturatingIntegerSubtract {
            left: $left,
            right: $right,
            ..
        } | $crate::ScalarTerm::WrappingIntegerMultiply {
            left: $left,
            right: $right,
            ..
        } | $crate::ScalarTerm::SaturatingIntegerMultiply {
            left: $left,
            right: $right,
            ..
        }
    };
}

/// Match either exact representation of a computational integer literal.
#[macro_export]
macro_rules! scalar_integer_literal {
    () => {
        $crate::ScalarTerm::Integer { .. } | $crate::ScalarTerm::WideInteger { .. }
    };
}

macro_rules! integer_binary_term {
    ($name:ident => $variant:ident) => {
        integer_binary_term!(@valid $name => $variant, validate_word_operands);
    };
    (@valid $name:ident => $variant:ident, $validate:ident) => {
        pub fn $name(
            scalar_type: IntegerType,
            left: ScalarTerm,
            right: ScalarTerm,
        ) -> Result<Self, PropositionError> {
            $validate(scalar_type, &left, &right)?;
            Ok(Self::$variant {
                scalar_type,
                left: Box::new(left),
                right: Box::new(right),
            })
        }
    };
}

macro_rules! integer_shift_term {
    ($name:ident => $variant:ident) => {
        pub fn $name(
            value_type: IntegerType,
            count_type: IntegerType,
            value: ScalarTerm,
            count: ScalarTerm,
        ) -> Result<Self, PropositionError> {
            validate_integer_shift_operands(value_type, count_type, &value, &count)?;
            Ok(Self::$variant {
                value_type,
                count_type,
                value: Box::new(value),
                count: Box::new(count),
            })
        }
    };
}

macro_rules! append_scalar_operands {
    ($term:expr, $operands:ident, $iter:ident, $borrow:ident) => {
        match $term {
            ScalarTerm::DeclarationApplication { arguments, .. } => {
                $operands.extend(arguments.$iter());
            }
            ScalarTerm::StructuralRead { path, .. } => {
                $operands.extend(path.$iter().filter_map(|segment| match segment {
                    ScalarReadProjection::Index(index) => Some(index.$borrow()),
                    ScalarReadProjection::Static(_)
                    | ScalarReadProjection::Referent
                    | ScalarReadProjection::Extent
                    | ScalarReadProjection::Alignment => None,
                }))
            }
            scalar_term_unary_operand!(operand) => $operands.push(operand.$borrow()),
            scalar_term_binary_operands!(left, right) => {
                $operands.extend([left.$borrow(), right.$borrow()])
            }
            ScalarTerm::Application { .. }
            | ScalarTerm::IeeeFloatLiteral(..)
            | ScalarTerm::Value { .. }
            | ScalarTerm::BooleanField { .. }
            | ScalarTerm::IntegerField { .. }
            | ScalarTerm::IeeeFloatField { .. }
            | ScalarTerm::ViewExtent { .. }
            | ScalarTerm::Boolean(..)
            | ScalarTerm::Integer { .. }
            | ScalarTerm::ByteSequencePredicate { .. }
            | ScalarTerm::WideInteger { .. } => {}
        }
    };
}

impl ScalarTerm {
    pub fn structural_read(
        root: PlaceId,
        path: Vec<ScalarReadProjection>,
        scalar_type: ScalarType,
    ) -> Result<Self, PropositionError> {
        let term = Self::StructuralRead {
            version: crate::ContentPlaceVersion::Current,
            root,
            path,
            scalar_type,
        };
        term.validate()?;
        Ok(term)
    }

    pub fn value(id: ValueId, scalar_type: ScalarType) -> Self {
        Self::Value { id, scalar_type }
    }

    /// A contract may read a field at entry or at its current observation
    /// point. Keep that distinction when checking, substituting or encoding
    /// the same field operation.
    pub fn field_version(&self) -> Option<crate::ContentPlaceVersion> {
        if let Self::StructuralRead { version, .. }
        | Self::BooleanField { version, .. }
        | Self::IntegerField { version, .. }
        | Self::IeeeFloatField { version, .. } = self
        {
            Some(*version)
        } else {
            None
        }
    }

    pub fn boolean_field(root: PlaceId, field: StructuralFieldId, width: BooleanWidth) -> Self {
        Self::boolean_field_path(
            root,
            vec![CanonicalStructuralPathSegment::Field(field)],
            width,
        )
    }

    pub fn boolean_field_path(
        root: PlaceId,
        path: Vec<CanonicalStructuralPathSegment>,
        width: BooleanWidth,
    ) -> Self {
        Self::BooleanField {
            version: crate::ContentPlaceVersion::Current,
            root,
            path,
            width,
        }
    }

    pub fn integer_field_path(
        root: PlaceId,
        path: Vec<CanonicalStructuralPathSegment>,
        scalar_type: IntegerType,
    ) -> Self {
        Self::IntegerField {
            version: crate::ContentPlaceVersion::Current,
            root,
            path,
            scalar_type,
        }
    }

    pub fn ieee_float_field_path(
        root: PlaceId,
        path: Vec<CanonicalStructuralPathSegment>,
        format: IeeeFloatFormat,
    ) -> Self {
        Self::IeeeFloatField {
            version: crate::ContentPlaceVersion::Current,
            root,
            path,
            format,
        }
    }

    pub fn view_extent(
        root: PlaceId,
        path: Vec<CanonicalStructuralPathSegment>,
        scalar_type: IntegerType,
    ) -> Self {
        Self::ViewExtent {
            root,
            path,
            scalar_type,
        }
    }

    pub fn byte_sequence_predicate(
        predicate: ByteSequencePredicate,
        root: PlaceId,
        path: Vec<CanonicalStructuralPathSegment>,
    ) -> Self {
        Self::ByteSequencePredicate {
            predicate,
            root,
            path,
        }
    }

    pub const fn boolean(value: bool) -> Self {
        Self::Boolean(value)
    }

    pub fn boolean_not(operand: ScalarTerm) -> Result<Self, PropositionError> {
        if !operand.scalar_type().is_boolean() {
            return Err(PropositionError::BooleanNotTypeMismatch(
                operand.scalar_type(),
            ));
        }
        Ok(Self::BooleanNot {
            operand: Box::new(operand),
        })
    }

    pub fn boolean_equal(left: ScalarTerm, right: ScalarTerm) -> Result<Self, PropositionError> {
        if !left.scalar_type().is_boolean() || !right.scalar_type().is_boolean() {
            return Err(PropositionError::BooleanEqualTypeMismatch {
                left: left.scalar_type(),
                right: right.scalar_type(),
            });
        }
        Ok(Self::BooleanEqual {
            left: Box::new(left),
            right: Box::new(right),
        })
    }

    integer_binary_term!(@valid integer_equal => IntegerEqual, validate_integer_comparison_operands);

    integer_binary_term!(@valid integer_less_than => IntegerLessThan, validate_integer_comparison_operands);

    integer_binary_term!(@valid integer_less_or_equal => IntegerLessOrEqual, validate_integer_comparison_operands);

    pub fn mathematical_comparison(&self, positive: bool) -> Option<Proposition> {
        let (kind, left_type, left, right) = if let Self::IntegerEqual {
            scalar_type,
            left,
            right,
        } = self
        {
            (0, *scalar_type, left, right)
        } else if let Self::IntegerLessThan {
            scalar_type,
            left,
            right,
        } = self
        {
            (1, *scalar_type, left, right)
        } else if let Self::IntegerLessOrEqual {
            scalar_type,
            left,
            right,
        } = self
        {
            (2, *scalar_type, left, right)
        } else {
            return None;
        };
        if left.scalar_type() == right.scalar_type()
            || !integer_comparison_operands_match(left_type, left, right)
        {
            return None;
        }
        let mathematical = |term: &Self| {
            if let Self::Value {
                id,
                scalar_type: ScalarType::Integer(source_type),
            } = term
            {
                return Some(IntegerMathTerm::MathValue {
                    source_type: *source_type,
                    value: *id,
                });
            }
            term.integer_value()
                .map(|(_, value)| IntegerMathTerm::literal(value))
        };
        let mut left = mathematical(left)?;
        let mut right = mathematical(right)?;
        Some(match (kind, positive) {
            (0, true) => {
                if left > right {
                    std::mem::swap(&mut left, &mut right);
                }
                Proposition::IntegerMathEqual(left, right)
            }
            (0, false) => Proposition::Disjunction(vec![
                Proposition::IntegerMathLessThan(left.clone(), right.clone()),
                Proposition::IntegerMathLessThan(right, left),
            ]),
            (1, true) => Proposition::IntegerMathLessThan(left, right),
            (1, false) => Proposition::IntegerMathLessOrEqual(right, left),
            (_, true) => Proposition::IntegerMathLessOrEqual(left, right),
            (_, false) => Proposition::IntegerMathLessThan(right, left),
        })
    }

    integer_binary_term!(integer_bitwise_and => IntegerBitwiseAnd);

    /// The bits `operand`, a float of `format`, presents.
    pub fn ieee_float_bits(
        format: IeeeFloatFormat,
        operand: ScalarTerm,
    ) -> Result<Self, PropositionError> {
        if operand.scalar_type() != ScalarType::IeeeFloat(format) {
            return Err(PropositionError::MismatchedScalarTypes {
                left: ScalarType::IeeeFloat(format),
                right: operand.scalar_type(),
            });
        }
        // A literal's representation is written in the term itself, so its
        // bits are that unsigned integer: `bits(from_bits(c))` is `c`.
        if let Self::IeeeFloatLiteral(value) = operand {
            return Self::integer(format.bits_type(), IntegerValue::Unsigned(value.raw_bits()));
        }
        Ok(Self::IeeeFloatBits {
            format,
            operand: Box::new(operand),
        })
    }

    pub fn integer_bitwise_not(
        scalar_type: IntegerType,
        operand: ScalarTerm,
    ) -> Result<Self, PropositionError> {
        let expected = ScalarType::Integer(scalar_type);
        if scalar_type.width().is_none() {
            return Err(PropositionError::WordOperationRequiresWidth);
        }
        if operand.scalar_type() != expected {
            return Err(PropositionError::IntegerBitwiseNotTypeMismatch {
                expected,
                operand: operand.scalar_type(),
            });
        }
        Ok(Self::IntegerBitwiseNot {
            scalar_type,
            operand: Box::new(operand),
        })
    }

    pub fn integer_widen(
        source_type: IntegerType,
        target_type: IntegerType,
        operand: ScalarTerm,
    ) -> Result<Self, PropositionError> {
        let actual = operand.scalar_type();
        let expected = ScalarType::Integer(source_type);
        if actual != expected || !source_type.can_widen_to(target_type) {
            return Err(PropositionError::IntegerWidenTypeMismatch {
                source: expected,
                target: ScalarType::Integer(target_type),
                operand: actual,
            });
        }
        Ok(Self::IntegerWiden {
            source_type,
            target_type,
            operand: Box::new(operand),
        })
    }

    pub fn integer_exact_cast(
        source_type: IntegerType,
        target_type: IntegerType,
        operand: ScalarTerm,
    ) -> Result<Self, PropositionError> {
        let actual = operand.scalar_type();
        let expected = ScalarType::Integer(source_type);
        if actual != expected || !source_type.can_exact_cast_to(target_type) {
            return Err(PropositionError::IntegerExactCastTypeMismatch {
                source: expected,
                target: ScalarType::Integer(target_type),
                operand: actual,
            });
        }
        Ok(Self::IntegerExactCast {
            source_type,
            target_type,
            operand: Box::new(operand),
        })
    }

    integer_binary_term!(integer_bitwise_or => IntegerBitwiseOr);

    integer_binary_term!(integer_bitwise_xor => IntegerBitwiseXor);

    integer_shift_term!(wrapping_integer_shift_left => WrappingIntegerShiftLeft);

    integer_shift_term!(wrapping_integer_shift_right => WrappingIntegerShiftRight);

    integer_shift_term!(exact_integer_shift_right => ExactIntegerShiftRight);

    integer_shift_term!(exact_integer_shift_left => ExactIntegerShiftLeft);

    pub fn exact_integer_add(
        scalar_type: IntegerType,
        left: ScalarTerm,
        right: ScalarTerm,
    ) -> Result<Self, PropositionError> {
        validate_exact_integer_operands(
            scalar_type,
            &left,
            &right,
            IntegerType::admits_exact_add_operands,
        )?;
        Ok(Self::ExactIntegerAdd {
            scalar_type,
            left: Box::new(left),
            right: Box::new(right),
        })
    }

    pub fn exact_integer_subtract(
        scalar_type: IntegerType,
        left: ScalarTerm,
        right: ScalarTerm,
    ) -> Result<Self, PropositionError> {
        validate_exact_integer_operands(
            scalar_type,
            &left,
            &right,
            IntegerType::admits_exact_subtract_operands,
        )?;
        Ok(Self::ExactIntegerSubtract {
            scalar_type,
            left: Box::new(left),
            right: Box::new(right),
        })
    }

    integer_binary_term!(@valid exact_integer_multiply => ExactIntegerMultiply, validate_integer_operands);

    integer_binary_term!(@valid exact_integer_divide => ExactIntegerDivide, validate_integer_operands);

    integer_binary_term!(@valid exact_integer_remainder => ExactIntegerRemainder, validate_integer_operands);

    pub fn integer_remainder_operands(&self) -> Option<(IntegerType, &Self, &Self)> {
        if let ScalarTerm::ExactIntegerRemainder {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::WrappingIntegerRemainder {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::SaturatingIntegerRemainder {
            scalar_type,
            left,
            right,
        } = self
        {
            Some((*scalar_type, left, right))
        } else {
            None
        }
    }

    integer_binary_term!(wrapping_integer_divide => WrappingIntegerDivide);

    integer_binary_term!(wrapping_integer_remainder => WrappingIntegerRemainder);

    integer_binary_term!(saturating_integer_divide => SaturatingIntegerDivide);

    integer_binary_term!(saturating_integer_remainder => SaturatingIntegerRemainder);

    /// Preserve the operand's original computational type at every magnitude.
    pub fn integer_literal(
        scalar_type: IntegerType,
        value: bignum::BigInt,
    ) -> Result<Self, PropositionError> {
        if let Some(value) = scalar_type.compact_literal(&value) {
            return Ok(Self::Integer { scalar_type, value });
        }
        let term = Self::WideInteger {
            scalar_type,
            value: Box::new(value),
        };
        term.validate_after_operands()?;
        Ok(term)
    }

    pub fn integer(
        scalar_type: IntegerType,
        value: IntegerValue,
    ) -> Result<Self, PropositionError> {
        if !scalar_type.admits(value) {
            return Err(PropositionError::IntegerLiteralOutsideType { scalar_type, value });
        }
        Ok(Self::Integer { scalar_type, value })
    }

    integer_binary_term!(wrapping_integer_add => WrappingIntegerAdd);

    integer_binary_term!(saturating_integer_add => SaturatingIntegerAdd);

    integer_binary_term!(wrapping_integer_subtract => WrappingIntegerSubtract);

    integer_binary_term!(saturating_integer_subtract => SaturatingIntegerSubtract);

    integer_binary_term!(wrapping_integer_multiply => WrappingIntegerMultiply);

    integer_binary_term!(saturating_integer_multiply => SaturatingIntegerMultiply);

    pub fn append_operands<'a>(&'a self, operands: &mut Vec<&'a Self>) {
        append_scalar_operands!(self, operands, iter, as_ref);
    }

    /// Pushes the operands so a stack pops them in declaration order. Walks
    /// share one stack this way instead of allocating a `Vec` per operator node.
    pub(crate) fn push_operands_reversed<'a>(&'a self, pending: &mut Vec<&'a Self>) {
        let first = pending.len();
        self.append_operands(pending);
        pending[first..].reverse();
    }

    pub fn operands(&self) -> Vec<&ScalarTerm> {
        let mut operands = Vec::new();
        self.append_operands(&mut operands);
        operands
    }

    pub fn append_operands_mut<'a>(&'a mut self, operands: &mut Vec<&'a mut Self>) {
        append_scalar_operands!(self, operands, iter_mut, as_mut);
    }

    pub fn operands_mut(&mut self) -> Vec<&mut ScalarTerm> {
        let mut operands = Vec::new();
        self.append_operands_mut(&mut operands);
        operands
    }

    pub fn try_visit_operands_mut<E>(
        &mut self,
        mut visit: impl FnMut(&mut Self) -> Result<(), E>,
    ) -> Result<(), E> {
        match self {
            ScalarTerm::DeclarationApplication { arguments, .. } => {
                for argument in arguments {
                    visit(argument)?;
                }
            }
            ScalarTerm::StructuralRead { path, .. } => {
                for segment in path {
                    if let ScalarReadProjection::Index(index) = segment {
                        visit(index)?;
                    }
                }
            }
            scalar_term_unary_operand!(operand) => {
                visit(operand)?;
            }
            scalar_term_binary_operands!(left, right) => {
                visit(left)?;
                visit(right)?;
            }
            crate::scalar_term_leaf_pattern!() => {}
        }
        Ok(())
    }

    pub fn visit_operands_mut(&mut self, mut visit: impl FnMut(&mut Self)) {
        let _ = self.try_visit_operands_mut::<std::convert::Infallible>(|operand| {
            visit(operand);
            Ok(())
        });
    }

    #[inline]
    pub fn visit_value_ids(&self, mut visit: impl FnMut(ValueId) -> bool) -> bool {
        #[cold]
        fn visit_iterative(root: &ScalarTerm, visit: &mut impl FnMut(ValueId) -> bool) -> bool {
            let mut pending = vec![root];
            while let Some(term) = pending.pop() {
                if let ScalarTerm::Value { id, .. } = term {
                    if !visit(*id) {
                        return false;
                    }
                } else {
                    term.append_operands(&mut pending);
                }
            }
            true
        }

        fn visit_bounded(
            term: &ScalarTerm,
            depth: u8,
            visit: &mut impl FnMut(ValueId) -> bool,
        ) -> bool {
            if depth == 0 {
                return visit_iterative(term, visit);
            }
            let next_depth = depth - 1;
            match term {
                ScalarTerm::Value { id, .. } => visit(*id),
                crate::scalar_term_unary_operand!(operand) => {
                    visit_bounded(operand, next_depth, visit)
                }
                crate::scalar_term_binary_operands!(left, right) => {
                    visit_bounded(right, next_depth, visit)
                        && visit_bounded(left, next_depth, visit)
                }
                ScalarTerm::DeclarationApplication { arguments, .. } => arguments
                    .iter()
                    .rev()
                    .all(|argument| visit_bounded(argument, next_depth, visit)),
                ScalarTerm::StructuralRead { path, .. } => {
                    for segment in path.iter().rev() {
                        if let crate::ScalarReadProjection::Index(index) = segment
                            && !visit_bounded(index, next_depth, visit)
                        {
                            return false;
                        }
                    }
                    true
                }
                crate::scalar_term_non_value_leaf_pattern!() => true,
            }
        }

        visit_bounded(self, 32, &mut visit)
    }

    pub fn any_value_id(&self, mut predicate: impl FnMut(ValueId) -> bool) -> bool {
        !self.visit_value_ids(|id| !predicate(id))
    }
}

fn integer_comparison_operands_match(
    left_type: IntegerType,
    left: &ScalarTerm,
    right: &ScalarTerm,
) -> bool {
    let Some(right_type) = right.scalar_type().as_integer() else {
        return false;
    };
    left.scalar_type() == ScalarType::Integer(left_type)
        && (left_type == right_type || (!left_type.is_address() && !right_type.is_address()))
}

#[inline]
fn validate_integer_comparison_operand_types(
    left_type: IntegerType,
    left: ScalarType,
    right: ScalarType,
) -> Result<(), PropositionError> {
    let valid = match right.as_integer() {
        Some(right_type) => {
            left == ScalarType::Integer(left_type)
                && (left_type == right_type
                    || (!left_type.is_address() && !right_type.is_address()))
        }
        None => false,
    };
    if !valid {
        return Err(PropositionError::IntegerOperandTypeMismatch {
            expected: ScalarType::Integer(left_type),
            left,
            right,
        });
    }
    Ok(())
}

fn validate_integer_comparison_operands(
    left_type: IntegerType,
    left: &ScalarTerm,
    right: &ScalarTerm,
) -> Result<(), PropositionError> {
    validate_integer_comparison_operand_types(left_type, left.scalar_type(), right.scalar_type())
}

#[inline]
fn validate_exact_integer_operand_types(
    result: IntegerType,
    left: ScalarType,
    right: ScalarType,
    admits: fn(IntegerType, IntegerType, IntegerType) -> bool,
) -> Result<(), PropositionError> {
    if !matches!(
        (left, right),
        (ScalarType::Integer(left_int), ScalarType::Integer(right_int))
            if admits(result, left_int, right_int)
    ) {
        return Err(PropositionError::IntegerOperandTypeMismatch {
            expected: ScalarType::Integer(result),
            left,
            right,
        });
    }
    Ok(())
}

fn validate_exact_integer_operands(
    result: IntegerType,
    left: &ScalarTerm,
    right: &ScalarTerm,
    admits: fn(IntegerType, IntegerType, IntegerType) -> bool,
) -> Result<(), PropositionError> {
    validate_exact_integer_operand_types(result, left.scalar_type(), right.scalar_type(), admits)
}

#[inline]
fn validate_word_operand_types(
    integer_type: IntegerType,
    left: ScalarType,
    right: ScalarType,
) -> Result<(), PropositionError> {
    if integer_type.width().is_none() {
        return Err(PropositionError::WordOperationRequiresWidth);
    }
    validate_integer_operand_types(integer_type, left, right)
}

fn validate_word_operands(
    integer_type: IntegerType,
    left: &ScalarTerm,
    right: &ScalarTerm,
) -> Result<(), PropositionError> {
    validate_word_operand_types(integer_type, left.scalar_type(), right.scalar_type())
}

#[inline]
fn validate_integer_operand_types(
    integer_type: IntegerType,
    left: ScalarType,
    right: ScalarType,
) -> Result<(), PropositionError> {
    let expected = ScalarType::Integer(integer_type);
    if left != expected || right != expected {
        return Err(PropositionError::IntegerOperandTypeMismatch {
            expected,
            left,
            right,
        });
    }
    Ok(())
}

fn validate_integer_operands(
    integer_type: IntegerType,
    left: &ScalarTerm,
    right: &ScalarTerm,
) -> Result<(), PropositionError> {
    validate_integer_operand_types(integer_type, left.scalar_type(), right.scalar_type())
}

#[inline]
fn validate_integer_shift_operand_types(
    value_type: IntegerType,
    count_type: IntegerType,
    value: ScalarType,
    count: ScalarType,
) -> Result<(), PropositionError> {
    let expected_value = ScalarType::Integer(value_type);
    let expected_count = ScalarType::Integer(count_type);
    if value_type.width().is_none() || count_type.width().is_none() {
        return Err(PropositionError::WordOperationRequiresWidth);
    }
    if value != expected_value || count != expected_count {
        return Err(PropositionError::IntegerShiftOperandTypeMismatch {
            expected_value,
            actual_value: value,
            expected_count,
            actual_count: count,
        });
    }
    Ok(())
}

fn validate_integer_shift_operands(
    value_type: IntegerType,
    count_type: IntegerType,
    value: &ScalarTerm,
    count: &ScalarTerm,
) -> Result<(), PropositionError> {
    validate_integer_shift_operand_types(
        value_type,
        count_type,
        value.scalar_type(),
        count.scalar_type(),
    )
}

enum Step<'a> {
    Visit(&'a ScalarTerm),
    Finalize(&'a ScalarTerm),
}

#[macro_export]
macro_rules! scalar_term_predicate_quint_pattern {
    ($($fields:tt)*) => {
        $crate::ScalarTerm::BooleanField { $($fields)* }
            | $crate::ScalarTerm::ByteSequencePredicate { $($fields)* }
            | $crate::ScalarTerm::IeeeFloatField { $($fields)* }
            | $crate::ScalarTerm::IntegerField { $($fields)* }
            | $crate::ScalarTerm::ViewExtent { $($fields)* }
    };
}

#[macro_export]
macro_rules! scalar_term_non_value_leaf_pattern {
    () => {
        $crate::ScalarTerm::Application { .. }
            | $crate::ScalarTerm::IeeeFloatLiteral(_)
            | $crate::ScalarTerm::Boolean(_)
            | $crate::ScalarTerm::Integer { .. }
            | $crate::ScalarTerm::WideInteger { .. }
            | $crate::scalar_term_predicate_quint_pattern!(..)
    };
}

#[macro_export]
macro_rules! scalar_term_leaf_pattern {
    () => {
        $crate::ScalarTerm::Value { .. } | $crate::scalar_term_non_value_leaf_pattern!()
    };
}
