//! Chi expressions, statements, contract terms, propositions, rankings, and machines.

use crate::ids::{ChiExprId, ChiRange, ChiStrId, ChiTermId, ChiTypeId};
use crate::types::ChiOrigin;
use crate::types::{ChiOverflowPolicy, ChiScalarType, ChiSecrecy};

/// Binary operators for [`ChiExprKind::Binary`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum ChiBinaryOp {
    Add = 1,
    Sub = 2,
    Mul = 3,
    Div = 4,
    Rem = 5,
    BitAnd = 6,
    BitOr = 7,
    BitXor = 8,
    Shl = 9,
    Shr = 10,
    Eq = 11,
    Ne = 12,
    Lt = 13,
    Le = 14,
    Gt = 15,
    Ge = 16,
    LogAnd = 17,
    LogOr = 18,
}

impl ChiBinaryOp {
    #[inline]
    pub const fn wire_tag(self) -> u8 {
        self as u8
    }

    #[inline]
    pub const fn from_wire_tag(tag: u8) -> Option<Self> {
        match tag {
            1 => Some(Self::Add),
            2 => Some(Self::Sub),
            3 => Some(Self::Mul),
            4 => Some(Self::Div),
            5 => Some(Self::Rem),
            6 => Some(Self::BitAnd),
            7 => Some(Self::BitOr),
            8 => Some(Self::BitXor),
            9 => Some(Self::Shl),
            10 => Some(Self::Shr),
            11 => Some(Self::Eq),
            12 => Some(Self::Ne),
            13 => Some(Self::Lt),
            14 => Some(Self::Le),
            15 => Some(Self::Gt),
            16 => Some(Self::Ge),
            17 => Some(Self::LogAnd),
            18 => Some(Self::LogOr),
            _ => None,
        }
    }
}

/// Unary operators for [`ChiExprKind::Unary`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum ChiUnaryOp {
    Neg = 1,
    Not = 2,
    BitNot = 3,
}

impl ChiUnaryOp {
    #[inline]
    pub const fn wire_tag(self) -> u8 {
        self as u8
    }

    #[inline]
    pub const fn from_wire_tag(tag: u8) -> Option<Self> {
        match tag {
            1 => Some(Self::Neg),
            2 => Some(Self::Not),
            3 => Some(Self::BitNot),
            _ => None,
        }
    }
}

/// Call / transition target.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ChiCallTarget {
    LocalMachine(u32),
    ImportedMachine(u32),
    NestedMachine(u32),
}

/// Checked SIMD operations for [`ChiExprKind::SimdOp`].
///
/// Meaning of `lane_mask`:
/// - `Splat`: target vector lane count (power of two in `2..=64`).
/// - `ExtractLane`, `InsertLane`: 0-based lane index (`< lanes`).
/// - `Shuffle`: packed 4-bit lane selectors (`(lane_mask >> (4 * lane)) & 0xF < 2 * lanes`,
///   unused upper bits must be `0`).
/// - All other ops: must be `0`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum ChiSimdOp {
    Add = 1,
    Sub = 2,
    Mul = 3,
    Fma = 4,
    BitAnd = 5,
    BitOr = 6,
    BitXor = 7,
    Min = 8,
    Max = 9,
    Splat = 10,
    ExtractLane = 11,
    InsertLane = 12,
    Shuffle = 13,
    PairedSingleMulAdd = 14,
}

impl ChiSimdOp {
    #[inline]
    pub const fn wire_tag(self) -> u8 {
        self as u8
    }

    #[inline]
    pub const fn from_wire_tag(tag: u8) -> Option<Self> {
        match tag {
            1 => Some(Self::Add),
            2 => Some(Self::Sub),
            3 => Some(Self::Mul),
            4 => Some(Self::Fma),
            5 => Some(Self::BitAnd),
            6 => Some(Self::BitOr),
            7 => Some(Self::BitXor),
            8 => Some(Self::Min),
            9 => Some(Self::Max),
            10 => Some(Self::Splat),
            11 => Some(Self::ExtractLane),
            12 => Some(Self::InsertLane),
            13 => Some(Self::Shuffle),
            14 => Some(Self::PairedSingleMulAdd),
            _ => None,
        }
    }
}

/// Field initializer entry stored in `ChiModule::field_inits`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ChiFieldInit {
    pub field_name: ChiStrId,
    pub value: ChiExprId,
}

/// Expression node stored in `ChiModule::exprs` (indexed by 1-based [`ChiExprId`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ChiExprKind {
    ConstBool(bool),
    ConstInt {
        value: i128,
        scalar: ChiScalarType,
        secrecy: ChiSecrecy,
        policy: ChiOverflowPolicy,
    },
    ConstFloat {
        bits: u64,
        scalar: ChiScalarType,
    },
    Param(u32),
    Local(u32),
    Binary {
        op: ChiBinaryOp,
        left: ChiExprId,
        right: ChiExprId,
    },
    Unary {
        op: ChiUnaryOp,
        operand: ChiExprId,
    },
    Cast {
        operand: ChiExprId,
        target: ChiTypeId,
    },
    Classify {
        operand: ChiExprId,
    },
    Declassify {
        operand: ChiExprId,
        service_import: u32,
    },
    Select {
        condition: ChiExprId,
        when_true: ChiExprId,
        when_false: ChiExprId,
    },
    SliceLength {
        slice: ChiExprId,
    },
    IndexLoad {
        base: ChiExprId,
        index: ChiExprId,
    },
    Subslice {
        base: ChiExprId,
        start: ChiExprId,
        end: ChiExprId,
        mutable: bool,
    },
    FieldRead {
        base: ChiExprId,
        field_name: ChiStrId,
    },
    BorrowPlace {
        base: ChiExprId,
        mutable: bool,
    },
    RecordLiteral {
        nominal_type: ChiTypeId,
        /// Slice into `ChiModule::field_inits`.
        fields: ChiRange,
    },
    SumLiteral {
        nominal_type: ChiTypeId,
        case_name: ChiStrId,
        payload: Option<ChiExprId>,
    },
    ArrayLiteral {
        element_type: ChiTypeId,
        /// Slice into `ChiModule::expr_args`.
        elements: ChiRange,
    },
    Call {
        target: ChiCallTarget,
        /// Slice into `ChiModule::expr_args`.
        args: ChiRange,
    },
    SimdOp {
        op: ChiSimdOp,
        /// Slice into `ChiModule::expr_args`.
        args: ChiRange,
        lane_mask: u32,
    },
    Move(ChiExprId),
}

/// Crash causes matching Omega's `crashes?` contract vocabulary (`Trap`, `Abort`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum ChiCrashCause {
    Trap = 1,
    Abort = 2,
}

impl ChiCrashCause {
    #[inline]
    pub const fn wire_tag(self) -> u8 {
        self as u8
    }

    #[inline]
    pub const fn from_wire_tag(tag: u8) -> Option<Self> {
        match tag {
            1 => Some(Self::Trap),
            2 => Some(Self::Abort),
            _ => None,
        }
    }
}

/// Pattern inside a [`ChiMatchArm`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ChiPattern {
    Wildcard,
    BoolLiteral(bool),
    IntLiteral(i128),
    SumCase {
        case_name: ChiStrId,
        binding_local: Option<u32>,
    },
}

/// One arm of a rejoining [`ChiStmtKind::LocalMatch`], stored in `ChiModule::match_arms`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ChiMatchArm {
    pub pattern: ChiPattern,
    /// Slice into `ChiModule::stmt_lists`.
    pub body_stmts: ChiRange,
    pub result_expr: Option<ChiExprId>,
    pub origin: ChiOrigin,
}

/// Statement node stored in `ChiModule::stmts` (indexed by 1-based [`ChiStmtId`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ChiStmtKind {
    Let {
        local_index: u32,
        name: ChiStrId,
        value_type: ChiTypeId,
        mutable: bool,
        init: ChiExprId,
    },
    AssignLocal {
        local_index: u32,
        value: ChiExprId,
    },
    AssignField {
        base: ChiExprId,
        field_name: ChiStrId,
        value: ChiExprId,
    },
    IndexStore {
        base: ChiExprId,
        index: ChiExprId,
        value: ChiExprId,
    },
    ExprStmt {
        expr: ChiExprId,
    },
    LocalMatch {
        scrutinee: ChiExprId,
        /// Slice into `ChiModule::match_arms`.
        arms: ChiRange,
    },
    Return {
        value: Option<ChiExprId>,
    },
    Transition {
        target: ChiCallTarget,
        /// Slice into `ChiModule::expr_args`.
        args: ChiRange,
    },
    Crash {
        cause: ChiCrashCause,
    },
}

/// Binary operators for contract scalar terms ([`ChiTermKind::Binary`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum ChiTermBinaryOp {
    Add = 1,
    Sub = 2,
    Mul = 3,
    BitAnd = 4,
    BitOr = 5,
    BitXor = 6,
    Shl = 7,
    Shr = 8,
}

impl ChiTermBinaryOp {
    #[inline]
    pub const fn wire_tag(self) -> u8 {
        self as u8
    }

    #[inline]
    pub const fn from_wire_tag(tag: u8) -> Option<Self> {
        match tag {
            1 => Some(Self::Add),
            2 => Some(Self::Sub),
            3 => Some(Self::Mul),
            4 => Some(Self::BitAnd),
            5 => Some(Self::BitOr),
            6 => Some(Self::BitXor),
            7 => Some(Self::Shl),
            8 => Some(Self::Shr),
            _ => None,
        }
    }
}

/// Contract scalar term stored in `ChiModule::terms` (indexed by 1-based [`ChiTermId`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ChiTermKind {
    IntConst(i128),
    Param(u32),
    Result,
    SliceLength(ChiTermId),
    Field {
        base: ChiTermId,
        field_name: ChiStrId,
    },
    Binary {
        op: ChiTermBinaryOp,
        left: ChiTermId,
        right: ChiTermId,
    },
    Old(ChiTermId),
}

/// Comparison operators for contract propositions ([`ChiPropKind::Compare`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum ChiCompareOp {
    Eq = 1,
    Ne = 2,
    Lt = 3,
    Le = 4,
    Gt = 5,
    Ge = 6,
}

impl ChiCompareOp {
    #[inline]
    pub const fn wire_tag(self) -> u8 {
        self as u8
    }

    #[inline]
    pub const fn from_wire_tag(tag: u8) -> Option<Self> {
        match tag {
            1 => Some(Self::Eq),
            2 => Some(Self::Ne),
            3 => Some(Self::Lt),
            4 => Some(Self::Le),
            5 => Some(Self::Gt),
            6 => Some(Self::Ge),
            _ => None,
        }
    }
}

/// Contract proposition stored in `ChiModule::props` (indexed by 1-based [`ChiPropId`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ChiPropKind {
    BoolConst(bool),
    Compare {
        op: ChiCompareOp,
        left: ChiTermId,
        right: ChiTermId,
    },
    And {
        left: crate::ids::ChiPropId,
        right: crate::ids::ChiPropId,
    },
    Or {
        left: crate::ids::ChiPropId,
        right: crate::ids::ChiPropId,
    },
    Not(crate::ids::ChiPropId),
    Implies {
        premise: crate::ids::ChiPropId,
        conclusion: crate::ids::ChiPropId,
    },
}

/// Termination ranking measure for a machine.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub enum ChiRanking {
    #[default]
    None,
    Term(ChiTermId),
    /// Slice into `ChiModule::term_lists`.
    Lexicographic(ChiRange),
}

/// Concrete machine declaration stored in `ChiModule::machines`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ChiMachine {
    pub name: ChiStrId,
    pub is_public: bool,
    pub parent_machine: Option<u32>,
    /// Slice into `ChiModule::parameters`.
    pub parameters: ChiRange,
    pub return_type: ChiTypeId,
    /// Slice into `ChiModule::prop_lists`.
    pub requires: ChiRange,
    /// Slice into `ChiModule::prop_lists`.
    pub ensures: ChiRange,
    /// Slice into `ChiModule::reach_names` (empty = `reaches none`).
    pub reaches: ChiRange,
    /// Slice into `ChiModule::crash_causes` (empty = total).
    pub crashes: ChiRange,
    pub ranking: ChiRanking,
    /// Slice into `ChiModule::stmt_lists`.
    pub body_stmts: ChiRange,
    pub origin: ChiOrigin,
}
