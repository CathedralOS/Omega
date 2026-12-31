//! Chi value types, scalar/secrecy/overflow vocabularies, declarations, and cold origins.

use crate::ids::{ChiRange, ChiStrId, ChiTypeId};

/// Scalar value types with exact 1-byte wire tags matching `CHI\0` Version 1.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum ChiScalarType {
    Bool8 = 1,
    U8 = 2,
    U16 = 3,
    U32 = 4,
    U64 = 5,
    U128 = 6,
    I8 = 7,
    I16 = 8,
    I32 = 9,
    I64 = 10,
    I128 = 11,
    F32 = 12,
    F64 = 13,
    Usize = 14,
    Isize = 15,
    F16 = 16,
}

impl ChiScalarType {
    #[inline]
    pub const fn wire_tag(self) -> u8 {
        self as u8
    }

    #[inline]
    pub const fn from_wire_tag(tag: u8) -> Option<Self> {
        match tag {
            1 => Some(Self::Bool8),
            2 => Some(Self::U8),
            3 => Some(Self::U16),
            4 => Some(Self::U32),
            5 => Some(Self::U64),
            6 => Some(Self::U128),
            7 => Some(Self::I8),
            8 => Some(Self::I16),
            9 => Some(Self::I32),
            10 => Some(Self::I64),
            11 => Some(Self::I128),
            12 => Some(Self::F32),
            13 => Some(Self::F64),
            14 => Some(Self::Usize),
            15 => Some(Self::Isize),
            16 => Some(Self::F16),
            _ => None,
        }
    }

    #[inline]
    pub const fn is_bool(self) -> bool {
        matches!(self, Self::Bool8)
    }

    #[inline]
    pub const fn is_unsigned_integer(self) -> bool {
        matches!(
            self,
            Self::U8 | Self::U16 | Self::U32 | Self::U64 | Self::U128 | Self::Usize
        )
    }

    #[inline]
    pub const fn is_signed_integer(self) -> bool {
        matches!(
            self,
            Self::I8 | Self::I16 | Self::I32 | Self::I64 | Self::I128 | Self::Isize
        )
    }

    #[inline]
    pub const fn is_integer(self) -> bool {
        self.is_unsigned_integer() || self.is_signed_integer()
    }

    #[inline]
    pub const fn is_float(self) -> bool {
        matches!(self, Self::F16 | Self::F32 | Self::F64)
    }

    #[inline]
    pub const fn is_numeric(self) -> bool {
        self.is_integer() || self.is_float()
    }

    /// Whether this scalar is valid as a checked SIMD packed-vector element.
    #[inline]
    pub const fn is_simd_element(self) -> bool {
        matches!(
            self,
            Self::U8
                | Self::U16
                | Self::U32
                | Self::U64
                | Self::I8
                | Self::I16
                | Self::I32
                | Self::I64
                | Self::F16
                | Self::F32
                | Self::F64
        )
    }

    /// Whether `value` fits in this integer scalar's representable range.
    #[inline]
    pub const fn integer_in_range(self, value: i128) -> bool {
        match self {
            Self::U8 => value >= 0 && value <= u8::MAX as i128,
            Self::U16 => value >= 0 && value <= u16::MAX as i128,
            Self::U32 => value >= 0 && value <= u32::MAX as i128,
            Self::U64 => value >= 0 && value <= u64::MAX as i128,
            Self::U128 => value >= 0,
            Self::Usize => value >= 0 && value <= u64::MAX as i128,
            Self::I8 => value >= i8::MIN as i128 && value <= i8::MAX as i128,
            Self::I16 => value >= i16::MIN as i128 && value <= i16::MAX as i128,
            Self::I32 => value >= i32::MIN as i128 && value <= i32::MAX as i128,
            Self::I64 => value >= i64::MIN as i128 && value <= i64::MAX as i128,
            Self::I128 => true,
            Self::Isize => value >= i64::MIN as i128 && value <= i64::MAX as i128,
            Self::Bool8 | Self::F16 | Self::F32 | Self::F64 => false,
        }
    }
}

/// Secrecy qualification (`0 = Public`, `1 = Secret`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
#[repr(u8)]
pub enum ChiSecrecy {
    #[default]
    Public = 0,
    Secret = 1,
}

impl ChiSecrecy {
    #[inline]
    pub const fn wire_tag(self) -> u8 {
        self as u8
    }

    #[inline]
    pub const fn from_wire_tag(tag: u8) -> Option<Self> {
        match tag {
            0 => Some(Self::Public),
            1 => Some(Self::Secret),
            _ => None,
        }
    }

    #[inline]
    pub const fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Public, Self::Public) => Self::Public,
            (Self::Secret, Self::Public)
            | (Self::Public, Self::Secret)
            | (Self::Secret, Self::Secret) => Self::Secret,
        }
    }
}

/// Arithmetic overflow policy (`0 = Exact`, `1 = Wrapping`, `2 = Saturating`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
#[repr(u8)]
pub enum ChiOverflowPolicy {
    #[default]
    Exact = 0,
    Wrapping = 1,
    Saturating = 2,
}

impl ChiOverflowPolicy {
    #[inline]
    pub const fn wire_tag(self) -> u8 {
        self as u8
    }

    #[inline]
    pub const fn from_wire_tag(tag: u8) -> Option<Self> {
        match tag {
            0 => Some(Self::Exact),
            1 => Some(Self::Wrapping),
            2 => Some(Self::Saturating),
            _ => None,
        }
    }
}

/// Parameter / value access mode (`0 = Owned`, `1 = SharedBorrow`, `2 = MutableBorrow`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
#[repr(u8)]
pub enum ChiBorrowMode {
    #[default]
    Owned = 0,
    SharedBorrow = 1,
    MutableBorrow = 2,
}

impl ChiBorrowMode {
    #[inline]
    pub const fn wire_tag(self) -> u8 {
        self as u8
    }

    #[inline]
    pub const fn from_wire_tag(tag: u8) -> Option<Self> {
        match tag {
            0 => Some(Self::Owned),
            1 => Some(Self::SharedBorrow),
            2 => Some(Self::MutableBorrow),
            _ => None,
        }
    }
}

/// Multiplicity of a nominal declaration (`0 = Copy`, `1 = Linear`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
#[repr(u8)]
pub enum ChiMultiplicity {
    #[default]
    Copy = 0,
    Linear = 1,
}

impl ChiMultiplicity {
    #[inline]
    pub const fn wire_tag(self) -> u8 {
        self as u8
    }

    #[inline]
    pub const fn from_wire_tag(tag: u8) -> Option<Self> {
        match tag {
            0 => Some(Self::Copy),
            1 => Some(Self::Linear),
            _ => None,
        }
    }
}

/// Kind of a nominal declaration (`1 = Record`, `2 = Sum`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum ChiNominalKind {
    Record = 1,
    Sum = 2,
}

impl ChiNominalKind {
    #[inline]
    pub const fn wire_tag(self) -> u8 {
        self as u8
    }

    #[inline]
    pub const fn from_wire_tag(tag: u8) -> Option<Self> {
        match tag {
            1 => Some(Self::Record),
            2 => Some(Self::Sum),
            _ => None,
        }
    }
}

/// Cold diagnostic provenance carried alongside declarations, expressions,
/// statements, terms, and propositions. Origins confer no authority.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub enum ChiOrigin {
    #[default]
    None,
    SourceSpan {
        file_id: u32,
        start_byte: u32,
        byte_len: u32,
    },
    GeneratorLocation {
        guest_pc: u64,
        op_index: u32,
        tag: ChiStrId,
    },
}

/// Value types stored in `ChiModule::types` (indexed by 1-based [`ChiTypeId`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ChiType {
    Unit,
    Scalar {
        scalar: ChiScalarType,
        secrecy: ChiSecrecy,
        policy: ChiOverflowPolicy,
    },
    FixedArray {
        element: ChiTypeId,
        length: u64,
    },
    SharedSlice {
        element: ChiTypeId,
    },
    MutableSlice {
        element: ChiTypeId,
    },
    SharedRef {
        target: ChiTypeId,
    },
    MutableRef {
        target: ChiTypeId,
    },
    LocalNominal {
        decl_index: u32,
    },
    ImportedNominal {
        import_index: u32,
    },
    PackedVector {
        element: ChiScalarType,
        lanes: u16,
        secrecy: ChiSecrecy,
    },
}

/// One record field in a [`ChiLocalNominal`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ChiRecordField {
    pub name: ChiStrId,
    pub field_type: ChiTypeId,
}

/// One sum case in a [`ChiLocalNominal`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ChiSumCase {
    pub name: ChiStrId,
    pub payload_type: Option<ChiTypeId>,
}

/// Generator-local nominal record or sum declaration.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ChiLocalNominal {
    pub name: ChiStrId,
    pub kind: ChiNominalKind,
    pub multiplicity: ChiMultiplicity,
    /// Slice into `ChiModule::record_fields` (must be empty for `Sum`).
    pub fields: ChiRange,
    /// Slice into `ChiModule::sum_cases` (must be empty for `Record`).
    pub cases: ChiRange,
    pub origin: ChiOrigin,
}

/// Reference to a visible nominal declaration owned by the receiving host compilation.
///
/// Intentionally carries no layout, field offsets, or producer-supplied schema.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ChiImportedNominal {
    pub package_name: ChiStrId,
    pub module_path: ChiStrId,
    pub declaration_name: ChiStrId,
    /// Slice into `ChiModule::type_arg_ids`.
    pub type_args: ChiRange,
    pub origin: ChiOrigin,
}

/// One machine parameter in a local or imported machine signature.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ChiParameter {
    pub name: ChiStrId,
    pub param_type: ChiTypeId,
    pub borrow_mode: ChiBorrowMode,
}

/// Reference to a visible host helper machine or Build-admitted requirement slot.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ChiImportedMachine {
    pub package_name: ChiStrId,
    pub module_path: ChiStrId,
    pub declaration_name: ChiStrId,
    pub is_requirement_slot: bool,
    /// Slice into `ChiModule::parameters`.
    pub parameters: ChiRange,
    pub return_type: ChiTypeId,
    /// Slice into `ChiModule::reach_names`.
    pub declared_reaches: ChiRange,
    pub origin: ChiOrigin,
}
