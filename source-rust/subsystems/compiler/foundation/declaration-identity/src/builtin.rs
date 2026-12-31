// Source-free builtin types, their members, and fixed `core::*` mathematical declarations installed at exact root-child ordinals.

use numerics::integer_carrier::{FixedInteger, IntegerSign, positive_decimal_width};
use std::borrow::Cow;

// Core uninhabited data has an ordinary source declaration and predicate.
// It has no competing source-free type identity in this roster.
pub const BUILTIN_TYPE_COUNT: usize = 28;

/*
    Closed semantic identity for every compiler-installed source-free type.
    Result is ordinary core-library data, not a source-free type.
    Ordinals are the exact root-child slots installed by Stage 02; names are
    diagnostic only.
*/
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum BuiltinTypeAtom {
    Bool,
    /*
        A fixed-width integer is its sign and width, at every width. Stage 02
        seeds one `BuiltinType` symbol per carrier a compilation names: eight
        have fixed root slots that published positions depend on, and other
        widths are installed beside the program's declarations. Either way the
        identity is this carrier, never the slot or the spelling.
    */
    Integer(FixedInteger),
    /* Pointer-width address, distinct from integer counts. */
    Address,
    F32,
    F64,
    Slice,
    SyscallResult,
    Terminal,
    UInt,
    Int,
    /*
        Atomic types retain distinct identities even where layout matches the
        underlying primitive.
    */
    AtomicBool,
    AtomicI8,
    AtomicI16,
    AtomicI32,
    AtomicI64,
    AtomicU8,
    AtomicU16,
    AtomicU32,
    AtomicU64,
    AtomicU128,
    /*
        `Atomic<T>`: the one parameterized atomic cell. Its single type
        argument is the resident value type, an admitted hardware atomic
        carrier optionally qualified by domains (`Atomic<u32 in D>`). The
        unqualified `AtomicU32` family are its shorthands.
    */
    Atomic,
    UnboundedInteger(IntegerSign),
}

impl BuiltinTypeAtom {
    fn width_suffix(name: &str) -> Option<&str> {
        name.strip_prefix(['i', 'u'])
            .or_else(|| name.strip_prefix("bool"))
    }

    fn is_roster_spelling(name: &str) -> bool {
        Self::SPELLINGS
            .iter()
            .any(|&(_, _, spelling)| spelling == name)
    }

    /// Type declarations cannot claim even malformed widths in a decimal family.
    pub fn is_builtin_type_spelling(name: &str) -> bool {
        match Self::width_suffix(name) {
            Some(digits) => digits.as_bytes().iter().all(u8::is_ascii_digit),
            None => Self::is_roster_spelling(name),
        }
    }

    /// Lookup may install only canonical carrier names. Bare family heads
    /// remain available for applications such as `bool<8>`.
    pub fn is_resolvable_type_spelling(name: &str) -> bool {
        match Self::width_suffix(name) {
            Some("") => true,
            Some(digits) => positive_decimal_width(digits).is_some(),
            None => Self::is_roster_spelling(name),
        }
    }

    // :BuiltinRosterOrder — `ALL`, `roster_ordinal`, and `SPELLINGS` must stay in
    // lockstep at indices `0..BUILTIN_TYPE_COUNT`; published root-child slots depend on it.
    pub const ALL: [Self; BUILTIN_TYPE_COUNT] = [
        Self::Bool,
        Self::Integer(FixedInteger::signed(8)),
        Self::Integer(FixedInteger::signed(16)),
        Self::Integer(FixedInteger::signed(32)),
        Self::Integer(FixedInteger::signed(64)),
        Self::Integer(FixedInteger::unsigned(8)),
        Self::Integer(FixedInteger::unsigned(16)),
        Self::Integer(FixedInteger::unsigned(32)),
        Self::Integer(FixedInteger::unsigned(64)),
        Self::Address,
        Self::F32,
        Self::F64,
        Self::Slice,
        Self::SyscallResult,
        Self::Terminal,
        Self::UInt,
        Self::Int,
        Self::AtomicBool,
        Self::AtomicI8,
        Self::AtomicI16,
        Self::AtomicI32,
        Self::AtomicI64,
        Self::AtomicU8,
        Self::AtomicU16,
        Self::AtomicU32,
        Self::AtomicU64,
        Self::Atomic,
        Self::AtomicU128,
    ];

    pub fn from_ordinal(ordinal: usize) -> Option<Self> {
        Self::ALL.get(ordinal).copied()
    }

    pub const U8: Self = Self::Integer(FixedInteger::U8);
    pub const U64: Self = Self::Integer(FixedInteger::U64);

    /*
        The fixed root slot of an atom written in compiler source: its
        position in [`Self::ALL`]. An integer carrier a program names may
        have no fixed slot, so code holding an arbitrary atom asks
        [`Self::roster_ordinal`] or the symbol table instead.
    */
    pub const fn ordinal(self) -> usize {
        match self.roster_ordinal() {
            Some(ordinal) => ordinal,
            None => panic!("a builtin type outside the root roster has no slot"),
        }
    }

    // :BuiltinRosterOrder
    pub const fn roster_ordinal(self) -> Option<usize> {
        match self {
            Self::Bool => Some(0),
            Self::Integer(carrier) => match (carrier.is_signed(), carrier.width()) {
                (true, 8) => Some(1),
                (true, 16) => Some(2),
                (true, 32) => Some(3),
                (true, 64) => Some(4),
                (false, 8) => Some(5),
                (false, 16) => Some(6),
                (false, 32) => Some(7),
                (false, 64) => Some(8),
                _ => None,
            },
            Self::Address => Some(9),
            Self::F32 => Some(10),
            Self::F64 => Some(11),
            Self::Slice => Some(12),
            Self::SyscallResult => Some(13),
            Self::Terminal => Some(14),
            Self::UInt => Some(15),
            Self::Int => Some(16),
            Self::AtomicBool => Some(17),
            Self::AtomicI8 => Some(18),
            Self::AtomicI16 => Some(19),
            Self::AtomicI32 => Some(20),
            Self::AtomicI64 => Some(21),
            Self::AtomicU8 => Some(22),
            Self::AtomicU16 => Some(23),
            Self::AtomicU32 => Some(24),
            Self::AtomicU64 => Some(25),
            Self::Atomic => Some(26),
            Self::AtomicU128 => Some(27),
            Self::UnboundedInteger(_) => None,
        }
    }

    /* The carrier of a fixed-width integer atom. */
    pub const fn fixed_integer(self) -> Option<FixedInteger> {
        if let Self::Integer(carrier) = self {
            Some(carrier)
        } else {
            None
        }
    }

    /*
        Whether this atom is one of the dedicated atomic core types whose
        storage is operated on through the sealed atomic requirements (see
        `wiki/spec/language/concurrency.md`). Ordinary integers are never
        implicitly atomic, and a package type spelled `Atomic...` is not an
        atom at all, so this is the classification to use instead of a name
        prefix.
    */
    pub const fn is_atomic(self) -> bool {
        matches!(
            self,
            Self::AtomicBool
                | Self::AtomicI8
                | Self::AtomicI16
                | Self::AtomicI32
                | Self::AtomicI64
                | Self::AtomicU8
                | Self::AtomicU16
                | Self::AtomicU32
                | Self::AtomicU64
                | Self::AtomicU128
                | Self::Atomic
        )
    }

    /*
        The resident carrier an unqualified atomic shorthand abbreviates:
        `AtomicU32` is `Atomic<u32>`. `Atomic` itself names its resident in
        its type argument, and no other atom is an atomic cell.
    */
    pub const fn atomic_shorthand_resident(self) -> Option<Self> {
        Some(match self {
            Self::AtomicBool => Self::Bool,
            Self::AtomicI8 => Self::Integer(FixedInteger::signed(8)),
            Self::AtomicI16 => Self::Integer(FixedInteger::signed(16)),
            Self::AtomicI32 => Self::Integer(FixedInteger::signed(32)),
            Self::AtomicI64 => Self::Integer(FixedInteger::signed(64)),
            Self::AtomicU8 => Self::Integer(FixedInteger::unsigned(8)),
            Self::AtomicU16 => Self::Integer(FixedInteger::unsigned(16)),
            Self::AtomicU32 => Self::Integer(FixedInteger::unsigned(32)),
            Self::AtomicU64 => Self::Integer(FixedInteger::unsigned(64)),
            Self::AtomicU128 => Self::Integer(FixedInteger::unsigned(128)),
            Self::Bool
            | Self::Integer(_)
            | Self::Address
            | Self::F32
            | Self::F64
            | Self::Slice
            | Self::SyscallResult
            | Self::Terminal
            | Self::UInt
            | Self::Int
            | Self::Atomic
            | Self::UnboundedInteger(_) => return None,
        })
    }

    /*
        Whether the atom spells a canonical constant's scalar carrier: bool,
        the fixed-width integers, or the pointer-width address — the
        shapes `DecodedCanonicalConstValue` can hold. Arbitrary-width
        `Int`/`UInt`, floats, and composite atoms are not carriers.
    */
    pub const fn is_canonical_const_scalar(self) -> bool {
        matches!(self, Self::Bool | Self::Address | Self::UnboundedInteger(_))
            || self.is_fixed_integer()
    }

    /*
        Whether the atom is a fixed-width integer of any sign and width;
        the arbitrary-width `Int`/`UInt` and pointer-width
        `Address` are not members.
    */
    pub const fn is_fixed_integer(self) -> bool {
        matches!(self, Self::Integer(_))
    }

    // :BuiltinRosterOrder — one row per member: `(atom, diagnostic_identity, installed_symbol_name)`.
    pub const SPELLINGS: [(Self, &'static str, &'static str); BUILTIN_TYPE_COUNT] = [
        (Self::Bool, "bool", "bool"),
        (Self::Integer(FixedInteger::signed(8)), "i8", "i8"),
        (Self::Integer(FixedInteger::signed(16)), "i16", "i16"),
        (Self::Integer(FixedInteger::signed(32)), "i32", "i32"),
        (Self::Integer(FixedInteger::signed(64)), "i64", "i64"),
        (Self::Integer(FixedInteger::unsigned(8)), "u8", "u8"),
        (Self::Integer(FixedInteger::unsigned(16)), "u16", "u16"),
        (Self::Integer(FixedInteger::unsigned(32)), "u32", "u32"),
        (Self::Integer(FixedInteger::unsigned(64)), "u64", "u64"),
        (Self::Address, "address", "address"),
        (Self::F32, "f32", "f32"),
        (Self::F64, "f64", "f64"),
        (Self::Slice, "slice", "Slice"),
        (Self::SyscallResult, "syscall-result", "SyscallResult"),
        (Self::Terminal, "terminal", "Terminal"),
        (Self::UInt, "uint", "UInt"),
        (Self::Int, "int", "Int"),
        (Self::AtomicBool, "atomic-bool", "AtomicBool"),
        (Self::AtomicI8, "atomic-i8", "AtomicI8"),
        (Self::AtomicI16, "atomic-i16", "AtomicI16"),
        (Self::AtomicI32, "atomic-i32", "AtomicI32"),
        (Self::AtomicI64, "atomic-i64", "AtomicI64"),
        (Self::AtomicU8, "atomic-u8", "AtomicU8"),
        (Self::AtomicU16, "atomic-u16", "AtomicU16"),
        (Self::AtomicU32, "atomic-u32", "AtomicU32"),
        (Self::AtomicU64, "atomic-u64", "AtomicU64"),
        (Self::Atomic, "atomic", "Atomic"),
        (Self::AtomicU128, "atomic-u128", "AtomicU128"),
    ];

    /*
        The diagnostic identity of any atom. An integer's is its decimal
        spelling at every width, so it needs no roster row.
    */
    pub fn identity(self) -> Cow<'static, str> {
        self.spelling(|row| row.1)
    }

    /* The name the atom's symbol is installed under. */
    pub fn symbol_name(self) -> Cow<'static, str> {
        self.spelling(|row| row.2)
    }

    fn spelling(
        self,
        column: fn(&(Self, &'static str, &'static str)) -> &'static str,
    ) -> Cow<'static, str> {
        match (self.roster_ordinal(), self) {
            (Some(ordinal), _) => Cow::Borrowed(column(&Self::SPELLINGS[ordinal])),
            (None, Self::UnboundedInteger(IntegerSign::Signed)) => Cow::Borrowed("i"),
            (None, Self::UnboundedInteger(IntegerSign::Unsigned)) => Cow::Borrowed("u"),
            (None, Self::Integer(carrier)) => Cow::Owned(carrier.to_string()),
            (None, _) => unreachable!("every atom but an integer carrier is a roster member"),
        }
    }
}

/*
    Closed semantic identity for the fixed `core::*` mathematical
    declarations (PROOF-CONTRACT-MIGRATION): the compiler-known universe and
    sort vocabulary the
    [mathematical bindings](wiki/spec/proofs/mathematical_bindings.md) spec
    installs. Ordinals are the exact root-child slots following the builtin
    function slots; names are diagnostic only.
*/
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FixedCoreDeclaration {
    /* `core::Level` — the universe-level domain. */
    Level,
    /* `core::Type` — the sort of types; `core::Type<u>` applies one level. */
    Type,
    /* `core::Strict` — the strict-proposition sort. */
    Strict,
    /* `core::Squash` — the witness-hiding proposition squash. */
    Squash,
    /// `core::Identity::<T>(left, right)` — proof-relevant kernel identity.
    Identity,
    /* `core::Box` — the relevant type of a strict proposition. */
    Box,
    /* `core::Empty` — uninhabited strict proposition in `Strict<0>`. */
    Empty,
    /* `core::absurd` — eliminates `Empty` into any mathematical type or proposition. */
    Absurd,
    /* `core::box` — wraps strict evidence into `Box<Claim>`. */
    BoxIntro,
    /* `core::unbox` — non-dependent elimination of `Box<Claim>`. */
    Unbox,
    /* `core::open_box` — dependent elimination of `Box<Claim>`. */
    OpenBox,
    /* `core::squash` — establishes witness-hidden existence in `Squash<Carrier>`. */
    SquashIntro,
    /* `core::open_squash` — eliminates `Squash<Carrier>` into a strict proposition. */
    OpenSquash,
    /* `core::reflexivity` — introduces `Identity<T>(value, value)`. */
    Reflexivity,
    /* `core::eliminate_identity` — dependent elimination of `Identity<T>(start, end)`. */
    EliminateIdentity,
    /* `core::maximum_level` — least upper bound of two universe levels. */
    MaximumLevel,
}

impl FixedCoreDeclaration {
    pub const COUNT: usize = 16;

    /// The fixed vocabulary in root-child order: every member's
    /// [`ordinal`](Self::ordinal) is its index here.
    pub const ALL: [Self; Self::COUNT] = [
        Self::Level,
        Self::Type,
        Self::Strict,
        Self::Squash,
        Self::Identity,
        Self::Box,
        Self::Empty,
        Self::Absurd,
        Self::BoxIntro,
        Self::Unbox,
        Self::OpenBox,
        Self::SquashIntro,
        Self::OpenSquash,
        Self::Reflexivity,
        Self::EliminateIdentity,
        Self::MaximumLevel,
    ];

    /// Stable atoms for qualified type identities. Only sealed declarations
    /// receive these atoms, even if an authored declaration has the same name.
    pub const fn identity(self) -> &'static str {
        match self {
            Self::Level => "proof-level",
            Self::Type => "proof-type",
            Self::Strict => "proof-strict",
            Self::Squash => "proof-squash",
            Self::Identity => "proof-identity",
            Self::Box => "proof-box",
            Self::Empty => "proof-empty",
            Self::Absurd => "proof-absurd",
            Self::BoxIntro => "proof-box-intro",
            Self::Unbox => "proof-unbox",
            Self::OpenBox => "proof-open-box",
            Self::SquashIntro => "proof-squash-intro",
            Self::OpenSquash => "proof-open-squash",
            Self::Reflexivity => "proof-reflexivity",
            Self::EliminateIdentity => "proof-eliminate-identity",
            Self::MaximumLevel => "proof-maximum-level",
        }
    }

    /// The internal label used for the kernel slot and diagnostics.
    pub const fn name(self) -> &'static str {
        match self {
            Self::Level => "core::Level",
            Self::Type => "core::Type",
            Self::Strict => "core::Strict",
            Self::Squash => "core::Squash",
            Self::Identity => "core::Identity",
            Self::Box => "core::Box",
            Self::Empty => "core::Empty",
            Self::Absurd => "core::absurd",
            Self::BoxIntro => "core::box",
            Self::Unbox => "core::unbox",
            Self::OpenBox => "core::open_box",
            Self::SquashIntro => "core::squash",
            Self::OpenSquash => "core::open_squash",
            Self::Reflexivity => "core::reflexivity",
            Self::EliminateIdentity => "core::eliminate_identity",
            Self::MaximumLevel => "core::maximum_level",
        }
    }

    /*
        The member's slot within the fixed vocabulary — its index in
        [`Self::ALL`]. The root-child position is
        `BUILTIN_TYPE_COUNT + BuiltinFunction::COUNT + ordinal`.
    */
    pub const fn ordinal(self) -> usize {
        match self {
            Self::Level => 0,
            Self::Type => 1,
            Self::Strict => 2,
            Self::Squash => 3,
            Self::Identity => 4,
            Self::Box => 5,
            Self::Empty => 6,
            Self::Absurd => 7,
            Self::BoxIntro => 8,
            Self::Unbox => 9,
            Self::OpenBox => 10,
            Self::SquashIntro => 11,
            Self::OpenSquash => 12,
            Self::Reflexivity => 13,
            Self::EliminateIdentity => 14,
            Self::MaximumLevel => 15,
        }
    }

    pub const fn from_ordinal(ordinal: usize) -> Option<Self> {
        if ordinal < Self::COUNT {
            Some(Self::ALL[ordinal])
        } else {
            None
        }
    }

    /// Select a member after a file import has identified the installed foundation.
    pub fn from_foundation_member(member: &str) -> Option<Self> {
        match member {
            "Level" => Some(Self::Level),
            "Type" => Some(Self::Type),
            "Strict" => Some(Self::Strict),
            "Squash" => Some(Self::Squash),
            "Identity" => Some(Self::Identity),
            "Box" => Some(Self::Box),
            "Empty" => Some(Self::Empty),
            "absurd" => Some(Self::Absurd),
            "box" => Some(Self::BoxIntro),
            "unbox" => Some(Self::Unbox),
            "open_box" => Some(Self::OpenBox),
            "squash" => Some(Self::SquashIntro),
            "open_squash" => Some(Self::OpenSquash),
            "reflexivity" => Some(Self::Reflexivity),
            "eliminate_identity" => Some(Self::EliminateIdentity),
            "maximum_level" => Some(Self::MaximumLevel),
            _ => None,
        }
    }
}

/*
    Mathematical members owned by a builtin carrier. Their child slots, not
    authored names, identify them after resolution.
*/
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, record_storage::Record)]
pub enum BuiltinTypeMember {
    /* The selected address model's exclusive upper bound in proof Int. */
    AddressBound,
}

impl BuiltinTypeMember {
    pub const fn owner(self) -> BuiltinTypeAtom {
        match self {
            Self::AddressBound => BuiltinTypeAtom::Address,
        }
    }

    pub const fn ordinal(self) -> usize {
        0
    }
}
