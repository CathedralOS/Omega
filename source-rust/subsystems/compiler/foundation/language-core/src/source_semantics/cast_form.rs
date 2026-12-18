// Distinguishes value conversions (`as T`), reference-access recasts, and
// domain-adjustment cast runs (`=D`, `-D`, `+D`) carried from parsing through
// typing, lowering, and package review.

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, record_storage::Record)]
pub enum CastForm {
    #[default]
    Value, // Value conversion (`x as T`).
    Recast(crate::ReferenceAccess), // Re-view the same backing with the stated reference access.
    // One `=D`, `-D` or `+D` operation. Typing accounts for the entire
    // run and sets each entry's result type. Lowering and package review
    // read the operation with the domain it selected.
    Entry(CastEntry),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum CastEntryKind {
    Keep,   // `=D`: the operand carries `D` and so does the result.
    Remove, // `-D`: the operand carries `D` and the result does not.
    Add,    // `+D`: the operand lacks `D` and the result carries it.
}

impl CastEntryKind {
    pub const fn sign(self) -> &'static str {
        match self {
            Self::Keep => "=",
            Self::Remove => "-",
            Self::Add => "+",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct CastEntry {
    pub kind: CastEntryKind,
    pub first: bool, // The innermost entry: its operand is the value the whole cast accounts for.
    pub after_carrier: bool, // The run follows `as T`, which may only add.
    pub slice_element: bool, // Bracketed `[=A -B +C]` targeting the immediate element of a borrowed slice.
}

impl CastForm {
    pub fn is_recast(self) -> bool {
        matches!(self, Self::Recast(_))
    }

    pub const fn recast_access(self) -> Option<crate::ReferenceAccess> {
        match self {
            Self::Value | Self::Entry(_) => None,
            Self::Recast(access) => Some(access),
        }
    }

    pub const fn entry(self) -> Option<CastEntry> {
        match self {
            Self::Entry(entry) => Some(entry),
            Self::Value | Self::Recast(_) => None,
        }
    }
}
