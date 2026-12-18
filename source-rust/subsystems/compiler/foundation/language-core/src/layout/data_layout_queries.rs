// Identifies the `size_of` and `align_of` type-layout query spellings shared
// by resolution, typing, and lowering.

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum DataLayoutQueryKind {
    Size,      // `size_of::<T>()`: the fixed complete extent in bytes, including padding.
    Alignment, // `align_of::<T>()`: the validated alignment in bytes.
}

impl DataLayoutQueryKind {
    pub fn from_target_name(name: &str) -> Option<Self> {
        match name {
            "size_of" => Some(Self::Size),
            "align_of" => Some(Self::Alignment),
            _ => None,
        }
    }

    pub fn target_name(self) -> &'static str {
        match self {
            Self::Size => "size_of",
            Self::Alignment => "align_of",
        }
    }
}

// Only recognize a layout query when no local/imported symbol shadows it and
// there is no receiver, so user functions or methods named `size_of`/`align_of`
// continue to resolve normally.
pub fn is_data_layout_query_spelling(
    target: &str,
    target_symbol_valid: bool,
    receiver_valid: bool,
) -> bool {
    !target_symbol_valid
        && !receiver_valid
        && DataLayoutQueryKind::from_target_name(target).is_some()
}
