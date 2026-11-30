#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum ArithmeticDomain {
    Exact,
    Wrapping,
    Saturating,
    Trapping,
}

impl ArithmeticDomain {
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "Wrapping" => Some(Self::Wrapping),
            "Saturating" => Some(Self::Saturating),
            "Trapping" => Some(Self::Trapping),
            _ => None,
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Self::Exact => "Exact",
            Self::Wrapping => "Wrapping",
            Self::Saturating => "Saturating",
            Self::Trapping => "Trapping",
        }
    }

    /// The operator suffix that selects this policy for one operation:
    /// `a +% b` wraps, `a +| b` saturates, `a +! b` traps. The bare
    /// operator is Exact and has no suffix.
    pub const fn operator_suffix(self) -> &'static str {
        match self {
            Self::Exact => "",
            Self::Wrapping => "%",
            Self::Saturating => "|",
            Self::Trapping => "!",
        }
    }

    pub fn combine(self, other: Self) -> Self {
        match (self, other) {
            (Self::Exact, domain) | (domain, Self::Exact) => domain,
            (left, _) => left,
        }
    }
}
