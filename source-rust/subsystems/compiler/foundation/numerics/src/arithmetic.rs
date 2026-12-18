// Support module for `numerics`: defines the four integer/float arithmetic
// policy domains (`Exact`, `Wrapping`, `Saturating`, `Trapping`) and their
// operator suffixes and combination rule.

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum ArithmeticDomain {
    Exact,      // Default policy: mathematical result must be proved representable in the carrier.
    Wrapping,   // Suffix `%`: two's-complement wrap modulo 2^width.
    Saturating, // Suffix `|`: clamp out-of-range results to carrier endpoints.
    Trapping,   // Suffix `!`: trap at runtime if the mathematical result leaves the carrier.
}

impl ArithmeticDomain {
    // Only explicit wrapper policy names parse here; `Exact` is the unadorned default.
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

    // `Exact` is the identity element; when both sides carry explicit non-Exact
    // domains, the left operand's domain wins.
    pub fn combine(self, other: Self) -> Self {
        match (self, other) {
            (Self::Exact, domain) | (domain, Self::Exact) => domain,
            (left, _) => left,
        }
    }
}
