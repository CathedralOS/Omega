//! Structured refusal kinds attached to compiler diagnostics.
//!
//! Stages are migrated one refusal family at a time so negative tests can pin
//! the refusal kind and source span rather than matching prose wording.

/// Structured reason a compiler stage refused a program.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, record_storage::Record)]
pub enum RefusalKind {
    Parse(ParseRefusalKind),
}

impl RefusalKind {
    /// Stable machine-readable identifier for this refusal kind.
    pub const fn identity(self) -> &'static str {
        match self {
            Self::Parse(kind) => kind.identity(),
        }
    }
}

impl From<ParseRefusalKind> for RefusalKind {
    fn from(kind: ParseRefusalKind) -> Self {
        Self::Parse(kind)
    }
}

/// The ways a token stream can fail to match the Omega grammar in Stage 01.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, record_storage::Record)]
pub enum ParseRefusalKind {
    /// A token appeared where the grammar does not allow it.
    UnexpectedToken,
    /// The source ended before the current construct completed.
    UnexpectedEnd,
    /// A retired surface syntax form was used where its replacement is required.
    RetiredSyntax,
    /// Two arms of a `match` or `transition` were written without `,` between them.
    MissingArmComma,
    /// An integer literal failed syntax or range validation.
    InvalidIntegerLiteral,
    /// A floating-point literal failed syntax validation.
    InvalidFloatLiteral,
    /// A string literal contained non-UTF-8 raw bytes where UTF-8 text is required.
    RawByteStringNotAllowed,
    /// An inclusive range (`..=`) lacked its end expression.
    InclusiveRangeMissingEnd,
    /// A declaration description (`Describe::<...>`) was called as an executable value.
    NonCallableDescription,
    /// An import declaration or file alias violated import syntax rules.
    InvalidImport,
    /// A constant declaration lacked both a type annotation and a typed initializer.
    UntypedAnonymousConstant,
    /// A contract or declaration clause was duplicated or conflicted with another clause.
    InvalidClause,
    /// An inline assembly block violated assembly syntax rules.
    InvalidAssembly,
    /// A construct violated a structural grammar rule not covered by a narrower kind.
    InvalidSyntax,
}

impl ParseRefusalKind {
    /// Stable machine-readable identifier for this parse refusal kind.
    pub const fn identity(self) -> &'static str {
        match self {
            Self::UnexpectedToken => "parse:unexpected_token",
            Self::UnexpectedEnd => "parse:unexpected_end",
            Self::RetiredSyntax => "parse:retired_syntax",
            Self::MissingArmComma => "parse:missing_arm_comma",
            Self::InvalidIntegerLiteral => "parse:invalid_integer_literal",
            Self::InvalidFloatLiteral => "parse:invalid_float_literal",
            Self::RawByteStringNotAllowed => "parse:raw_byte_string_not_allowed",
            Self::InclusiveRangeMissingEnd => "parse:inclusive_range_missing_end",
            Self::NonCallableDescription => "parse:non_callable_description",
            Self::InvalidImport => "parse:invalid_import",
            Self::UntypedAnonymousConstant => "parse:untyped_anonymous_constant",
            Self::InvalidClause => "parse:invalid_clause",
            Self::InvalidAssembly => "parse:invalid_assembly",
            Self::InvalidSyntax => "parse:invalid_syntax",
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Diagnostic, write_diagnostics};

    #[test]
    fn diagnostic_attaches_refusal_kind_without_changing_rendered_text() {
        let plain = Diagnostic::error("expected `:`");
        assert_eq!(plain.refusal_kind, None);

        let structured =
            Diagnostic::error("expected `:`").with_refusal_kind(ParseRefusalKind::UnexpectedToken);
        assert_eq!(
            structured.refusal_kind,
            Some(RefusalKind::Parse(ParseRefusalKind::UnexpectedToken))
        );
        assert_eq!(
            structured.refusal_kind.unwrap().identity(),
            "parse:unexpected_token"
        );

        let mut plain_text = String::new();
        let mut structured_text = String::new();
        write_diagnostics(&mut plain_text, &[plain]).unwrap();
        write_diagnostics(&mut structured_text, &[structured]).unwrap();
        assert_eq!(plain_text, structured_text);
    }
}
