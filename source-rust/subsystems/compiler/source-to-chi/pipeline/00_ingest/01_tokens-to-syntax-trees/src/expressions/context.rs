// Defines `ExpressionContext`, the grammar mode controlling whether struct
// literals, `in` membership chains, type expressions, and logical subjects are
// permitted at the current parse site.

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ExpressionContext {
    Default, // Ordinary expression: struct literals and `in` membership allowed; no type expressions.
    NoStructLiteral, // Condition/header expression before `{`: suppresses `Name { ... }` ambiguity.
    TypeExpressionNoStructLiteral, // Boolean condition that also permits type expressions, still suppressing struct literals.
    NoStructLiteralOrMembership, // Range bound or similar site where both `{` and `in` belong to the enclosing construct.
    ProofFact, // Top-level contract fact: type expressions allowed; `{` and `in` handled by the fact parser.
    GroupedProofFact, // Parenthesized proof fact: re-enables struct literals and `in` membership inside `(...)`.
    LogicalProofFact, // Top-level domain/trait logical fact: like `ProofFact`, plus logical subjects.
    LogicalTypeExpressionNoStructLiteral, // Logical condition before `{`: logical subjects and type expressions, no struct literals.
    LogicalValue, // Value subexpression inside a logical fact: struct literals, `in`, and logical subjects; no type expressions.
    GroupedLogicalProofFact, // Parenthesized logical fact: re-enables struct literals and `in` membership with logical subjects.
}

impl ExpressionContext {
    pub(crate) const fn allows_struct_literal(self) -> bool {
        matches!(
            self,
            Self::Default
                | Self::GroupedProofFact
                | Self::GroupedLogicalProofFact
                | Self::LogicalValue
        )
    }

    pub(crate) const fn allows_membership(self) -> bool {
        !matches!(
            self,
            Self::NoStructLiteralOrMembership | Self::ProofFact | Self::LogicalProofFact
        )
    }

    pub(crate) const fn allows_type_expression(self) -> bool {
        matches!(
            self,
            Self::ProofFact
                | Self::GroupedProofFact
                | Self::LogicalProofFact
                | Self::GroupedLogicalProofFact
                | Self::TypeExpressionNoStructLiteral
                | Self::LogicalTypeExpressionNoStructLiteral
        )
    }

    pub(crate) const fn boolean(self) -> Self {
        match self {
            Self::Default => Self::GroupedProofFact,
            Self::NoStructLiteral => Self::TypeExpressionNoStructLiteral,
            Self::NoStructLiteralOrMembership => Self::ProofFact,
            Self::LogicalValue => Self::GroupedLogicalProofFact,
            Self::TypeExpressionNoStructLiteral
            | Self::ProofFact
            | Self::GroupedProofFact
            | Self::LogicalProofFact
            | Self::LogicalTypeExpressionNoStructLiteral
            | Self::GroupedLogicalProofFact => self,
        }
    }

    pub(crate) const fn allows_logical_subject(self) -> bool {
        matches!(
            self,
            Self::LogicalProofFact
                | Self::GroupedLogicalProofFact
                | Self::LogicalTypeExpressionNoStructLiteral
                | Self::LogicalValue
        )
    }

    pub(crate) const fn value(self) -> Self {
        if self.allows_logical_subject() {
            Self::LogicalValue
        } else {
            Self::Default
        }
    }

    pub(crate) const fn grouped(self) -> Self {
        if matches!(self, Self::LogicalValue) {
            Self::LogicalValue
        } else if self.allows_logical_subject() {
            Self::GroupedLogicalProofFact
        } else if self.allows_type_expression() {
            Self::GroupedProofFact
        } else {
            Self::Default
        }
    }
}
