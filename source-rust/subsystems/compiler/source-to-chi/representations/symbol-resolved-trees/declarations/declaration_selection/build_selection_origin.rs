// Support module for `declaration_selection`: records the immutable Build
// activation, authoring machine, occurrence span, and optional event ordinal.

use source_admission::RetainedDeclaration;
use source_text::Span;
use symbols::SymbolKind;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BuildSelectionOrigin {
    activation: RetainedDeclaration,
    author: RetainedDeclaration,
    occurrence: Span,
    event_ordinal: Option<u64>,
}

impl BuildSelectionOrigin {
    pub fn from_retained_parts(
        activation: RetainedDeclaration,
        author: RetainedDeclaration,
        occurrence: Span,
        event_ordinal: Option<u64>,
    ) -> Result<Self, &'static str> {
        if activation.kind() != SymbolKind::Machine || author.kind() != SymbolKind::Machine {
            return Err("Build selection activation and author must be machine declarations");
        }
        if occurrence.start >= occurrence.end
            || author
                .source()
                .source
                .get(occurrence.start..occurrence.end)
                .is_none()
        {
            return Err("Build selection has an invalid authored occurrence");
        }
        // Re-wrap through `RetainedDeclaration::from_retained_parts` to scrub
        // per-compilation SourceIds so the origin stays portable.
        let portable = |declaration: RetainedDeclaration| {
            RetainedDeclaration::from_retained_parts(
                declaration.source().clone(),
                declaration.span(),
                declaration.kind(),
            )
        };
        Ok(Self {
            activation: portable(activation)?,
            author: portable(author)?,
            occurrence,
            event_ordinal,
        })
    }

    pub fn activation(&self) -> &RetainedDeclaration {
        &self.activation
    }
    pub fn author(&self) -> &RetainedDeclaration {
        &self.author
    }
    pub const fn occurrence(&self) -> Span {
        self.occurrence
    }
    pub const fn event_ordinal(&self) -> Option<u64> {
        self.event_ordinal
    }
}
