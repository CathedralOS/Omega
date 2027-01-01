#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

//! Cold diagnostic provenance side table mapping synthetic `SourceSpan`s
//! carried through Stage 05/06 back to external `ChiOrigin` records.

use chi::{ChiModuleView, ChiOrigin};
use source_text::{SourceId, SourceSpan, Span};

use crate::{SourceOrigin, Unpositioned};

/// Dedicated synthetic `SourceId` reserved for external Chi origin spans.
/// External Chi compilations have no text source files, so this sentinel
/// never collides with authored source file IDs.
pub const CHI_ORIGIN_SOURCE_ID: SourceId = SourceId(0x00C0_0001);

/// One cold diagnostic origin entry recorded during external Chi lowering.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ChiOriginEntry {
    pub origin: ChiOrigin,
    pub tag_text: Option<Box<str>>,
}

impl ChiOriginEntry {
    /// Format this origin into a concise human-readable diagnostic location.
    pub fn format_location(&self) -> String {
        match self.origin {
            ChiOrigin::None => String::new(),
            ChiOrigin::SourceSpan {
                file_id,
                start_byte,
                byte_len,
            } => format!("source_file#{file_id}@{start_byte}+{byte_len}"),
            ChiOrigin::GeneratorLocation {
                guest_pc, op_index, ..
            } => match self.tag_text.as_deref() {
                Some(tag) if !tag.is_empty() => {
                    format!("guest_pc=0x{guest_pc:x} op#{op_index} ({tag})")
                }
                Some(_) | None => format!("guest_pc=0x{guest_pc:x} op#{op_index}"),
            },
        }
    }
}

/// Cold side table mapping synthetic `SourceSpan` offsets back to `ChiOrigin`.
#[derive(Debug, Clone, Default)]
pub struct ChiOriginTable {
    entries: Vec<ChiOriginEntry>,
}

impl ChiOriginTable {
    pub fn new() -> Self {
        Self {
            entries: Vec::new(),
        }
    }

    /// Intern a non-empty `ChiOrigin` into a deterministic synthetic `SourceOrigin`.
    pub fn intern(&mut self, origin: ChiOrigin, view: ChiModuleView<'_>) -> SourceOrigin {
        if matches!(origin, ChiOrigin::None) {
            return SourceOrigin::Unpositioned(Unpositioned::SpanAbsent);
        }
        let slot =
            if let Some(existing) = self.entries.iter().position(|entry| entry.origin == origin) {
                existing
            } else {
                let tag_text = match origin {
                    ChiOrigin::GeneratorLocation { tag, .. } => view
                        .str_text(tag)
                        .filter(|text| !text.is_empty())
                        .map(Box::from),
                    ChiOrigin::None | ChiOrigin::SourceSpan { .. } => None,
                };
                let next_slot = self.entries.len();
                self.entries.push(ChiOriginEntry { origin, tag_text });
                next_slot
            };
        let span = SourceSpan::new(CHI_ORIGIN_SOURCE_ID, Span::new(slot, slot + 1));
        SourceOrigin::Authored(span)
    }

    /// Resolve a synthetic `SourceSpan` returned by Stage 05/06 back to its `ChiOriginEntry`.
    pub fn resolve_span(&self, span: SourceSpan) -> Option<&ChiOriginEntry> {
        if span.source_id != CHI_ORIGIN_SOURCE_ID {
            return None;
        }
        self.entries.get(span.span.start)
    }

    /// Look up an entry by synthetic span if present.
    pub fn resolve_optional_span(&self, span: Option<SourceSpan>) -> Option<&ChiOriginEntry> {
        span.and_then(|source_span| self.resolve_span(source_span))
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
}
