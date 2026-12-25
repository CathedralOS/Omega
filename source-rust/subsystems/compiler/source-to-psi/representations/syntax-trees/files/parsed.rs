// Support module defining per-file parsed source associations and relocatable standalone `ParsedUnit` pages.

use crate::item::ItemHandle;
use arena::{Arena, HandleSpan};
use source_files::{DependencyScope, SourceOrigin};
use source_text::SourceId;
use std::ops::Range;
use std::path::Path;
use std::sync::Arc;

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ParsedRootItems {
    pub items: Vec<ItemHandle>, // All root items parsed from one file, in authored order.
    pub import_range: Range<usize>, // First through last `use`, including any intervening declarations.
}

impl ParsedRootItems {
    // The densest tenth of source/ files over 512 bytes start around
    // one root per 186 bytes. Denser inputs grow normally.
    pub(crate) fn estimated_count(source_bytes: usize) -> usize {
        source_bytes.div_ceil(180)
    }

    pub fn for_source_bytes(source_bytes: usize) -> Self {
        Self {
            items: Vec::with_capacity(Self::estimated_count(source_bytes)),
            import_range: 0..0,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParsedSource {
    pub source_id: SourceId,
    pub path: Box<Path>,
    pub source: Arc<str>,
    pub origin: Option<SourceOrigin>,
    pub root_items: Vec<ItemHandle>, // Root declarations belonging to this file in the shared forest.
    pub import_root_range: Range<usize>, // Slice into `root_items` covering this file's import declarations.
    pub scope: DependencyScope,
}

impl Default for ParsedSource {
    fn default() -> Self {
        Self {
            source_id: SourceId::default(),
            path: Path::new("").into(),
            source: Arc::from(""),
            origin: None,
            root_items: Vec::new(),
            import_root_range: 0..0,
            scope: DependencyScope::Product,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ParsedSources {
    pub sources: Arena<ParsedSource>,
    pub batch: HandleSpan<ParsedSource>,
}

/// One source parsed into its own standalone page under private
/// coordinates, retained so a later admission of the same bytes can adopt
/// it instead of parsing again.
#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct ParsedUnit {
    pub syntax: crate::SyntaxTrees, // Must hold a single page so `relocate_unit` can rebase it cleanly.
    pub source: Arc<str>, // Raw source bytes retained for downstream diagnostics and reuse checks.
    pub root_items: Vec<ItemHandle>, // Root item handles in `syntax`'s private coordinates; relocated on admission.
    pub import_root_range: Range<usize>, // Slice into `root_items` covering import declarations.
}

impl ParsedUnit {
    /// Copy this file's standalone tree and roots to their admitted coordinates.
    pub fn at_coordinates(
        &self,
        source_id: SourceId,
        generation: u32,
    ) -> Result<(crate::SyntaxTrees, Vec<ItemHandle>), &'static str> {
        use crate::SyntaxRelocate;
        // Generation 0 is reserved for `Handle::invalid()` in `arena`.
        if generation == 0 {
            return Err("syntax page identity must be nonzero");
        }
        let mut syntax = self.syntax.clone();
        let mut roots = self.root_items.clone();
        roots.relocate(&syntax.relocate_unit(source_id, generation)?);
        Ok((syntax, roots))
    }

    /// Move this file's standalone tree and roots to their admitted coordinates in place,
    /// avoiding a deep clone when the caller uniquely owns the parsed unit.
    pub fn into_coordinates(
        mut self,
        source_id: SourceId,
        generation: u32,
    ) -> Result<(crate::SyntaxTrees, Vec<ItemHandle>), &'static str> {
        use crate::SyntaxRelocate;
        // Generation 0 is reserved for `Handle::invalid()` in `arena`.
        if generation == 0 {
            return Err("syntax page identity must be nonzero");
        }
        self.root_items
            .relocate(&self.syntax.relocate_unit(source_id, generation)?);
        Ok((self.syntax, self.root_items))
    }

    pub fn root_items(&self) -> &[ItemHandle] {
        &self.root_items
    }
}
