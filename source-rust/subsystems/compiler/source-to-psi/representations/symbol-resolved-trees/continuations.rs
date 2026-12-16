use crate::source_resolved::{
    AuthoredDeclarationSelections, AuthoredSelectionExtensionFrontier,
    AuthoredSelectionExtensionRebaseError, SymbolResolvedTrees,
};
use std::sync::Arc;
use symbols::SymbolHandle;

/// A completed body batch carries its exact predecessor, not the resolver's
/// pending syntax. Typing validates this pairing before accepting the batch.
#[derive(Debug)]
pub struct RebasedResolvedBodyCompletion {
    pub successor: Arc<SymbolResolvedTrees>,
    pub predecessor: Arc<SymbolResolvedTrees>,
    pub selected: Vec<SymbolHandle>,
}

/// Source activation changes lookup membership without changing declarations.
/// The private pairing lets the typed owner adopt precisely this activation.
pub struct ResolvedSourceActivation {
    predecessor: Arc<SymbolResolvedTrees>,
    successor: Arc<SymbolResolvedTrees>,
}

/// Generated typing allocations reserve IDs before deferred resolution resumes.
/// This transition changes no declarations and validates the retained prefix once.
pub struct ResolvedAllocationExtension {
    predecessor: Arc<SymbolResolvedTrees>,
    successor: Arc<SymbolResolvedTrees>,
}

impl ResolvedAllocationExtension {
    pub fn new(
        predecessor: Arc<SymbolResolvedTrees>,
        symbols: &crate::source_symbols::SymbolTable,
        domains: &crate::source_tables::SemanticDomainTable,
        service_rows: &crate::source_tables::ServiceReachRowTable,
    ) -> Result<Self, String> {
        if !symbols.is_generated_extension_of(&predecessor.symbols) {
            return Err("prepared allocation join changed retained source custody or appended authored symbols".into());
        }
        if domains.len() < predecessor.semantic_domains.len() {
            return Err("prepared allocation join truncated retained semantic domains".into());
        }
        if !domains.starts_with(&predecessor.semantic_domains) {
            for ordinal in 1..=predecessor.semantic_domains.len() {
                let identity = semantic_vocabulary::SemanticDomainId(ordinal as u32);
                if domains.name(identity) != predecessor.semantic_domains.name(identity) {
                    return Err(format!(
                        "prepared allocation join changed retained semantic domain {ordinal}"
                    ));
                }
            }
        }
        if !service_rows.starts_with(&predecessor.service_reach_rows) {
            return Err("prepared allocation join changed retained service-row storage".into());
        }
        let mut successor = Arc::clone(&predecessor);
        let symbols_changed = predecessor.symbols != *symbols;
        let domains_changed = domains.len() != predecessor.semantic_domains.len();
        let service_rows_changed = service_rows.len() != predecessor.service_reach_rows.len();
        if symbols_changed || domains_changed || service_rows_changed {
            let prepared = Arc::make_mut(&mut successor);
            if symbols_changed {
                prepared.symbols = symbols.clone();
            }
            if domains_changed {
                prepared.semantic_domains = domains.clone();
            }
            if service_rows_changed {
                prepared.service_reach_rows = service_rows.clone();
            }
        }
        Ok(Self {
            predecessor,
            successor,
        })
    }

    pub fn successor(&self) -> Arc<SymbolResolvedTrees> {
        Arc::clone(&self.successor)
    }

    pub fn into_parts(self) -> (Arc<SymbolResolvedTrees>, Arc<SymbolResolvedTrees>) {
        (self.predecessor, self.successor)
    }
}

impl ResolvedSourceActivation {
    pub fn new(
        predecessor: Arc<SymbolResolvedTrees>,
        sources: Arc<crate::source_inputs::SourceMap>,
        bindings: Vec<crate::source_symbols::SourceScopedTopLevelBinding>,
    ) -> Result<Self, String> {
        let symbols = predecessor
            .symbols
            .clone()
            .begin_source_activation(sources, bindings)?
            .finish();
        let mut successor = predecessor.as_ref().clone();
        successor.symbols = symbols;
        Ok(Self {
            predecessor,
            successor: Arc::new(successor),
        })
    }

    pub fn successor(&self) -> Arc<SymbolResolvedTrees> {
        Arc::clone(&self.successor)
    }

    pub fn into_parts(self) -> (Arc<SymbolResolvedTrees>, Arc<SymbolResolvedTrees>) {
        (self.predecessor, self.successor)
    }
}

#[derive(Debug, PartialEq, Eq)]
pub struct SeededSymbolResolvedTrees {
    pub trees: SymbolResolvedTrees,
    pub authored_selection_frontier: AuthoredSelectionExtensionFrontier,
    pub retained_base: Arc<SymbolResolvedTrees>,
}

/*
    A seeded resolved extension whose authored-selection suffix has been
    joined to the destination typed base ledger. The exact resolved base stays
    inside the carrier so the next phase can reject cross-paired continuations.
*/
#[derive(Debug, PartialEq, Eq)]
pub struct RebasedSeededSymbolResolvedTrees {
    trees: Arc<SymbolResolvedTrees>,
    retained_base: Arc<SymbolResolvedTrees>,
}

impl SeededSymbolResolvedTrees {
    pub fn trees(&self) -> &SymbolResolvedTrees {
        &self.trees
    }

    pub fn rebase_authored_selections_for_typed_continuation(
        self,
        destination_base: &AuthoredDeclarationSelections,
    ) -> Result<RebasedSeededSymbolResolvedTrees, (Self, AuthoredSelectionExtensionRebaseError)>
    {
        match self
            .trees
            .rebase_authored_selection_extension(self.authored_selection_frontier, destination_base)
        {
            Ok(trees) => Ok(RebasedSeededSymbolResolvedTrees {
                trees: Arc::new(trees),
                retained_base: self.retained_base,
            }),
            Err((trees, error)) => Err((Self { trees, ..self }, error)),
        }
    }
}

impl RebasedSeededSymbolResolvedTrees {
    pub fn trees(&self) -> &SymbolResolvedTrees {
        &self.trees
    }

    pub fn shared_trees(&self) -> Arc<SymbolResolvedTrees> {
        Arc::clone(&self.trees)
    }

    pub fn into_typing_continuation_parts(
        self,
    ) -> (Arc<SymbolResolvedTrees>, Arc<SymbolResolvedTrees>) {
        (self.trees, self.retained_base)
    }
}
