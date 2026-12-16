use crate::resolver::resolve_deferred;
use crate::source_inputs::SourceMap;
use crate::source_resolved::SymbolResolvedTrees;
use crate::source_resolved::continuations::{
    RebasedSeededSymbolResolvedTrees, SeededSymbolResolvedTrees,
};
use crate::{DeferredResolvedFrontier, ResolutionRequest};
use diagnostics::Diagnostic;
use std::sync::Arc;
use syntax_trees::SyntaxTrees;

/* A later-stratum forest appended to an exact retained base. */
pub struct ExtensionRequest {
    /*
        Shared with the typed base that owns it; the extension reads it and
        never needs a private copy of the whole predecessor.
    */
    pub base: Arc<SymbolResolvedTrees>,
    pub syntax: SyntaxTrees,
    /* Must retain the base's exact source frontier. */
    pub sources: Arc<SourceMap>,
    pub top_level_bindings: Vec<crate::source_symbols::SourceScopedTopLevelBinding>,
}

/*
    Append authored declarations to an already activated source base. Their
    implementations remain pending, exactly as in a fresh source request.
*/
pub(crate) fn resolve_deferred_extension(
    request: ExtensionRequest,
) -> Result<DeferredResolvedExtension, Vec<Diagnostic>> {
    let ExtensionRequest {
        base,
        syntax,
        sources,
        top_level_bindings,
    } = request;
    let predecessor = base;
    let successor = resolve_deferred(ResolutionRequest {
        syntax,
        sources: Some(sources),
        top_level_bindings,
        retained_base: Some(Arc::clone(&predecessor)),
    })?;
    Ok(DeferredResolvedExtension {
        successor,
        predecessor,
    })
}

/* New deferred syntax and its exact resolved predecessor travel together. */
pub struct DeferredResolvedExtension {
    successor: DeferredResolvedFrontier,
    predecessor: Arc<SymbolResolvedTrees>,
}

impl DeferredResolvedExtension {
    /*
        Join the typed predecessor's selection suffix once, on both the
        declaration input and the frontier which will later complete its bodies.
    */
    pub fn rebase_for_typed_continuation(
        mut self,
        selections: &crate::source_resolved::AuthoredDeclarationSelections,
    ) -> Result<(RebasedSeededSymbolResolvedTrees, DeferredResolvedFrontier), Vec<Diagnostic>> {
        let source = SeededSymbolResolvedTrees {
            trees: Arc::unwrap_or_clone(std::mem::take(&mut self.successor.trees)),
            authored_selection_frontier: self.predecessor.authored_selection_extension_frontier(),
            retained_base: self.predecessor,
        }
        .rebase_authored_selections_for_typed_continuation(selections)
        .map_err(|(_, reason)| {
            vec![
                Diagnostic::error(format!(
                    "authored declaration extension lost its typed selection prefix: {reason:?}"
                ))
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect),
            ]
        })?;
        self.successor.trees = source.shared_trees();
        Ok((source, self.successor))
    }
}

/// Materialize the fixture's complete forest through ordinary body completion.
#[cfg(test)]
pub(crate) fn resolve_extension(
    request: ExtensionRequest,
) -> Result<SeededSymbolResolvedTrees, Vec<Diagnostic>> {
    let extension = resolve_deferred_extension(request)?;
    Ok(SeededSymbolResolvedTrees {
        trees: extension.successor.into_complete_trees()?,
        authored_selection_frontier: extension
            .predecessor
            .authored_selection_extension_frontier(),
        retained_base: extension.predecessor,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse(source: &str, id: source_text::SourceId) -> SyntaxTrees {
        let tokens = crate::frontend_fixture::Lexer::new(source)
            .tokenize()
            .expect("fixture should lex");
        crate::frontend_fixture::parse_syntax_trees_with_id(id, &tokens)
            .expect("fixture should parse")
    }

    #[test]
    fn rebased_extension_shares_arc_with_frontier_and_preserves_base_prefix() {
        let base_text = "
            data Pair<T [copy]> [copy] { first: T; second: T; }
            domain i32::Positive requires self > 0;
            machine base_helper(x: i32) -> i32 requires x > 0 { x }
        ";
        let mut sources = SourceMap::default();
        let base_id = sources
            .add("ext/base.omg".into(), base_text.into())
            .source_id;
        let base_sources = Arc::new(sources);
        let base = crate::resolver::resolve_complete(ResolutionRequest {
            syntax: parse(base_text, base_id),
            sources: Some(Arc::clone(&base_sources)),
            top_level_bindings: Vec::new(),
            retained_base: None,
        })
        .expect("base should resolve");
        let base_machines = base.machines.len();
        let base_data = base.data_definitions.len();
        let base_domains = base.domain_definitions.len();
        let base_arc = Arc::new(base);

        let ext_text = "
            data IntPair [copy] { pair: Pair<i32>; }
            machine use_pair(p: IntPair, n: i32) -> i32 requires n > 0 {
                base_helper(n)
            }
        ";
        let mut extended_sources = base_sources.as_ref().clone();
        let ext_id = extended_sources
            .add("ext/added.omg".into(), ext_text.into())
            .source_id;
        let deferred = resolve_deferred_extension(ExtensionRequest {
            base: Arc::clone(&base_arc),
            syntax: parse(ext_text, ext_id),
            sources: Arc::new(extended_sources),
            top_level_bindings: Vec::new(),
        })
        .expect("extension should resolve");

        let (rebased, frontier) = deferred
            .rebase_for_typed_continuation(base_arc.authored_declaration_selections())
            .expect("rebase should succeed");
        assert!(
            Arc::ptr_eq(&rebased.shared_trees(), &frontier.shared_trees()),
            "rebased continuation and deferred frontier must share one Arc<SymbolResolvedTrees>"
        );
        let completed = frontier
            .into_complete_trees()
            .expect("extension body should complete");
        assert_eq!(completed.machines.len(), base_machines + 1);
        assert_eq!(completed.data_definitions.len(), base_data + 1);
        assert_eq!(completed.domain_definitions.len(), base_domains);
        for index in 0..base_machines {
            assert_eq!(completed.machines[index], base_arc.machines[index]);
        }
        for index in 0..base_data {
            assert_eq!(
                completed.data_definitions[index],
                base_arc.data_definitions[index]
            );
        }
        assert!(completed.machines[base_machines].symbol.is_valid());
        assert!(completed.data_definitions[base_data].symbol.is_valid());
    }
}
