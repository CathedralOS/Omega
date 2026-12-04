//! Carry a closed Product operand across package captures. Reopening checks the
//! declaration spans against the receiving sources and requires the same identity.

use crate::declaration_selection::{ProductDeclarationOperand, ProductOperandRole};
use crate::source_state::{TypedTrees, product_operand::ProductOperandApplication};
use arena::Handle;
use diagnostics::{Diagnostic, DriverRefusalKind};
use retained_product_selections::RetainedProductApplication;
use std::sync::Arc;
use symbols::SymbolHandle;

/// Save the prepared arguments and the identity the compiler gave this application.
pub(in super::super) fn capture(
    typed: &TypedTrees,
    application_handle: Handle<ProductOperandApplication>,
    identity: String,
) -> Result<RetainedProductApplication, String> {
    if !typed
        .product_operand_applications
        .is_valid(application_handle)
    {
        return Err("an applied provider choice lost its prepared application".to_owned());
    }
    let application = typed.product_operand_applications.get(application_handle);
    let owner = typed
        .expression_table
        .static_machine_application(application.supplying_application)
        .lexical_owner;
    let mut graph = crate::source_state::product_operand::capture_closed_operand(
        typed,
        &application.argument,
        owner,
    )?;
    let ambient = typed
        .symbols
        .source_map()
        .ok_or("an applied provider choice has no source map for its anchors")?;
    let sources = canonicalize_application_sources(&mut graph, &ambient)?;
    Ok(RetainedProductApplication {
        graph,
        sources,
        identity,
    })
}

/// Project a captured operand graph onto a minimal canonical `SourceMap`
/// containing only the files its spans reference, numbered `0..N` in first-use
/// order. This keeps `RetainedProductApplication` independent of unrelated
/// files or invocation-local `SourceId` numbering in the ambient compilation.
fn canonicalize_application_sources(
    graph: &mut crate::declaration_selection::product_operands::ProductStaticOperandGraph,
    ambient: &crate::source_inputs::SourceMap,
) -> Result<Arc<crate::source_inputs::SourceMap>, String> {
    let mut retained_files: Vec<source_admission::SourceFile> = Vec::new();
    let mut missing = false;
    graph.remap_source_spans(|span| {
        let Some(file) = ambient.get(span.source_id) else {
            missing = true;
            return span;
        };
        let mut normalized = file.clone();
        normalized.source_id = source_text::SourceId(0);
        let index = match retained_files.iter().position(|existing| {
            let mut candidate = existing.clone();
            candidate.source_id = source_text::SourceId(0);
            candidate == normalized
        }) {
            Some(index) => index,
            None => {
                let index = retained_files.len();
                normalized.source_id = source_text::SourceId(index);
                retained_files.push(normalized);
                index
            }
        };
        source_text::SourceSpan::new(source_text::SourceId(index), span.span)
    });
    if missing {
        return Err("internal compiler error: applied provider choice is missing a source location in its map".to_owned());
    }
    Ok(Arc::new(crate::source_inputs::SourceMap::from_files(
        retained_files,
    )))
}

/// Find the declared file among the selected sources of the receiving program.
/// A named package can supply its Product to an interpreted Build; the receiver
/// checks that file again in its Build scope. A package's Build chooses among
/// its own files, which it reads in its Build scope, and its consumer's Product
/// receives that choice over the same files in Product scope. Keep its owner,
/// bytes, origin and location fixed across either transition.
pub(in super::super) fn receiving_file<'a>(
    files: &'a crate::source_inputs::SourceMap,
    original: &source_admission::SourceFile,
    scope: source_provenance::DependencyScope,
) -> Option<&'a source_admission::SourceFile> {
    let mut expected = original.clone();
    if original.dependency_scope != scope
        && (original.package_identity.is_some() || original.origin.is_toolchain())
    {
        expected.dependency_scope = scope;
    }
    let mut matching = files
        .selected_files()
        .filter(|file| file.continues_capture_of(&expected));
    match (matching.next(), matching.next()) {
        (Some(file), None) => Some(file),
        _ => None,
    }
}

/// Use the receiving program's declaration locations to rebuild the application
/// and check its identity.
pub(in super::super) fn prepare(
    retained: &RetainedProductApplication,
    program: &mut TypedTrees,
    role: ProductOperandRole,
    declaration: SymbolHandle,
    authored_path: &str,
    scope: source_provenance::DependencyScope,
) -> Result<Handle<ProductOperandApplication>, Diagnostic> {
    let files = program.symbols.source_map().ok_or_else(|| {
        Diagnostic::error("retained application lost its receiving source inventory")
            .with_refusal_kind(DriverRefusalKind::RetainedDeclarationMissing)
    })?;
    let own = |span: source_text::SourceSpan| -> Option<source_text::SourceSpan> {
        let file = retained.sources.get(span.source_id)?;
        let here = receiving_file(&files, file, scope)?;
        Some(source_text::SourceSpan::new(here.source_id, span.span))
    };
    let mut graph = retained.graph.clone();
    let mut foreign = false;
    let mut anchor = |declaration: &mut Option<source_text::SourceSpan>| {
        if let Some(span) = *declaration {
            match own(span) {
                Some(here) => *declaration = Some(here),
                None => foreign = true,
            }
        }
    };
    graph
        .names
        .for_each_mut(|_, name| anchor(&mut name.declaration));
    graph
        .operands
        .for_each_mut(|_, operand| anchor(&mut operand.declaration));
    if foreign {
        return Err(Diagnostic::error(format!(
            "internal compiler error: saved provider choice `{}` applies to a declaration in an unloaded source",
            authored_path
        ))
        .with_refusal_kind(DriverRefusalKind::RetainedDeclarationMissing));
    }
    let operand = ProductDeclarationOperand {
        path: authored_path.to_owned(),
        source_span: program
            .symbols
            .symbol_provenance_source_span(declaration)
            .unwrap_or_default(),
        application: Some(Arc::new(graph)),
    };
    let application =
        typed_trees::product_operand::formation::prepare_retained_product_application(
            program,
            &operand,
            role,
            declaration,
        )
        .map_err(|mut diagnostics| diagnostics.remove(0))?;
    let here = program
        .product_operand_application_identity(application)
        .map_err(|reason| {
            Diagnostic::error(reason)
                .with_refusal_kind(DriverRefusalKind::RetainedApplicationMismatch)
        })?;
    if here.as_deref() != Some(retained.identity.as_str()) {
        return Err(Diagnostic::error(format!(
            "internal compiler error: saved provider choice `{}` resolves to `{}` here, expected `{}`",
            authored_path,
            here.as_deref().unwrap_or("no application"),
            retained.identity,
        ))
        .with_refusal_kind(DriverRefusalKind::RetainedApplicationMismatch));
    }
    program.retain_dependency_product_application(application);
    Ok(application)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::declaration_selection::product_operands::{
        ProductOperandName, ProductStaticOperand, ProductStaticOperandGraph,
    };
    use source_admission::{SourceFile, SourceOrigin, SourceResolutionStratum};
    use source_provenance::DependencyScope;
    use source_text::{SourceId, SourceSpan, Span};
    use std::path::PathBuf;

    fn sample_file(id: usize, name: &str, bytes: &str) -> SourceFile {
        SourceFile {
            source_id: SourceId(id),
            path: PathBuf::from(format!("/pkg/{name}")),
            package_root: PathBuf::from("/pkg"),
            package_identity: None,
            dependency_scope: DependencyScope::Build,
            origin: SourceOrigin::default(),
            resolution_stratum: SourceResolutionStratum::Base,
            source: Arc::from(bytes),
        }
    }

    fn single_anchor_graph(source_id: SourceId, span: Span) -> ProductStaticOperandGraph {
        let mut graph = ProductStaticOperandGraph::default();
        let path = graph.names.insert_many([ProductOperandName {
            text: "Entry".into(),
            source_span: SourceSpan::new(source_id, span),
            declaration: Some(SourceSpan::new(source_id, span)),
            ..Default::default()
        }]);
        graph.root = graph.operands.insert(ProductStaticOperand {
            path,
            declaration: Some(SourceSpan::new(source_id, span)),
            ..Default::default()
        });
        graph
    }

    #[test]
    fn canonicalize_application_sources_agrees_across_different_ambient_maps() {
        let map_a = crate::source_inputs::SourceMap::from_files(vec![sample_file(
            0,
            "entry.omg",
            "machine run() {}",
        )]);
        let map_b = crate::source_inputs::SourceMap::from_files(vec![
            sample_file(0, "unrelated.omg", "machine other() {}"),
            sample_file(1, "entry.omg", "machine run() {}"),
        ]);

        let mut graph_a = single_anchor_graph(SourceId(0), Span::new(8, 11));
        let sources_a = canonicalize_application_sources(&mut graph_a, &map_a).unwrap();
        let app_a = RetainedProductApplication {
            graph: graph_a,
            sources: sources_a,
            identity: "Entry::run".to_owned(),
        };

        let mut graph_b = single_anchor_graph(SourceId(1), Span::new(8, 11));
        let sources_b = canonicalize_application_sources(&mut graph_b, &map_b).unwrap();
        let app_b = RetainedProductApplication {
            graph: graph_b,
            sources: sources_b,
            identity: "Entry::run".to_owned(),
        };

        assert_eq!(app_a, app_b);
        assert_eq!(
            app_a.sources.get(SourceId(0)).unwrap().path,
            PathBuf::from("/pkg/entry.omg")
        );
        assert!(app_a.sources.get(SourceId(1)).is_none());
    }

    #[test]
    fn canonicalize_application_sources_refuses_missing_source_id_and_distinguishes_edits() {
        let map = crate::source_inputs::SourceMap::from_files(vec![sample_file(
            0,
            "entry.omg",
            "machine run() {}",
        )]);
        let mut missing_graph = single_anchor_graph(SourceId(4), Span::new(0, 3));
        assert!(canonicalize_application_sources(&mut missing_graph, &map).is_err());

        let edited_map = crate::source_inputs::SourceMap::from_files(vec![sample_file(
            0,
            "entry.omg",
            "machine run() { /* edited */ }",
        )]);
        let mut graph_orig = single_anchor_graph(SourceId(0), Span::new(8, 11));
        let sources_orig = canonicalize_application_sources(&mut graph_orig, &map).unwrap();
        let mut graph_edited = single_anchor_graph(SourceId(0), Span::new(8, 11));
        let sources_edited =
            canonicalize_application_sources(&mut graph_edited, &edited_map).unwrap();
        assert_ne!(
            RetainedProductApplication {
                graph: graph_orig,
                sources: sources_orig,
                identity: "Entry::run".to_owned(),
            },
            RetainedProductApplication {
                graph: graph_edited,
                sources: sources_edited,
                identity: "Entry::run".to_owned(),
            }
        );
    }
}
