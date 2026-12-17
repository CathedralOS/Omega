//! Carry a closed Product operand across package captures. Reopening checks the
//! declaration spans against the receiving sources and requires the same identity.

use crate::declaration_selection::{ProductDeclarationOperand, ProductOperandRole};
#[cfg(feature = "legacy-typed-trees")]
use crate::source_state::{TypedTrees, product_operand::ProductOperandApplication};
use arena::Handle;
use diagnostics::{Diagnostic, DriverRefusalKind};
use retained_product_selections::RetainedProductApplication;
use std::sync::Arc;
use symbols::SymbolHandle;

#[cfg(feature = "legacy-typed-trees")]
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

fn source_file_matches_ignoring_id(
    left: &source_admission::SourceFile,
    right: &source_admission::SourceFile,
) -> bool {
    left.origin == right.origin
        && left.resolution_stratum == right.resolution_stratum
        && left.dependency_scope == right.dependency_scope
        && left.package_identity == right.package_identity
        && left.source.len() == right.source.len()
        && left.path == right.path
        && left.package_root == right.package_root
        && left.source == right.source
}

fn continues_capture_in_scope(
    candidate: &source_admission::SourceFile,
    original: &source_admission::SourceFile,
    expected_scope: source_provenance::DependencyScope,
) -> bool {
    candidate.dependency_scope == expected_scope
        && candidate.origin == original.origin
        && candidate.resolution_stratum == original.resolution_stratum
        && original
            .package_identity
            .is_none_or(|owner| candidate.package_identity == Some(owner))
        && candidate.source.len() == original.source.len()
        && candidate.path == original.path
        && candidate.package_root == original.package_root
        && candidate.source == original.source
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
        let retained_file_index = match retained_files
            .iter()
            .position(|existing| source_file_matches_ignoring_id(existing, file))
        {
            Some(retained_file_index) => retained_file_index,
            None => {
                let retained_file_index = retained_files.len();
                let mut canonical_file = file.clone();
                canonical_file.source_id = source_text::SourceId(retained_file_index);
                retained_files.push(canonical_file);
                retained_file_index
            }
        };
        source_text::SourceSpan::new(source_text::SourceId(retained_file_index), span.span)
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
    let expected_scope = if original.dependency_scope != scope
        && (original.package_identity.is_some() || original.origin.is_toolchain())
    {
        scope
    } else {
        original.dependency_scope
    };
    let mut matching = files
        .selected_files()
        .filter(|file| continues_capture_in_scope(file, original, expected_scope));
    match (matching.next(), matching.next()) {
        (Some(file), None) => Some(file),
        _ => None,
    }
}

/// Side-table counterpart of [`prepare`]'s source-rejoining step: remaps every
/// span in `retained.graph` onto the receiving compilation's `SourceMap` using
/// [`receiving_file`], failing closed if any retained file is absent or ambiguous.
pub fn rejoin_retained_application_graph_from_side_tables(
    retained: &RetainedProductApplication,
    receiving_sources: &crate::source_inputs::SourceMap,
    scope: source_provenance::DependencyScope,
) -> Result<crate::declaration_selection::product_operands::ProductStaticOperandGraph, Diagnostic> {
    let mut graph = retained.graph.clone();
    let mut foreign = false;
    graph.remap_source_spans(|span| {
        let Some(file) = retained.sources.get(span.source_id) else {
            foreign = true;
            return span;
        };
        let Some(here) = receiving_file(receiving_sources, file, scope) else {
            foreign = true;
            return span;
        };
        source_text::SourceSpan::new(here.source_id, span.span)
    });
    if foreign {
        return Err(Diagnostic::error(
            "retained application references a source file absent from the receiving Product",
        )
        .with_refusal_kind(DriverRefusalKind::RetainedDeclarationMissing));
    }
    Ok(graph)
}

#[cfg(feature = "legacy-typed-trees")]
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

/// Side-table counterpart of [`capture`]: canonicalizes a closed
/// [`ProductStaticOperandGraph`] directly against the ambient [`SourceMap`]
/// with zero `TypedTrees` dependency, refusing empty identities and missing
/// source anchors fail-closed.
#[allow(dead_code)]
pub(in super::super) fn capture_from_side_tables(
    mut graph: crate::declaration_selection::product_operands::ProductStaticOperandGraph,
    ambient: &crate::source_inputs::SourceMap,
    identity: String,
) -> Result<RetainedProductApplication, String> {
    if identity.is_empty() {
        return Err("retained product application requires a non-empty identity".to_owned());
    }
    let sources = canonicalize_application_sources(&mut graph, ambient)?;
    Ok(RetainedProductApplication {
        graph,
        sources,
        identity,
    })
}

/// Side-table counterpart of [`prepare`]'s source re-anchoring step: remaps all
/// declaration anchors in `retained.graph` onto `receiving_files` in `scope`,
/// failing closed with [`DriverRefusalKind::RetainedDeclarationMissing`] if any
/// anchor points to an unloaded, foreign, or ambiguous source.
#[allow(dead_code)]
pub(in super::super) fn reanchor_retained_application_for_receiving_sources(
    retained: &RetainedProductApplication,
    receiving_files: &crate::source_inputs::SourceMap,
    authored_path: &str,
    scope: source_provenance::DependencyScope,
) -> Result<crate::declaration_selection::product_operands::ProductStaticOperandGraph, Diagnostic> {
    let own = |span: source_text::SourceSpan| -> Option<source_text::SourceSpan> {
        let file = retained.sources.get(span.source_id)?;
        let here = receiving_file(receiving_files, file, scope)?;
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
            "internal compiler error: saved provider choice `{authored_path}` applies to a declaration in an unloaded source"
        ))
        .with_refusal_kind(DriverRefusalKind::RetainedDeclarationMissing));
    }
    Ok(graph)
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

    #[test]
    fn receiving_file_transitions_named_and_toolchain_scopes_and_rejects_ambiguous_or_unnamed() {
        let package_identity =
            semantic_vocabulary::PackageKeyIdentity::from_digest([7u8; 32]).unwrap();
        let mut original_named = sample_file(0, "entry.omg", "machine run() {}");
        original_named.package_identity = Some(package_identity);
        original_named.dependency_scope = DependencyScope::Build;

        let mut receiving_named = original_named.clone();
        receiving_named.source_id = SourceId(3);
        receiving_named.dependency_scope = DependencyScope::Product;

        let receiving_map = crate::source_inputs::SourceMap::from_files(vec![receiving_named]);
        let found = receiving_file(&receiving_map, &original_named, DependencyScope::Product);
        assert_eq!(found.map(|file| file.source_id), Some(SourceId(3)));

        // Unnamed user file must not cross Build -> Product scope.
        let original_unnamed = sample_file(0, "entry.omg", "machine run() {}");
        let mut receiving_unnamed_product = original_unnamed.clone();
        receiving_unnamed_product.source_id = SourceId(5);
        receiving_unnamed_product.dependency_scope = DependencyScope::Product;
        let unnamed_map =
            crate::source_inputs::SourceMap::from_files(vec![receiving_unnamed_product]);
        assert!(
            receiving_file(&unnamed_map, &original_unnamed, DependencyScope::Product).is_none()
        );

        // Ambiguous duplicate matches in receiving map return None.
        let mut dup_a = original_named.clone();
        dup_a.source_id = SourceId(1);
        dup_a.dependency_scope = DependencyScope::Product;
        let mut dup_b = original_named.clone();
        dup_b.source_id = SourceId(2);
        dup_b.dependency_scope = DependencyScope::Product;
        let ambiguous_map = crate::source_inputs::SourceMap::from_files(vec![dup_a, dup_b]);
        assert!(
            receiving_file(&ambiguous_map, &original_named, DependencyScope::Product).is_none()
        );
    }

    #[test]
    fn side_table_retained_application_captures_reanchors_and_fails_closed() {
        let package_identity =
            semantic_vocabulary::PackageKeyIdentity::from_digest([9u8; 32]).unwrap();
        let mut build_file = sample_file(2, "entry.omg", "machine run() {}");
        build_file.package_identity = Some(package_identity);
        build_file.dependency_scope = DependencyScope::Build;
        let ambient = crate::source_inputs::SourceMap::from_files(vec![
            sample_file(0, "unrelated.omg", "machine other() {}"),
            sample_file(1, "filler.omg", "machine filler() {}"),
            build_file.clone(),
        ]);

        // Positive: capture canonicalizes source_id 2 -> 0 and preserves identity.
        let graph = single_anchor_graph(SourceId(2), Span::new(8, 11));
        let retained = capture_from_side_tables(graph, &ambient, "Entry::run".to_owned())
            .expect("side-table capture succeeds");
        assert_eq!(retained.identity, "Entry::run");
        assert_eq!(
            retained.sources.get(SourceId(0)).unwrap().path,
            PathBuf::from("/pkg/entry.omg")
        );

        // Positive: reanchor maps canonical SourceId(0) -> receiving SourceId(7) across Build -> Product.
        let mut receiving_product = build_file.clone();
        receiving_product.source_id = SourceId(7);
        receiving_product.dependency_scope = DependencyScope::Product;
        let receiving_map = crate::source_inputs::SourceMap::from_files(vec![receiving_product]);
        let reanchored = reanchor_retained_application_for_receiving_sources(
            &retained,
            &receiving_map,
            "Entry::run",
            DependencyScope::Product,
        )
        .expect("reanchor succeeds for matching named package file");
        assert_eq!(
            reanchored.operands.get(reanchored.root).declaration,
            Some(SourceSpan::new(SourceId(7), Span::new(8, 11)))
        );

        // Negative twin 1: empty identity refused fail-closed.
        let empty_id_err = capture_from_side_tables(
            single_anchor_graph(SourceId(2), Span::new(8, 11)),
            &ambient,
            String::new(),
        )
        .expect_err("empty identity must be refused");
        assert!(empty_id_err.contains("non-empty identity"));

        // Negative twin 2: unloaded receiving source refused fail-closed.
        let empty_receiving = crate::source_inputs::SourceMap::default();
        let unloaded_err = reanchor_retained_application_for_receiving_sources(
            &retained,
            &empty_receiving,
            "Entry::run",
            DependencyScope::Product,
        )
        .expect_err("unloaded receiving source must be refused");
        assert_eq!(
            unloaded_err.refusal_kind,
            Some(diagnostics::RefusalKind::Driver(
                DriverRefusalKind::RetainedDeclarationMissing
            ))
        );
    }
}
