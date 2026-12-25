use super::super::declaration_scope_checks::validate_side_table_declaration_scope;
use super::super::root_selection::test_groups;
use super::super::{Arc, Diagnostic, stages};
use artifacts::compile_timings::StageMeta;

pub(in super::super) fn resolve_product(
    resolution: syntax_trees_to_symbol_resolved_trees::ResolutionRequest,
    source: &crate::StageSource<'_>,
    test_bindings: &[crate::registered_tests::TestBinding],
    imported_interfaces: &[symbol_resolved_trees::side_table::ImportedInterfaceSummary],
    timings: &mut crate::CompileTimings,
    stats: &mut crate::driver::frontend_stats::FrontendStageStats,
) -> Result<symbol_resolved_trees::side_table::ResolvedSyntaxProgram, Vec<Diagnostic>> {
    let syntax_nodes =
        crate::driver::frontend_stats::SyntaxStageCounts::from_syntax_trees(&resolution.syntax)
            .total_node_count;
    let groups = test_groups(&source.product, test_bindings);
    let mut resolved = timings.record_scope(stages::RESOLVE_SOURCE, |timings| {
        timings.record_scope_counted(
            stages::RESOLVE,
            |_| {
                syntax_trees_to_symbol_resolved_trees::resolve_side_table(
                    resolution,
                    syntax_trees_to_symbol_resolved_trees::ResolutionOptions {
                        imported_interfaces,
                        deferred_test_groups: Some(&groups),
                    },
                )
            },
            |resolved| {
                artifacts::compile_timings::BoundaryCounts::new(
                    syntax_nodes,
                    "syntax_nodes",
                    crate::driver::frontend_stats::ResolvedStageCounts::from_side_table(
                        &resolved.side_table,
                    )
                    .symbol_count,
                    "symbols",
                )
            },
        )
    });
    if !resolved.is_ok() {
        let files = &source.parsed.files;
        let all_in_build_scope = !resolved.side_table.refusals().is_empty()
            && resolved.side_table.refusals().iter().all(|refusal| {
                files.get(refusal.span.source_id).is_some_and(|file| {
                    file.dependency_scope == source_provenance::DependencyScope::Build
                })
            });
        if all_in_build_scope {
            let activation_span = source
                .product
                .policy
                .activation
                .map(|activation| activation.span());
            let mut syntax = resolved.ast;
            let refused_spans: Vec<source_text::SourceSpan> = resolved
                .side_table
                .refusals()
                .iter()
                .map(|refusal| refusal.span)
                .collect();
            let handles = syntax.root_item_handles();
            let mut order: Vec<(usize, source_text::SourceId, usize)> = handles
                .iter()
                .copied()
                .enumerate()
                .map(|(index, handle)| {
                    use syntax_trees::item::Item;
                    let anchor = match syntax.root_item(handle) {
                        Item::Machine(item) => item.name.source_span(),
                        Item::Trait(item) => item.name.source_span(),
                        Item::Conformance(item) => item.alias.as_ref().map_or_else(
                            || item.trait_name.source_span(),
                            |alias| alias.source_span(),
                        ),
                        Item::Data(item) => item.name.source_span(),
                        Item::Const(item) => item.declaration.name.source_span(),
                        Item::TypeAlias(item) => item.name.source_span(),
                        Item::Domain(item) => item.name.source_span(),
                        Item::Capability(item) => item.name.source_span(),
                        Item::Measure(item) => syntax
                            .items
                            .identifier_path_members(item.name)
                            .first()
                            .map_or_else(source_text::SourceSpan::default, |id| id.source_span()),
                        Item::Package(item) => syntax
                            .items
                            .identifier_path_members(item.path)
                            .first()
                            .map_or_else(source_text::SourceSpan::default, |id| id.source_span()),
                        Item::Use(item) => item.span,
                    };
                    (index, anchor.source_id, anchor.span.start)
                })
                .collect();
            order.sort_unstable_by_key(|&(_, source_id, start)| (source_id.0, start));
            let mut ranges = vec![(source_text::SourceId(0), 0usize, 0usize); handles.len()];
            for order_index in 0..order.len() {
                let (index, source_id, start) = order[order_index];
                let end = order
                    .get(order_index + 1)
                    .filter(|&&(_, next_src, _)| next_src == source_id)
                    .map_or(usize::MAX, |&(_, _, next_start)| next_start);
                ranges[index] = (source_id, start, end);
            }
            let kept: Vec<_> = handles
                .iter()
                .copied()
                .enumerate()
                .filter(|&(index, handle)| {
                    use syntax_trees::item::Item;
                    if matches!(syntax.root_item(handle), Item::Use(_)) {
                        return true;
                    }
                    if let Item::Machine(machine) = syntax.root_item(handle)
                        && activation_span == Some(machine.name.source_span().span)
                    {
                        return true;
                    }
                    let (source_id, start, end) = ranges[index];
                    !refused_spans.iter().any(|span| {
                        span.source_id == source_id
                            && span.span.start >= start
                            && span.span.end <= end
                    })
                })
                .map(|(_, handle)| handle)
                .collect();
            syntax.roots.items = kept;
            resolved = timings.record_scope(stages::RESOLVE_SOURCE, |_| {
                syntax_trees_to_symbol_resolved_trees::resolve_side_table(
                    syntax_trees_to_symbol_resolved_trees::ResolutionRequest {
                        syntax,
                        sources: Some(Arc::clone(&source.parsed.files)),
                        top_level_bindings: source.parsed.imports.clone(),
                    },
                    syntax_trees_to_symbol_resolved_trees::ResolutionOptions {
                        imported_interfaces,
                        deferred_test_groups: Some(&groups),
                    },
                )
            });
        }
    }
    timings.record_scope(
        StageMeta::new(
            "Product/count symbols",
            "ResolvedSyntax",
            "ResolvedStageCounts",
        ),
        |_| {
            stats.record_syntax(&resolved.ast);
            stats.record_resolved_side_table(&resolved.side_table);
        },
    );
    if !resolved.is_ok() {
        return Err(timings.record_scope(
            StageMeta::new(
                "Product/resolution diagnostics",
                "ResolutionRefusals",
                "Diagnostics",
            ),
            |_| {
                crate::driver::side_table_pipeline::resolution_diagnostics(
                    &resolved,
                    Some(&source.parsed.files),
                )
            },
        ));
    }

    timings.record_result(
        StageMeta::new(
            "Product/declaration scope",
            "ResolvedSyntax",
            "VisibleDeclarations",
        ),
        || {
            validate_side_table_declaration_scope(
                &resolved,
                &source.parsed.files,
                source.product.declaration_scope.as_deref(),
                source.product.policy.activation_scope,
            )
        },
    )?;

    Ok(resolved)
}
