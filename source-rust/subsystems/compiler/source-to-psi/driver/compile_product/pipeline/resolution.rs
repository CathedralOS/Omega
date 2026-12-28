use super::super::declaration_scope_checks::validate_side_table_declaration_scope;
use super::super::root_selection::test_groups;
use super::super::{Arc, Diagnostic, stages};
use artifacts::compile_timings::StageMeta;

/// Builds a per-`SourceId` mask selecting bundled stdlib files already verified
/// by shipped Format 330 stdlib `.psi` artifacts (`core` + bundled packages
/// under the same `<library_root>` directory, never the subject package itself).
fn verified_stdlib_source_mask(
    files: &crate::source_inputs::SourceMap,
    subject: Option<semantic_vocabulary::PackageKeyIdentity>,
) -> Option<Vec<bool>> {
    let library_root = files.selected_files().find_map(|file| {
        (file.origin == source_admission::SourceOrigin::Toolchain
            && files.bundled_core_file(file.source_id).is_some())
        .then(|| file.package_root.parent().map(std::path::Path::to_path_buf))
        .flatten()
    });
    let mut mask = vec![false; files.len()];
    let mut any = false;
    for file in files.selected_files() {
        let is_verified_core = matches!(
            file.origin,
            source_admission::SourceOrigin::Toolchain
                | source_admission::SourceOrigin::ToolchainLibrary
        ) && file.package_identity.is_none();
        let is_verified_bundled_package = library_root.as_deref().is_some_and(|root| {
            file.dependency_scope == source_provenance::DependencyScope::Product
                && file.resolution_stratum == source_admission::SourceResolutionStratum::Base
                && file.package_identity.is_some()
                && file.package_identity != subject
                && file.package_root.parent() == Some(root)
        });
        if is_verified_core || is_verified_bundled_package {
            mask[file.source_id.0] = true;
            any = true;
        }
    }
    any.then_some(mask)
}

pub(in super::super) fn resolve_product_with_deferred_stdlib(
    resolution: syntax_trees_to_symbol_resolved_trees::ResolutionRequest,
    source: &crate::StageSource<'_>,
    test_bindings: &[crate::registered_tests::TestBinding],
    imported_interfaces: &[symbol_resolved_trees::side_table::ImportedInterfaceSummary],
    allow_deferred_stdlib: bool,
    timings: &mut crate::CompileTimings,
    stats: &mut crate::driver::frontend_stats::FrontendStageStats,
) -> Result<
    (
        symbol_resolved_trees::side_table::ResolvedSyntaxProgram,
        Option<syntax_trees_to_symbol_resolved_trees::DeferredStdlibResolution>,
    ),
    Vec<Diagnostic>,
> {
    let syntax_nodes =
        crate::driver::frontend_stats::SyntaxStageCounts::from_syntax_trees(&resolution.syntax)
            .total_node_count;
    let groups = test_groups(&source.product, test_bindings);
    let stdlib_mask = if allow_deferred_stdlib {
        verified_stdlib_source_mask(&source.parsed.files, source.product.subject)
    } else {
        None
    };
    let (mut resolved, mut deferred_stdlib) =
        timings.record_scope(stages::RESOLVE_SOURCE, |timings| {
            timings.record_scope_counted(
                stages::RESOLVE,
                |_| {
                    syntax_trees_to_symbol_resolved_trees::resolve_side_table_with_deferred_stdlib(
                        resolution,
                        syntax_trees_to_symbol_resolved_trees::ResolutionOptions {
                            imported_interfaces,
                            deferred_test_groups: Some(&groups),
                            deferred_stdlib_sources: stdlib_mask.as_deref(),
                        },
                    )
                },
                |(resolved, _)| {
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
            let (retried, retried_deferred) = timings.record_scope(stages::RESOLVE_SOURCE, |_| {
                syntax_trees_to_symbol_resolved_trees::resolve_side_table_with_deferred_stdlib(
                    syntax_trees_to_symbol_resolved_trees::ResolutionRequest {
                        syntax,
                        sources: Some(Arc::clone(&source.parsed.files)),
                        top_level_bindings: source.parsed.imports.clone(),
                    },
                    syntax_trees_to_symbol_resolved_trees::ResolutionOptions {
                        imported_interfaces,
                        deferred_test_groups: Some(&groups),
                        deferred_stdlib_sources: stdlib_mask.as_deref(),
                    },
                )
            });
            resolved = retried;
            deferred_stdlib = retried_deferred;
        }
    }
    if deferred_stdlib.is_none() {
        finish_product_resolution_checks(&resolved, source, timings, stats)?;
    } else if !resolved.is_ok() {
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

    Ok((resolved, deferred_stdlib))
}

fn finish_product_resolution_checks(
    resolved: &symbol_resolved_trees::side_table::ResolvedSyntaxProgram,
    source: &crate::StageSource<'_>,
    timings: &mut crate::CompileTimings,
    stats: &mut crate::driver::frontend_stats::FrontendStageStats,
) -> Result<(), Vec<Diagnostic>> {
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
                    resolved,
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
                resolved,
                &source.parsed.files,
                source.product.declaration_scope.as_deref(),
                source.product.policy.activation_scope,
            )
        },
    )
}

/// Wakes every deferred verified-stdlib body reachable from admitted Product
/// policy roots, providers, default providers, callbacks, and native supplies,
/// then finalizes Stage 02 counts and declaration-scope checks.
pub(in super::super) fn finish_deferred_stdlib_resolution(
    resolved: &mut symbol_resolved_trees::side_table::ResolvedSyntaxProgram,
    deferred: syntax_trees_to_symbol_resolved_trees::DeferredStdlibResolution,
    prepared: &super::preparation::SideTablePreparedProduct,
    source: &crate::StageSource<'_>,
    timings: &mut crate::CompileTimings,
    stats: &mut crate::driver::frontend_stats::FrontendStageStats,
) -> Result<(), Vec<Diagnostic>> {
    let mut pinned = Vec::new();
    for binding in &prepared.root_bindings {
        pinned.push(binding.implementation_symbol);
    }
    for callback in &prepared.callback_bindings {
        pinned.push(callback.slot_symbol);
        pinned.push(callback.implementation_symbol);
    }
    for export in &prepared.policy.native_export_machines {
        pinned.push(export.symbol);
    }
    for constant in &prepared.policy.native_export_constants {
        pinned.push(constant.symbol);
    }
    for representation in &prepared.policy.representations {
        pinned.push(representation.opaque_symbol);
        pinned.push(representation.witness.conformance_symbol);
        pinned.push(representation.witness.trait_symbol);
        pinned.push(representation.witness.carrier_symbol);
    }
    for exclusion in &prepared.policy.exclusions {
        pinned.push(exclusion.selecting_machine);
    }
    for selection in prepared
        .providers
        .iter()
        .chain(&prepared.provider_exports)
        .chain(&prepared.default_providers)
        .chain(&prepared.roster.provider_choices.selections)
    {
        pinned.push(selection.subject.symbol);
        pinned.push(selection.provider.symbol);
    }
    for &symbol in &prepared.roster.external_roots {
        pinned.push(symbol);
    }
    for &symbol in &prepared.roster.provider_choices.declaration_roots {
        pinned.push(symbol);
    }
    for supply in &prepared.native_supplies {
        pinned.push(supply.selection.resolved.requirement.owner);
    }
    for binding in &prepared.policy.native_bindings {
        pinned.push(binding.resolved.requirement.owner);
    }
    timings.record_scope(stages::RESOLVE_SOURCE, |_| {
        syntax_trees_to_symbol_resolved_trees::finish_deferred_stdlib_resolution(
            resolved, deferred, &pinned,
        );
    });
    finish_product_resolution_checks(resolved, source, timings, stats)
}
