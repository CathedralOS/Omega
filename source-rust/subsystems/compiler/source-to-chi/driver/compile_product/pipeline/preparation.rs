use super::super::{
    Diagnostic, ProductNames, ProductSourceInputs, SideTableAdmittedProductPolicy,
    SideTableNativeBuildSupply, SideTablePreparedProductRoster,
    SideTablePrivateCallbackSlotBinding, SideTableProviderSelection, SideTableRootBinding,
    admit_product_policy_from_side_tables, admit_product_provider_requests_from_side_tables,
    collect_root_bindings_from_side_tables, native_binding_declarations,
    partition_root_and_callback_bindings_from_side_tables, prepare_roster_from_side_tables,
    providers,
};

/// End-to-end Product front-end preparation result assembled from frozen
/// `SyntaxTrees`, Stage 02 `ResolvedSideTable`, and `SourceMap`.
#[derive(Debug, Clone)]
pub struct SideTablePreparedProduct {
    pub policy: SideTableAdmittedProductPolicy,
    pub native_supplies: Vec<SideTableNativeBuildSupply>,
    pub providers: Vec<SideTableProviderSelection>,
    /// Independently published supplier records, distinct from receiver slot choices.
    pub provider_exports: Vec<SideTableProviderSelection>,
    pub default_providers: Vec<SideTableProviderSelection>,
    pub root_bindings: Vec<SideTableRootBinding>,
    pub callback_bindings: Vec<SideTablePrivateCallbackSlotBinding>,
    pub roster: SideTablePreparedProductRoster,
}

type MachineOccurrence = (
    (usize, usize, usize),
    symbols::SymbolKind,
    symbol_resolved_trees::side_table::SymbolId,
);

/// Rejoin the Build machine only after Stage 02 has assigned this Product's
/// symbols. A symbol from another compilation has no authority in this one.
fn build_activation(
    occurrences: Option<&[MachineOccurrence]>,
    syntax: &syntax_trees::SyntaxTrees,
    dense_index: &syntax_trees::DenseSyntaxIndex,
    resolved: &symbol_resolved_trees::side_table::ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    inputs: &ProductSourceInputs<'_>,
) -> Result<Option<symbol_resolved_trees::side_table::SymbolId>, Vec<Diagnostic>> {
    let Some(retained) = inputs.policy.activation else {
        return Ok(None);
    };
    let missing = || {
        vec![Diagnostic::error(
            "retained declaration is absent or changed in the admitted source context",
        )]
    };
    if retained.kind() != symbols::SymbolKind::Machine {
        return Err(missing());
    }
    // Acquisition can assign a package owner and reindex an anonymous Build.
    let expected_owner = inputs.policy.activation_owner.or(inputs.subject);
    let source_id = sources
        .rejoined_source_id(retained.source())
        .or_else(|| {
            let mut captures = sources.selected_files().filter(|file| {
                (file.package_identity == expected_owner
                    && file.continues_capture_of(retained.source()))
                    || (expected_owner.is_none()
                        && file.origin == source_admission::SourceOrigin::User
                        && (file.continues_capture_of(retained.source())
                            || retained.source().continues_capture_of(file)))
            });
            let candidate = captures.next()?;
            captures.next().is_none().then_some(candidate.source_id)
        })
        .ok_or_else(missing)?;
    let occurrence = source_text::SourceSpan::new(source_id, retained.span());
    let (first, second) = if let Some(rows) = occurrences {
        let key = (source_id.0, occurrence.span.start, occurrence.span.end);
        let start = rows.partition_point(|row| row.0 < key);
        let end = rows.partition_point(|row| row.0 <= key);
        let mut matches = rows[start..end].iter().filter_map(|&(_, kind, symbol)| {
            (kind == symbols::SymbolKind::Machine).then_some(symbol)
        });
        (matches.next(), matches.next())
    } else {
        let mut matches = syntax
            .root_item_handles()
            .iter()
            .copied()
            .filter_map(|handle| {
                let syntax_trees::item::Item::Machine(machine) = syntax.root_item(handle) else {
                    return None;
                };
                if machine.name.source_span() != occurrence {
                    return None;
                }
                resolved.item_symbol(dense_index, handle)
            });
        (matches.next(), matches.next())
    };
    let symbol = first.ok_or_else(missing)?;
    if second.is_some() {
        return Err(vec![Diagnostic::error(
            "retained declaration is ambiguous in the admitted source context",
        )]);
    }
    Ok(Some(symbol))
}

/// Admit Product policy, providers, native supplies and roots from this resolution.
pub fn prepare_product_from_side_tables(
    syntax: &syntax_trees::SyntaxTrees,
    dense_index: &syntax_trees::DenseSyntaxIndex,
    resolved: &symbol_resolved_trees::side_table::ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    inputs: &ProductSourceInputs<'_>,
) -> Result<SideTablePreparedProduct, Vec<Diagnostic>> {
    // Share the sorted occurrence index with activation only when defaults
    // need it. Products without defaults avoid building and sorting it.
    let occurrences = (!inputs.default_provider_selections.is_empty()).then(|| {
        providers::provider_declarations::index_root_occurrences(syntax, dense_index, resolved)
    });
    let activation = build_activation(
        occurrences.as_deref(),
        syntax,
        dense_index,
        resolved,
        sources,
        inputs,
    )?;
    let names = ProductNames { sources, resolved };
    let mut services =
        native_binding_declarations::BoundaryServices::new(syntax, dense_index, resolved, sources);
    let (policy, (providers, exports)) = worker_budget::join(
        || {
            admit_product_policy_from_side_tables(
                &mut services,
                activation,
                inputs.subject,
                &inputs.policy,
            )
        },
        || {
            worker_budget::join(
                || {
                    admit_product_provider_requests_from_side_tables(
                        syntax,
                        dense_index,
                        resolved,
                        names,
                        activation,
                        inputs.policy.declared,
                        inputs.policy.executed,
                    )
                },
                || {
                    use providers::provider_declarations::collect_product_provider_selections_from_side_tables;
                    let requests = collect_product_provider_selections_from_side_tables(
                        syntax,
                        dense_index,
                        resolved,
                        names,
                        activation,
                        inputs.policy.declared,
                        inputs.policy.executed,
                        crate::declaration_selection::BuildOperation::ProviderExport,
                    )?;
                    providers::provider_choices::prepare_export_from_side_tables(&requests)
                },
            )
        },
    );
    let policy = policy?;
    let providers = providers?;
    let provider_exports = exports?.selections;
    let receiving_index =
        crate::compile_product::retained_application::ReceivingFileIndex::new(sources);
    // Only the native branch mutates the lazy boundary service tables.
    // Resolve both branches before selecting errors in source pipeline order.
    let (defaults, native_supplies) = worker_budget::join(
        || {
            let Some(occurrences) = occurrences.as_deref() else {
                return Ok::<_, Vec<Diagnostic>>((Vec::new(), Vec::new()));
            };
            let mut product_file_paths: Vec<&std::path::Path> = sources
                .selected_files()
                .filter(|file| file.dependency_scope == source_provenance::DependencyScope::Product)
                .map(|file| file.path.as_ref())
                .collect();
            product_file_paths.sort_unstable();
            product_file_paths.dedup();
            let has_product_file =
                |path: &std::path::Path| product_file_paths.binary_search(&path).is_ok();
            let mut union_defaults = Vec::new();
            let mut union_membership: Vec<(bool, bool)> = Vec::new();
            for choice in inputs.default_provider_selections {
                let subject_loaded = choice
                    .subject
                    .declarations()
                    .any(|subject| has_product_file(subject.source().path.as_ref()));
                if !subject_loaded {
                    continue;
                }
                let (target_matches, target_in_product) = if let Some(target) = choice.target {
                    let target_name = target.canonical_name();
                    let matches_realization = inputs.realization_targets.is_empty()
                        || inputs.realization_targets.contains(&target_name);
                    let declared_in_product = inputs
                        .targets
                        .iter()
                        .any(|profile| profile.name == target_name);
                    (matches_realization, declared_in_product)
                } else {
                    // Target-independent default provider selections apply to every target.
                    (true, true)
                };
                let in_defaults = target_matches;
                let in_all_defaults =
                    target_in_product && has_product_file(choice.provider.source().path.as_ref());
                if in_defaults || in_all_defaults {
                    union_defaults.push(choice.clone());
                    union_membership.push((in_defaults, in_all_defaults));
                }
            }
            let rejoined_union =
                providers::provider_declarations::rejoin_provider_defaults_with_index(
                    syntax,
                    dense_index,
                    resolved,
                    sources,
                    &union_defaults,
                    occurrences,
                    &receiving_index,
                )?;
            Ok((rejoined_union, union_membership))
        },
        || {
            inputs.native_bindings.resolve_from_side_tables_with_index(
                &mut services,
                &receiving_index,
                policy.native_bindings.clone(),
            )
        },
    );
    let (rejoined_union, union_membership) = defaults?;
    let native_supplies = native_supplies?;
    let mut default_providers = Vec::with_capacity(rejoined_union.len());
    let mut all_default_providers = Vec::with_capacity(rejoined_union.len());
    for (selection, (in_defaults, in_all_defaults)) in
        rejoined_union.into_iter().zip(union_membership)
    {
        if in_defaults && in_all_defaults {
            default_providers.push(selection.clone());
            all_default_providers.push(selection);
        } else if in_defaults {
            default_providers.push(selection);
        } else {
            all_default_providers.push(selection);
        }
    }
    let allow_private_callback_slots = !inputs.policy.native_exports.is_empty();
    let (program_entry_requests, callback_bindings) =
        partition_root_and_callback_bindings_from_side_tables(
            syntax,
            dense_index,
            resolved,
            names,
            inputs.root_binding_requests,
            inputs.targets,
            allow_private_callback_slots,
        )?;
    let root_bindings = collect_root_bindings_from_side_tables(
        syntax,
        dense_index,
        resolved,
        names,
        &program_entry_requests,
    )?;
    let mut native_export_roots = Vec::with_capacity(
        policy.native_export_machines.len() + policy.native_export_constants.len(),
    );
    for export in &policy.native_export_machines {
        native_export_roots.push((export.target, export.symbol));
    }
    for export in &policy.native_export_constants {
        native_export_roots.push((export.target, export.symbol));
    }
    let callback_roots: Vec<symbol_resolved_trees::side_table::SymbolId> = callback_bindings
        .iter()
        .map(|binding| binding.implementation_symbol)
        .collect();
    let primary_target = inputs.realization_targets.first().copied();
    let roster = prepare_roster_from_side_tables(
        syntax,
        dense_index,
        resolved,
        sources,
        &root_bindings,
        &providers,
        &default_providers,
        &all_default_providers,
        &native_supplies,
        &native_export_roots,
        &callback_roots,
        inputs.subject,
        inputs.targets,
        inputs.calling_targets,
        primary_target,
    )?;
    Ok(SideTablePreparedProduct {
        policy,
        native_supplies,
        providers,
        provider_exports,
        default_providers,
        root_bindings,
        callback_bindings,
        roster,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compile_product::ProductPolicyInputs;
    use crate::declaration_selection::{
        BuildOperation, ExecutedNativeBinding, ProductDeclarationOperand, ProductDeclarationRequest,
    };
    use semantic_vocabulary::{NativeBindingLocator, source_selections::ProductTarget};
    use std::sync::Arc;

    #[test]
    fn missing_native_requirement_preserves_first_policy_refusal_and_site() {
        let run = |workers| {
            worker_budget::ExecutionBudget::with_workers(workers)
                .unwrap()
                .run(|| {
                    let mut sources = crate::source_inputs::SourceMap::default();
                    let source = sources
                        .add_with_metadata(
                            "main.omg".into(),
                            "machine main() { }".into(),
                            ".".into(),
                            None,
                            source_admission::SourceOrigin::User,
                        )
                        .source_id;
                    let parsed = crate::ParsedStageSources::parse(
                        Arc::new(sources.clone()),
                        vec![source],
                        vec![],
                    )
                    .unwrap();
                    let resolved = syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(
                        syntax_trees_to_symbol_resolved_trees::ResolutionRequest::new(
                            parsed.syntax.into_trees(),
                        ),
                    );
                    assert!(resolved.is_ok());
                    let target = ProductTarget::LinuxX86_64;
                    let bindings = [8, 10].map(|start| {
                        let site = source_text::SourceSpan::new(
                            source,
                            source_text::Span::new(start, start + 2),
                        );
                        ExecutedNativeBinding {
                            request: Arc::new(ProductDeclarationRequest {
                                operation: BuildOperation::NativeBinding,
                                source_span: site,
                                operands: vec![ProductDeclarationOperand {
                                    path: "Missing::tick".into(),
                                    source_span: site,
                                    application: None,
                                }]
                                .into(),
                            }),
                            target,
                            locator: NativeBindingLocator::Syscall { number: 1 },
                            selecting_machine: site,
                        }
                    });
                    let inputs = ProductSourceInputs {
                        reach_policy: Default::default(),
                        build_accounting: None,
                        declaration_scope: None,
                        build_host: target,
                        targets: &[],
                        realization_targets: &[],
                        calling_targets: &[],
                        subject: None,
                        root_binding_requests: &[],
                        policy: ProductPolicyInputs {
                            native_bindings: &bindings,
                            ..Default::default()
                        },
                        default_provider_selections: &[],
                        native_bindings: Default::default(),
                        optimizations: Default::default(),
                        proof_index_expansion_terms: 0,
                        automatic_discharge: crate::AutomaticDischargeMode::Default,
                    };
                    let errors = prepare_product_from_side_tables(
                        &resolved.ast,
                        &resolved.dense_index,
                        &resolved.side_table,
                        &sources,
                        &inputs,
                    )
                    .unwrap_err();
                    assert_eq!(errors.len(), 1);
                    assert_eq!(
                        errors[0].refusal_kind,
                        Some(diagnostics::DriverRefusalKind::NativeBindingInvalid.into())
                    );
                    assert_eq!(errors[0].source_span, Some(bindings[0].selecting_machine));
                    assert_eq!(
                        errors[0].message,
                        "Product requirement `Missing::tick` does not name one visible declaration"
                    );
                    errors
                })
        };
        assert_eq!(run(1), run(16));
    }
}
