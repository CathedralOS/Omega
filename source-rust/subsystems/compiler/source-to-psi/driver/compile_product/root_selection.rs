use super::ProductSourceInputs;

// Subject-owned Product files: for explicit package review, retain all User
// Product files in the selected graph; otherwise restrict root and unselected
// conformance seeding to files owned by the current subject so uncalled
// dependency helpers and cross-target dependency providers stay out of the
// lowering worklist unless actually reached.
pub(super) fn is_subject_root_file(
    file: &source_admission::SourceFile,
    subject: Option<semantic_vocabulary::PackageKeyIdentity>,
    review_all: bool,
) -> bool {
    file.origin == source_admission::SourceOrigin::User
        && file.dependency_scope == source_provenance::DependencyScope::Product
        && (review_all
            || match subject {
                Some(package) => file.package_identity == Some(package),
                None => file.package_identity.is_none(),
            })
}

fn split_registered_test_requirement(path: &str) -> Option<(Option<&str>, &str, &str)> {
    let (qualifier, rest) = if let Some(stripped) = path.strip_prefix('|')
        && let Some((alias, tail)) = stripped.split_once("|::")
    {
        (Some(alias), tail)
    } else {
        (None, path)
    };
    let (trait_part, method_name) = rest.rsplit_once("::")?;
    let trait_head = trait_part
        .split_once('<')
        .map_or(trait_part, |(head, _)| head);
    let trait_name = trait_head.rsplit("::").next().unwrap_or(trait_head);
    (!trait_name.is_empty() && !method_name.is_empty()).then_some((
        qualifier,
        trait_name,
        method_name,
    ))
}

fn machine_matches_registered_test_group(
    syntax: &syntax_trees::SyntaxTrees,
    files: &crate::source_inputs::SourceMap,
    imports: &[crate::source_symbols::SourceScopedTopLevelBinding],
    machine: &syntax_trees::item::Machine,
    event: &crate::declaration_selection::ExecutedProductSelection,
) -> bool {
    let Some(operand) = event.request.operands.first() else {
        return false;
    };
    let Some((qualifier, trait_name, method_name)) =
        split_registered_test_requirement(&operand.path)
    else {
        return false;
    };
    let target_source = qualifier.and_then(|alias| {
        let owner_source = files
            .get(operand.source_span.source_id)
            .and_then(|file| files.rejoined_source_id(file))
            .unwrap_or(operand.source_span.source_id);
        imports
            .iter()
            .find_map(|binding| {
                if binding.reference_source() != owner_source {
                    return None;
                }
                let (bound_alias, target) = binding.file_alias_target()?;
                (bound_alias == alias).then_some(target)
            })
            .or_else(|| {
                let mut targets = imports.iter().filter_map(|binding| {
                    let (bound_alias, target) = binding.file_alias_target()?;
                    (bound_alias == alias).then_some(target)
                });
                let target = targets.next()?;
                targets.all(|other| other == target).then_some(target)
            })
    });
    let machine_source = machine.name.source_span().source_id;
    syntax
        .items
        .satisfies_clauses(machine.satisfies)
        .iter()
        .any(|clause| {
            let clause_trait = clause.trait_name.as_str(syntax);
            let clause_trait_leaf = clause_trait.rsplit("::").next().unwrap_or(clause_trait);
            let clause_req = clause.requirement.as_ref().map(|req| req.as_str(syntax));
            if clause_trait_leaf != trait_name || clause_req != Some(method_name) {
                return false;
            }
            let Some(required_source) = target_source else {
                return true;
            };
            if machine_source == required_source {
                return true;
            }
            if let Some(stripped) = clause_trait.strip_prefix('|')
                && let Some((clause_alias, _)) = stripped.split_once("|::")
            {
                return imports.iter().any(|binding| {
                    binding.reference_source() == machine_source
                        && binding.file_alias_target() == Some((clause_alias, required_source))
                });
            }
            true
        })
}

pub(super) fn disabled_test_group_machine_items(
    syntax: &syntax_trees::SyntaxTrees,
    files: &crate::source_inputs::SourceMap,
    imports: &[crate::source_symbols::SourceScopedTopLevelBinding],
    product: &ProductSourceInputs<'_>,
    test_bindings: &[crate::registered_tests::TestBinding],
) -> Vec<syntax_trees::item::ItemHandle> {
    let disabled_groups: Vec<_> = product
        .policy
        .executed
        .iter()
        .filter(|event| {
            event.request.operation
                == language_core::build_operations::BuildOperation::TestGroupRegistration
                && event.test_group.as_ref().is_some_and(|cfg| cfg.disabled)
        })
        .collect();
    if disabled_groups.is_empty() {
        return Vec::new();
    }
    let selected_spans: Vec<source_text::SourceSpan> = product
        .root_binding_requests
        .iter()
        .chain(test_bindings.iter().map(|binding| &binding.test))
        .map(|binding| binding.source_span)
        .collect();
    let mut deferred = Vec::new();
    for &handle in syntax.root_item_handles() {
        let syntax_trees::item::Item::Machine(machine) = syntax.root_item(handle) else {
            continue;
        };
        if machine.bodyless || machine.attached_data.is_some() || machine.satisfies.is_empty() {
            continue;
        }
        let span = machine.name.source_span();
        if selected_spans.iter().any(|selected| {
            selected.source_id == span.source_id
                && selected.span.start == span.span.start
                && selected.span.end == span.span.end
        }) {
            continue;
        }
        if disabled_groups.iter().any(|event| {
            machine_matches_registered_test_group(syntax, files, imports, machine, event)
        }) {
            deferred.push(handle);
        }
    }
    deferred
}

pub(super) fn unselected_test_only_helper_symbols(
    typed: &symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram,
    prepared: &prepared_source::side_table::PreparedSideTable,
    files: &crate::source_inputs::SourceMap,
    imports: &[crate::source_symbols::SourceScopedTopLevelBinding],
    product: &ProductSourceInputs<'_>,
    entry_specialization: Option<prepared_source::side_table::SpecId>,
    extra_root_symbols: &[u32],
    user_product_sources: &[source_text::SourceId],
) -> Vec<u32> {
    use prepared_source::side_table::{PreparedCallTarget, SpecId};

    let test_groups: Vec<_> = product
        .policy
        .executed
        .iter()
        .filter(|event| {
            event.request.operation
                == language_core::build_operations::BuildOperation::TestGroupRegistration
        })
        .collect();
    if test_groups.is_empty() {
        return Vec::new();
    }
    let mut selected_root_symbols: Vec<u32> = extra_root_symbols.to_vec();
    if let Some(entry_spec) = entry_specialization
        && let Some(entry_row) = prepared.specs.get(entry_spec.zero_based_index())
        && !selected_root_symbols.contains(&entry_row.declaration_symbol_id)
    {
        selected_root_symbols.push(entry_row.declaration_symbol_id);
    }
    let mut unselected_test_roots: Vec<u32> = Vec::new();
    for &handle in typed.ast.root_item_handles() {
        let syntax_trees::item::Item::Machine(machine) = typed.ast.root_item(handle) else {
            continue;
        };
        if machine.bodyless
            || machine.boundary
            || machine.satisfies.is_empty()
            || !user_product_sources.contains(&machine.name.source_span().source_id)
        {
            continue;
        }
        let Some(sym) = typed.resolved.item_symbol(&typed.dense_index, handle) else {
            continue;
        };
        if selected_root_symbols.contains(&sym.raw()) {
            continue;
        }
        if test_groups.iter().any(|event| {
            machine_matches_registered_test_group(&typed.ast, files, imports, machine, event)
        }) {
            unselected_test_roots.push(sym.raw());
        }
    }
    if unselected_test_roots.is_empty() {
        return Vec::new();
    }

    let spec_count = prepared.specs.len();
    let collect_reachable_symbols = |seed_symbols: &[u32]| -> Vec<u32> {
        let mut visited_specs = vec![false; spec_count];
        let mut worklist: Vec<SpecId> = Vec::new();
        for (slot_index, spec) in prepared.specs.iter().enumerate() {
            if seed_symbols.contains(&spec.declaration_symbol_id) {
                visited_specs[slot_index] = true;
                worklist.push(SpecId::from_zero_based(slot_index));
            }
        }
        while let Some(spec_id) = worklist.pop() {
            for entry in &prepared.closed_calls {
                if entry.caller_spec != spec_id {
                    continue;
                }
                match entry.target {
                    PreparedCallTarget::Machine { spec_id: callee } => {
                        let callee_idx = callee.zero_based_index();
                        if callee_idx < spec_count && !visited_specs[callee_idx] {
                            visited_specs[callee_idx] = true;
                            worklist.push(callee);
                        }
                    }
                    PreparedCallTarget::Missing
                    | PreparedCallTarget::Boundary { .. }
                    | PreparedCallTarget::Selection { .. }
                    | PreparedCallTarget::Provider { .. } => {}
                }
            }
        }
        let mut symbols = Vec::new();
        for (slot_index, &visited) in visited_specs.iter().enumerate() {
            if visited {
                let sym = prepared.specs[slot_index].declaration_symbol_id;
                if !symbols.contains(&sym) {
                    symbols.push(sym);
                }
            }
        }
        symbols
    };

    let selected_reachable = collect_reachable_symbols(&selected_root_symbols);
    let test_reachable = collect_reachable_symbols(&unselected_test_roots);
    test_reachable
        .into_iter()
        .filter(|sym| !selected_reachable.contains(sym))
        .collect()
}
