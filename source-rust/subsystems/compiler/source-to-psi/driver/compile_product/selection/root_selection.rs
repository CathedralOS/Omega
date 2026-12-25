use super::super::ProductSourceInputs;

// Subject-owned Product files: for explicit package review, retain all User
// Product files in the selected graph; otherwise restrict root and unselected
// conformance seeding to files owned by the current subject so uncalled
// dependency helpers and cross-target dependency providers stay out of the
// lowering worklist unless actually reached.
pub(in super::super) fn is_subject_root_file(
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

pub(in super::super) fn test_groups<'a>(
    product: &'a ProductSourceInputs<'_>,
    bindings: &[crate::registered_tests::TestBinding],
) -> syntax_trees_to_symbol_resolved_trees::TestGroups<'a> {
    use syntax_trees_to_symbol_resolved_trees::{TestGroupRequest, TestGroups};
    TestGroups {
        registrations: product
            .policy
            .executed
            .iter()
            .filter(|event| {
                event.request.operation
                    == language_core::build_operations::BuildOperation::TestGroupRegistration
            })
            .filter_map(|event| {
                let operand = event.request.operands.first()?;
                let applied_member = if let Some(graph) = &operand.application {
                    if !graph.root.is_valid() {
                        return None;
                    }
                    let root = graph.operands.get(graph.root);
                    if !root.application.is_valid() {
                        return None;
                    }
                    let application = graph.applications.get(root.application);
                    if !application.member.is_valid() || !application.lifetimes.is_empty() {
                        return None;
                    }
                    let member = graph.operands.get(application.member);
                    let [method] = graph.names.span_or_empty(member.path) else {
                        return None;
                    };
                    if member.application.is_valid() || method.text.is_empty() {
                        return None;
                    }
                    Some(method.text.as_ref())
                } else {
                    None
                };
                Some(TestGroupRequest {
                    author: operand.source_span.source_id,
                    path: &operand.path,
                    applied_member,
                    disabled: event
                        .test_group
                        .as_ref()
                        .is_some_and(|group| group.disabled),
                })
            })
            .collect(),
        selected: product
            .root_binding_requests
            .iter()
            .chain(bindings.iter().map(|binding| &binding.test))
            .map(|binding| binding.source_span)
            .collect(),
        subject: product.subject,
    }
}

pub(in super::super) fn unselected_test_only_helper_symbols(
    typed: &symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram,
    prepared: &prepared_source::side_table::PreparedSideTable,
    entry_specialization: Option<prepared_source::side_table::SpecId>,
    extra_root_symbols: &[u32],
    user_product_sources: &[source_text::SourceId],
) -> Vec<u32> {
    use prepared_source::side_table::{PreparedCallTarget, SpecId};

    if typed.resolved.registered_test_machines.is_empty() {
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
        if typed.resolved.registered_test_machines.contains(&sym) {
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
