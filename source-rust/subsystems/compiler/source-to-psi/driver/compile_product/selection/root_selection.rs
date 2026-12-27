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

pub(in super::super) const TEST_ONLY: u8 = 2;

pub(in super::super) fn unselected_test_only_helper_symbols(
    typed: &symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram,
    prepared: &prepared_source::side_table::PreparedSideTable,
    entry_specialization: Option<prepared_source::side_table::SpecId>,
    extra_root_symbols: &arena::FlatFnvMap<u32, ()>,
    user_product_sources: &[bool],
) -> arena::FlatFnvMap<u32, u8> {
    let mut reach = arena::FlatFnvMap::new();
    if typed.resolved.registered_test_machines.is_empty() {
        return reach;
    }

    let entry = entry_specialization
        .and_then(|spec| prepared.specs.get(spec.zero_based_index()))
        .map(|row| row.declaration_symbol_id);
    let selected = |symbol| Some(symbol) == entry || extra_root_symbols.contains_key(symbol);
    for &handle in typed.ast.root_item_handles() {
        let syntax_trees::item::Item::Machine(machine) = typed.ast.root_item(handle) else {
            continue;
        };
        if machine.bodyless
            || machine.boundary
            || machine.satisfies.is_empty()
            || !user_product_sources
                .get(machine.name.source_span().source_id.0)
                .copied()
                .unwrap_or(false)
        {
            continue;
        }
        let Some(sym) = typed.resolved.item_symbol(&typed.dense_index, handle) else {
            continue;
        };
        if selected(sym.raw()) {
            continue;
        }
        if typed.resolved.registered_test_machines.contains(&sym) {
            reach.insert(sym.raw(), TEST_ONLY);
        }
    }
    if reach.is_empty() {
        return reach;
    }

    trace_helper_reach(prepared, selected, reach)
}

fn trace_helper_reach(
    prepared: &prepared_source::side_table::PreparedSideTable,
    selected: impl Fn(u32) -> bool,
    mut reach: arena::FlatFnvMap<u32, u8>,
) -> arena::FlatFnvMap<u32, u8> {
    use prepared_source::side_table::PreparedCallTarget;
    const SELECTED: u8 = 1;
    // Index the machine edges by caller once. Each specialization may be
    // reached independently by selected roots and by unselected tests.
    let mut heads = vec![None; prepared.specs.len()];
    let mut edges = Vec::with_capacity(prepared.closed_calls.len());
    for call in &prepared.closed_calls {
        match call.target {
            PreparedCallTarget::Machine { spec_id } => {
                let head = &mut heads[call.caller_spec.zero_based_index()];
                edges.push((spec_id.zero_based_index(), *head));
                *head = Some(edges.len() - 1);
            }
            PreparedCallTarget::Missing
            | PreparedCallTarget::Boundary { .. }
            | PreparedCallTarget::Selection { .. }
            | PreparedCallTarget::Provider { .. } => {}
        }
    }
    let mut visited = vec![0u8; heads.len()];
    let mut pending = Vec::new();
    for (index, spec) in prepared.specs.iter().enumerate() {
        let symbol = spec.declaration_symbol_id;
        let flags = if selected(symbol) {
            SELECTED
        } else if reach.contains_key(symbol) {
            TEST_ONLY
        } else {
            continue;
        };
        visited[index] = flags;
        pending.push((index, flags));
    }
    reach.clear();
    while let Some((index, flags)) = pending.pop() {
        // Aggregate by declaration only after seeding. Different specializations
        // of the same declaration can have different outgoing edges.
        let symbol = prepared.specs[index].declaration_symbol_id;
        if let Some(existing) = reach.get_mut(symbol) {
            *existing |= flags;
        } else {
            reach.insert(symbol, flags);
        }
        let mut edge = heads[index];
        while let Some(position) = edge {
            let (callee, next) = edges[position];
            if visited[callee] & flags == 0 {
                visited[callee] |= flags;
                pending.push((callee, flags));
            }
            edge = next;
        }
    }
    reach
}

#[test]
fn shared_specializations_do_not_hide_runtime_helpers() {
    use prepared_source::side_table::{PreparedCallTarget, PreparedSideTable};
    let mut prepared = PreparedSideTable::new();
    let [runtime, test, shared_runtime, shared_test, only_test, both] =
        [(1, 1), (2, 1), (3, 1), (3, 2), (4, 1), (5, 1)].map(|(symbol, argument)| {
            prepared
                .register_specialization(symbol, symbol, false, &[argument], 0, 2)
                .unwrap()
        });
    for (caller, position, callee) in [
        (runtime, 0, shared_runtime),
        (test, 0, shared_test),
        (shared_test, 0, only_test),
        (only_test, 0, shared_test),
        (shared_runtime, 0, both),
        (shared_test, 1, both),
    ] {
        assert!(prepared.record_closed_call(
            caller,
            position,
            PreparedCallTarget::Machine { spec_id: callee }
        ));
    }
    let mut seeds = arena::FlatFnvMap::new();
    seeds.insert(2, TEST_ONLY);
    let reach = trace_helper_reach(&prepared, |symbol| symbol == 1, seeds);
    assert_eq!(reach.get(4), Some(&TEST_ONLY));
    for symbol in [1, 3, 5] {
        assert_ne!(
            *reach.get(symbol).expect("reached runtime helper"),
            TEST_ONLY
        );
    }
}
