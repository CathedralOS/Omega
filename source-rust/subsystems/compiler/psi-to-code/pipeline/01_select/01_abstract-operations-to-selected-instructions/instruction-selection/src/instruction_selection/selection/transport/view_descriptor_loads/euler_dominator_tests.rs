// Unit tests for Euler-tour CFG dominator queries.

use super::compute_dominator_euler_tour;

#[test]
fn euler_tour_matches_idom_climb_including_unreachable_blocks() {
    // Entry = 0; dom tree: 0 -> {1, 2, 3}, 3 -> {4, 5}; block 6 unreachable.
    let idom = [0u32, 0, 0, 0, 3, 3, super::NONE_BLOCK_IDX];
    let block_count = idom.len();
    let entry = 0usize;
    let mut dom_child_counts = vec![0u32; block_count];
    for (block_index, &dom) in idom.iter().enumerate() {
        if block_index != entry && dom != super::NONE_BLOCK_IDX {
            dom_child_counts[dom as usize] += 1;
        }
    }
    let mut dom_child_offsets = vec![0u32; block_count + 1];
    for block_index in 0..block_count {
        dom_child_offsets[block_index + 1] =
            dom_child_offsets[block_index] + dom_child_counts[block_index];
    }
    dom_child_counts.copy_from_slice(&dom_child_offsets[..block_count]);
    let mut dom_child_targets = vec![0u32; dom_child_offsets[block_count] as usize];
    for (block_index, &dom) in idom.iter().enumerate() {
        if block_index != entry && dom != super::NONE_BLOCK_IDX {
            let dom_idx = dom as usize;
            let write_pos = dom_child_counts[dom_idx] as usize;
            dom_child_targets[write_pos] = block_index as u32;
            dom_child_counts[dom_idx] += 1;
        }
    }

    let (dom_tin, dom_tout) =
        compute_dominator_euler_tour(block_count, entry, &dom_child_offsets, &dom_child_targets);
    for ancestor in 0..block_count {
        for node in 0..block_count {
            let expected = if idom[node] == super::NONE_BLOCK_IDX {
                false
            } else {
                let mut cursor = node;
                loop {
                    if cursor == ancestor {
                        break true;
                    }
                    if cursor == entry {
                        break false;
                    }
                    cursor = idom[cursor] as usize;
                }
            };
            let actual = dom_tin[ancestor] != 0
                && dom_tin[node] != 0
                && dom_tin[ancestor] <= dom_tin[node]
                && dom_tout[node] <= dom_tout[ancestor];
            assert_eq!(actual, expected, "mismatch for ({ancestor}, {node})");
        }
    }
}

#[test]
fn scoped_pure_expr_map_inline_spill_restore_and_call_clear() {
    let mut map = super::ScopedPureExprMap::default();
    let register_id = |id: u32| super::VirtualRegisterId(id);

    // Push 24 entries to trigger inline -> open-addressed promotion.
    for register_index in 0u32..24 {
        map.push(
            super::PureExpr::MaterializeI64(u64::from(register_index)),
            register_id(register_index + 100),
        );
    }
    for register_index in 0u32..24 {
        assert_eq!(
            map.find(super::PureExpr::MaterializeI64(u64::from(register_index))),
            Some(register_id(register_index + 100))
        );
    }

    // Duplicate key in a child scope keeps first-match semantics and leaves
    // outer binding intact after restore.
    let child_cp = map.checkpoint();
    map.push(super::PureExpr::MaterializeI64(5), register_id(999));
    map.push(super::PureExpr::MaterializeI64(50), register_id(500));
    assert_eq!(
        map.find(super::PureExpr::MaterializeI64(5)),
        Some(register_id(105))
    );
    assert_eq!(
        map.find(super::PureExpr::MaterializeI64(50)),
        Some(register_id(500))
    );
    map.restore_scope(child_cp);
    assert_eq!(
        map.find(super::PureExpr::MaterializeI64(5)),
        Some(register_id(105))
    );
    assert_eq!(map.find(super::PureExpr::MaterializeI64(50)), None);

    // Call-barrier clear hides outer entries without cloning, then restore
    // brings all 24 outer entries back cleanly.
    let call_cp = map.checkpoint();
    map.clear_scope();
    assert!(map.is_empty());
    assert_eq!(map.find(super::PureExpr::MaterializeI64(0)), None);
    map.push(super::PureExpr::MaterializeI64(0), register_id(777));
    assert_eq!(
        map.find(super::PureExpr::MaterializeI64(0)),
        Some(register_id(777))
    );
    map.restore_scope(call_cp);
    for register_index in 0u32..24 {
        assert_eq!(
            map.find(super::PureExpr::MaterializeI64(u64::from(register_index))),
            Some(register_id(register_index + 100))
        );
    }
}

#[test]
fn structural_type_declaration_index_handles_sorted_unsorted_and_duplicate_ids() {
    use terminal_semantics::StructuralDeclarations;

    let make_decl = |raw: u64| terminal_psi::StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        requires: Vec::new(),
        quotient_carrier: None,
        owns_linear_claim: false,
        no_code_affine_cleanup: false,
        multiplicity: terminal_psi::StructuralMultiplicity::Affine,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        scalar_restriction: None,
        id: semantic_vocabulary::StructuralTypeId::new(raw).unwrap(),
        identity: terminal_psi::TerminalIdentityIndex(raw as u32),
        shape: terminal_psi::StructuralTypeShape::Sum { cases: Vec::new() },
    };
    let sorted_rows = vec![make_decl(1), make_decl(3), make_decl(7)];
    let sorted_table = super::StructuralTypeDeclarationTable::new(&sorted_rows);
    assert!(sorted_table.sorted.is_empty());
    let sorted_lookup = sorted_table.as_lookup();
    assert_eq!(
        sorted_lookup
            .unique(semantic_vocabulary::StructuralTypeId::new(3).unwrap())
            .map(|row| row.id),
        Some(semantic_vocabulary::StructuralTypeId::new(3).unwrap())
    );
    assert!(
        sorted_lookup
            .unique(semantic_vocabulary::StructuralTypeId::new(2).unwrap())
            .is_none()
    );

    let unsorted_dup_rows = vec![make_decl(7), make_decl(2), make_decl(7), make_decl(5)];
    let dup_table = super::StructuralTypeDeclarationTable::new(&unsorted_dup_rows);
    assert!(!dup_table.sorted.is_empty());
    let dup_lookup = dup_table.as_lookup();
    let id7 = semantic_vocabulary::StructuralTypeId::new(7).unwrap();
    let id5 = semantic_vocabulary::StructuralTypeId::new(5).unwrap();
    assert!(dup_lookup.unique(id7).is_none());
    assert_eq!(
        dup_lookup
            .find_declaration(id7)
            .map(|declaration| declaration.id),
        Some(id7)
    );
    assert_eq!(
        dup_lookup.unique(id5).map(|declaration| declaration.id),
        Some(id5)
    );
}

#[test]
fn expand_aliased_written_places_propagates_sibling_chains_to_fixpoint() {
    let place_id = |raw: u64| semantic_vocabulary::PlaceId::new(raw).unwrap();
    // Reverse-ordered sibling alias chain: (203, 202), (202, 200), (201, 200).
    // Writing 201 must transitively mark 200, 202, and 203.
    let aliases = [
        (place_id(203), place_id(202)),
        (place_id(202), place_id(200)),
        (place_id(201), place_id(200)),
    ];
    let mut written = vec![place_id(201)];
    super::expand_aliased_written_places(&aliases, &mut written);
    assert_eq!(
        written,
        vec![place_id(200), place_id(201), place_id(202), place_id(203)]
    );
}
