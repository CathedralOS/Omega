// Unit tests for Stage 02 `SideTableSymbolIndex` and name interning.

use super::*;

/// The byte checks that skip locator parsing must agree with the parser on
/// every spelling, including malformed ones.
#[test]
fn locator_shortcuts_agree_with_the_parser() {
    use semantic_vocabulary::SourceLocator;
    for text in [
        "",
        "name",
        ":",
        "|",
        "a:b",
        "a::b",
        "a::",
        "::a",
        "a|b",
        "|a|",
        "||",
        "|a|::b",
        "|a|::",
        "||::b",
        "|a|::b::c",
        "|a::b",
        "a::|b|",
        "\u{e9}",
        "a::::b",
    ] {
        let parsed = SourceLocator::parse(text);
        let has_alias = parsed.is_some_and(|locator| locator.alias.is_some());
        assert!(!has_alias || names_file_alias(text), "{text}");
        assert_eq!(
            contains_double_colon(text),
            parsed.is_some_and(|locator| { locator.alias.is_some() || locator.member().is_some() }),
            "{text}"
        );
        if is_single_component(text) {
            assert_eq!(SourceLocator::alias_component(text), None, "{text}");
            let components: Vec<_> = parsed.expect("one valid component").components().collect();
            assert_eq!(components, [text]);
        }
    }
}

#[test]
fn appending_a_script_publishes_each_builtin_once_in_symbol_order() {
    let mut installed = SideTableSymbolIndex::new();
    let source = SourceId(1);
    let parent = installed.ensure_source_module(source);
    let width = installed.names.intern("u137");
    installed.begin_body_scope();
    let transient = installed.insert_symbol(
        SideTableSymbolKind::BuiltinType,
        Some(parent),
        width,
        source,
        true,
        None,
    );
    installed.reset_body_scope(&mut Vec::new());
    let mut resolved = ResolvedSideTable::from_counts(Default::default());
    installed.publish_intrinsics(&mut resolved);
    let prefix_count = resolved.builtin_types.len();
    installed.freeze_declarations();
    let mut script = installed.clone();
    let next_width = script.names.intern("u139");
    let appended = script.insert_symbol(
        SideTableSymbolKind::BuiltinType,
        Some(parent),
        next_width,
        source,
        true,
        None,
    );
    script.publish_intrinsics_from(&mut resolved, installed.declaration_count());
    assert_eq!(
        &resolved.builtin_types[prefix_count - 1..],
        &[transient, appended]
    );
}

#[test]
fn installed_lookups_keep_symbol_order_and_isolate_sibling_scripts() {
    let mut installed = SideTableSymbolIndex::new();
    let source = SourceId(1);
    let parent = installed.ensure_source_module(source);
    let name = installed.names.intern("shared");
    let original = installed.insert_symbol(
        SideTableSymbolKind::Machine,
        Some(parent),
        name,
        source,
        true,
        None,
    );
    installed.freeze_declarations();
    let mut script = installed.clone();
    assert_eq!(script.names.intern("shared"), name);
    let local = script.names.intern("local");
    assert_eq!(script.names.lookup("local"), Some(local));
    assert_eq!(script.names.spelling(local), Some("local"));
    let overload = script.insert_symbol(
        SideTableSymbolKind::Machine,
        Some(parent),
        name,
        source,
        true,
        None,
    );
    assert_eq!(script.lookup_parent_name_last(parent, name), overload.raw());
    assert_eq!(
        script.record(overload).unwrap().parent_name_prev,
        original.raw()
    );
    assert_eq!(
        installed.lookup_parent_name_last(parent, name),
        original.raw()
    );
    assert_eq!(installed.names.lookup("local"), None);
}

#[test]
fn a_script_module_shares_the_installed_declarations_until_a_name_is_new() {
    let mut installed = SideTableSymbolIndex::new();
    let prelude = installed.ensure_source_module(SourceId(1));
    installed.freeze_declarations();
    let mut script = installed.clone();
    let shares = |script: &SideTableSymbolIndex| {
        Arc::ptr_eq(
            script.installed.as_ref().unwrap(),
            installed.installed.as_ref().unwrap(),
        )
    };
    let module = script.ensure_source_module(SourceId(2));
    assert_ne!(module, prelude);
    assert_eq!(script.ensure_source_module(SourceId(2)), module);
    assert!(shares(&script));

    // A name the installed parent has never held still widens its filter,
    // in this script's private copy only.
    let name = script.names.intern("fresh");
    let fresh = script.insert_symbol(
        SideTableSymbolKind::Machine,
        Some(prelude),
        name,
        SourceId(1),
        true,
        None,
    );
    assert_eq!(script.lookup_parent_name_last(prelude, name), fresh.raw());
    assert!(!shares(&script));
    assert_eq!(installed.lookup_parent_name_last(prelude, name), 0);
}

#[test]
fn name_pool_and_parent_name_index_preserve_forward_reverse_and_overload_order() {
    let mut index = SideTableSymbolIndex::new();
    // Force multiple rehashes of both NamePool and parent_name_buckets.
    let module = index.ensure_source_module(SourceId(1));
    for i in 0..200 {
        let name = format!("ident_{i}");
        let name_id = index.names.intern(&name);
        assert_eq!(index.names.lookup(&name), Some(name_id));
        assert_eq!(index.names.intern(&name), name_id);
        let symbol = index.insert_symbol(
            SideTableSymbolKind::Data,
            Some(module),
            name_id,
            SourceId(1),
            i % 2 == 0,
            None,
        );
        assert_eq!(
            index.find_direct_child_in_namespace(module, name_id, NS_TYPE),
            Some(symbol)
        );
        assert_eq!(
            index.find_public_direct_child_in_namespace(module, name_id, NS_TYPE),
            (i % 2 == 0).then_some(symbol)
        );
    }

    // Duplicate `(parent, name_id)` entries must return oldest for forward lookup
    // and newest for reverse lexical / runtime lookup.
    let shadow_name = index.names.intern("x");
    let older_local = index.insert_symbol(
        SideTableSymbolKind::Local,
        Some(module),
        shadow_name,
        SourceId(1),
        false,
        None,
    );
    let newer_local = index.insert_symbol(
        SideTableSymbolKind::Local,
        Some(module),
        shadow_name,
        SourceId(1),
        true,
        None,
    );
    assert_eq!(
        index.find_direct_child_in_namespace(module, shadow_name, NS_VALUE),
        Some(older_local)
    );
    assert_eq!(
        index.find_public_direct_child_in_namespace(module, shadow_name, NS_VALUE),
        Some(newer_local)
    );
    assert_eq!(
        index.find_lexical_child(module, shadow_name, NS_VALUE, true),
        Some(newer_local)
    );
    assert_eq!(
        index.find_visible_runtime_binding(module, shadow_name),
        Some(newer_local)
    );
    assert_eq!(
        index.find_lexical_child(module, shadow_name, NS_VALUE, false),
        None
    );

    // Overload selection by arity must resolve unique match and reject ties.
    let function_name = index.names.intern("overloaded");
    let m1 = index.insert_symbol(
        SideTableSymbolKind::Machine,
        Some(module),
        function_name,
        SourceId(1),
        true,
        None,
    );
    index.set_machine_signature_metadata(m1, true, 1, 0);
    let m2 = index.insert_symbol(
        SideTableSymbolKind::Machine,
        Some(module),
        function_name,
        SourceId(1),
        true,
        None,
    );
    let mut side_table = ResolvedSideTable::default();
    index.record_overload_pair(&mut side_table, m1, m2, 2, 0);
    assert_eq!(index.select_overload_by_arity(m1, 1), Some(m1));
    assert_eq!(index.select_overload_by_arity(m1, 2), Some(m2));
    assert_eq!(index.select_overload_by_arity(m1, 3), None);
}

#[test]
fn build_operations_use_only_the_installed_companion_of_a_prelude_type() {
    let mut index = SideTableSymbolIndex::new();
    let mut table = ResolvedSideTable::default();
    let build = SourceId(1);
    let prelude = SourceId(2);
    let operations = SourceId(3);
    let lookalike = SourceId(4);
    let scope = index.ensure_source_module(build);
    let root = index.ensure_source_module(prelude);
    let installed = index.ensure_source_module(operations);
    let imported = index.ensure_source_module(lookalike);
    index.mark_build_scope_source(build);
    index.set_build_prelude_module(root);
    let name = index.names.intern("Optimizations");
    let enable = index.names.intern("enable");
    let data = index.insert_symbol(
        SideTableSymbolKind::Data,
        Some(root),
        name,
        prelude,
        true,
        None,
    );
    let operation = index.insert_symbol(
        SideTableSymbolKind::Machine,
        Some(installed),
        enable,
        operations,
        true,
        None,
    );
    index.insert_symbol(
        SideTableSymbolKind::Machine,
        Some(imported),
        enable,
        lookalike,
        true,
        None,
    );
    index
        .local
        .build_prelude_namespaces
        .push((name, operations));
    let binding = |target_scope| FileAliasEntry {
        importer_source: build,
        alias_name: name,
        target_scope,
        same_instance: false,
    };
    let lookup = |index: &mut SideTableSymbolIndex, table: &ResolvedSideTable, path| {
        index.resolve_path_str(table, scope, build, path, NS_VALUE)
    };
    let resolved = QualifiedNameLookup::Resolved {
        symbol: operation,
        call_route: None,
        public_only: true,
    };
    table.record_file_alias(binding(imported));
    assert_eq!(
        lookup(&mut index, &table, "Optimizations::enable"),
        QualifiedNameLookup::UnknownMember { parent: data }
    );
    table.record_file_alias(binding(installed));
    assert_eq!(
        lookup(&mut index, &table, "Optimizations::enable"),
        resolved
    );
    assert_eq!(
        index.lexical_candidate(scope, "Optimizations", NS_TYPE),
        Some(data)
    );

    // A source declaration still owns its bare members. Explicit file
    // qualification continues to select the imported operation.
    let local = index.insert_symbol(
        SideTableSymbolKind::Data,
        Some(scope),
        name,
        build,
        false,
        None,
    );
    let stored = index.names.intern("Stored");
    let variant = index.insert_symbol(
        SideTableSymbolKind::Variant,
        Some(local),
        stored,
        build,
        true,
        None,
    );
    assert_eq!(
        lookup(&mut index, &table, "Optimizations::Stored"),
        QualifiedNameLookup::Resolved {
            symbol: variant,
            call_route: None,
            public_only: false,
        }
    );
    assert_eq!(
        lookup(&mut index, &table, "Optimizations::enable"),
        QualifiedNameLookup::UnknownMember { parent: local }
    );
    assert_eq!(
        lookup(&mut index, &table, "|Optimizations|::enable"),
        resolved
    );

    // Prelude type aliases (`public data TestGroup = @mutable TestGroupSettings;`)
    // also delegate missing members to their installed companion module only.
    let group_ops = SourceId(5);
    let group_installed = index.ensure_source_module(group_ops);
    let group_name = index.names.intern("TestGroup");
    let tag_name = index.names.intern("tag");
    let group_alias = index.insert_symbol(
        SideTableSymbolKind::TypeAlias,
        Some(root),
        group_name,
        prelude,
        true,
        None,
    );
    let tag_operation = index.insert_symbol(
        SideTableSymbolKind::Machine,
        Some(group_installed),
        tag_name,
        group_ops,
        true,
        None,
    );
    index
        .local
        .build_prelude_namespaces
        .push((group_name, group_ops));
    table.record_file_alias(FileAliasEntry {
        importer_source: build,
        alias_name: group_name,
        target_scope: imported,
        same_instance: false,
    });
    assert_eq!(
        lookup(&mut index, &table, "TestGroup::tag"),
        QualifiedNameLookup::UnknownMember {
            parent: group_alias
        }
    );
    table.record_file_alias(FileAliasEntry {
        importer_source: build,
        alias_name: group_name,
        target_scope: group_installed,
        same_instance: false,
    });
    assert_eq!(
        lookup(&mut index, &table, "TestGroup::tag"),
        QualifiedNameLookup::Resolved {
            symbol: tag_operation,
            call_route: None,
            public_only: true,
        }
    );
}

#[test]
fn build_package_product_and_core_service_visibility_stay_isolated() {
    let mut index = SideTableSymbolIndex::new();
    let build_pkg_a = SourceId(10);
    let build_pkg_b = SourceId(11);
    let product_pkg_a = SourceId(12);
    let core_auth = SourceId(13);

    let build_scope_a = index.ensure_source_module(build_pkg_a);
    let build_scope_b = index.ensure_source_module(build_pkg_b);
    let product_scope_a = index.ensure_source_module(product_pkg_a);
    let core_auth_scope = index.ensure_source_module(core_auth);

    index.mark_build_scope_source(build_pkg_a);
    index.mark_build_scope_source(build_pkg_b);
    index.add_build_package_product_groups([(
        [build_pkg_a].into_iter(),
        [product_scope_a].into_iter(),
    )]);
    index.add_core_service_module(core_auth_scope);

    let entry_name = index.names.intern("plugin_init");
    let entry_sym = index.insert_symbol(
        SideTableSymbolKind::Machine,
        Some(product_scope_a),
        entry_name,
        product_pkg_a,
        true,
        None,
    );
    let service_name = index.names.intern("WindowManagement");
    let service_sym = index.insert_symbol(
        SideTableSymbolKind::Trait,
        Some(core_auth_scope),
        service_name,
        core_auth,
        true,
        None,
    );
    let private_name = index.names.intern("InternalHelper");
    index.insert_symbol(
        SideTableSymbolKind::Trait,
        Some(core_auth_scope),
        private_name,
        core_auth,
        false,
        None,
    );

    // Positive: same-package build.omg sees sibling product declaration.
    assert_eq!(
        index.lexical_candidate(build_scope_a, "plugin_init", NS_VALUE),
        Some(entry_sym)
    );
    // Negative twin: foreign-package build.omg must NOT see another package's product symbol.
    assert_eq!(
        index.lexical_candidate(build_scope_b, "plugin_init", NS_VALUE),
        None
    );
    // Positive: public core authority service resolves in `reaches`.
    assert_eq!(
        index.lookup_core_service_in_reaches("WindowManagement"),
        Some(service_sym)
    );
    // Negative twins: private or undeclared names must stay refused in `reaches`.
    assert_eq!(index.lookup_core_service_in_reaches("InternalHelper"), None);
    assert_eq!(
        index.lookup_core_service_in_reaches("UndeclaredService"),
        None
    );
}

#[test]
fn bloom_filter_inlined_buckets_and_stack_path_splitters_match_exact_semantics() {
    let mut index = SideTableSymbolIndex::with_table_counts(SyntaxTableCounts {
        item_count: 64,
        expression_count: 256,
        statement_count: 128,
        type_reference_count: 64,
    });
    let module = index.ensure_source_module(SourceId(2));
    let empty_block = index.insert_symbol(
        SideTableSymbolKind::BlockScope,
        Some(module),
        0,
        SourceId(2),
        false,
        None,
    );
    assert_eq!(index.record(empty_block).unwrap().child_name_bloom, 0);

    // Positive & negative lookups through an empty nested block scope into the parent module.
    let alpha_id = index.names.intern("Alpha");
    let missing_id = index.names.intern("Missing");
    let alpha_sym = index.insert_symbol(
        SideTableSymbolKind::Data,
        Some(module),
        alpha_id,
        SourceId(2),
        true,
        None,
    );
    let child_id = index.names.intern("Leaf");
    let child_sym = index.insert_symbol(
        SideTableSymbolKind::Variant,
        Some(alpha_sym),
        child_id,
        SourceId(2),
        true,
        None,
    );
    assert_eq!(
        index.find_direct_child_in_namespace(empty_block, alpha_id, NS_TYPE),
        None
    );
    assert_eq!(
        index.find_direct_child_in_namespace(module, missing_id, NS_TYPE),
        None
    );
    assert_eq!(
        index.lexical_candidate(empty_block, "Alpha", NS_TYPE),
        Some(alpha_sym)
    );
    assert_eq!(
        index.lexical_candidate(empty_block, "Missing", NS_TYPE),
        None
    );

    let mut side_table = ResolvedSideTable::default();
    let alias_name = index.names.intern("dep");
    side_table.record_file_alias(FileAliasEntry {
        importer_source: SourceId(3),
        alias_name,
        target_scope: module,
        same_instance: false,
    });
    assert_eq!(
        index.resolve_path_str(
            &side_table,
            empty_block,
            SourceId(2),
            "Alpha::Leaf",
            NS_VALUE
        ),
        QualifiedNameLookup::Resolved {
            symbol: child_sym,
            call_route: None,
            public_only: false,
        }
    );
    assert_eq!(
        index.resolve_path_str(
            &side_table,
            empty_block,
            SourceId(3),
            "|dep|::Alpha::Leaf",
            NS_VALUE,
        ),
        QualifiedNameLookup::Resolved {
            symbol: child_sym,
            call_route: None,
            public_only: true,
        }
    );
    assert_eq!(
        index.resolve_path_str(
            &side_table,
            empty_block,
            SourceId(3),
            "|dep|::Alpha::Unknown",
            NS_VALUE,
        ),
        QualifiedNameLookup::UnknownMember { parent: alpha_sym }
    );

    // Stack-buffered and >8-segment overflow paths preserve exact segment slices.
    with_str_path_segments("Single", |segs| assert_eq!(segs, &["Single"]));
    with_prefix_and_str_path_segments("Build", "bind", |segs| {
        assert_eq!(segs, &["Build", "bind"]);
    });
    let deep = "s1::s2::s3::s4::s5::s6::s7::s8::s9::s10";
    with_str_path_segments(deep, |segs| {
        assert_eq!(
            segs,
            &["s1", "s2", "s3", "s4", "s5", "s6", "s7", "s8", "s9", "s10"]
        );
    });
    with_prefix_and_str_path_segments("p0", deep, |segs| {
        assert_eq!(
            segs,
            &[
                "p0", "s1", "s2", "s3", "s4", "s5", "s6", "s7", "s8", "s9", "s10"
            ]
        );
    });

    with_str_path_segments("|dep|::Alpha::method", |parts| {
        assert_eq!(parts, &["|dep|", "Alpha", "method"])
    });
    with_str_path_segments("Alpha::::method", |parts| assert!(parts.is_empty()));
    with_prefix_and_str_path_segments("Alpha", "|other|::method", |parts| {
        assert!(parts.is_empty())
    });
    assert!(!contains_double_colon(""));
    assert!(!contains_double_colon("a:b"));
    assert!(contains_double_colon("a::b"));

    // Dense and sparse source modules return stable SymbolIds.
    let sparse_mod = index.ensure_source_module(SourceId(DENSE_SOURCE_MODULE_LIMIT + 7));
    assert_eq!(
        index.ensure_source_module(SourceId(DENSE_SOURCE_MODULE_LIMIT + 7)),
        sparse_mod
    );
    assert_eq!(index.ensure_source_module(SourceId(2)), module);

    // NamePool rehashes cleanly using bucket hash_low without a side hash table.
    let mut small_pool = NamePool::with_capacity(4);
    let ids: Vec<u32> = (0..120)
        .map(|i| small_pool.intern(&format!("ident_{i:03}")))
        .collect();
    for (i, &id) in ids.iter().enumerate() {
        let name = format!("ident_{i:03}");
        assert_eq!(small_pool.lookup(&name), Some(id));
        assert_eq!(small_pool.spelling(id), Some(name.as_str()));
    }
    assert_eq!(small_pool.lookup("ident_999"), None);
}

#[test]
fn symbol_record_stays_compact_and_swar_separator_scan_matches_scalar() {
    assert_eq!(std::mem::size_of::<SymbolRecord>(), 32);
    // Verify exact parity for all 256 byte values across lengths 0..=24.
    for length in 0..=24usize {
        let plain = vec![b'a'; length];
        let (hash_swar, has_sep) = hash_and_check_sep(&plain);
        assert_eq!(hash_swar, hash_name_bytes(&plain) as u32);
        assert!(!has_sep);
        assert!(!semantic_vocabulary::SourceLocator::has_colon_or_pipe(
            &plain
        ));
        for pos in 0..length {
            for sep in *b":|" {
                let mut buf = plain.clone();
                buf[pos] = sep;
                let (h, s) = hash_and_check_sep(&buf);
                assert_eq!(h, hash_name_bytes(&buf) as u32);
                assert!(s, "missed separator {sep} at pos {pos} in len {length}");
                assert!(semantic_vocabulary::SourceLocator::has_colon_or_pipe(&buf));
            }
        }
    }
    for byte in 0u8..=255 {
        let expected = matches!(byte, b':' | b'|');
        for pos in 0..10 {
            let mut buf = vec![b'x'; 10];
            buf[pos] = byte;
            let (h, s) = hash_and_check_sep(&buf);
            assert_eq!(h, hash_name_bytes(&buf) as u32);
            assert_eq!(s, expected);
            assert_eq!(
                semantic_vocabulary::SourceLocator::has_colon_or_pipe(&buf),
                expected
            );
        }
    }
}

#[test]
fn generic_intrinsics_retain_one_identity_across_body_scopes() {
    use symbol_resolved_trees::side_table::IntrinsicDeclaration;
    let mut index = SideTableSymbolIndex::new();
    for (name, intrinsic) in [
        ("bool", IntrinsicDeclaration::Boolean),
        ("u", IntrinsicDeclaration::Unsigned),
        ("i", IntrinsicDeclaration::Signed),
        ("Atomic", IntrinsicDeclaration::Atomic),
    ] {
        index.begin_body_scope();
        let first = index
            .lexical_candidate(SymbolId::ROOT, name, NS_TYPE)
            .unwrap();
        index.reset_body_scope(&mut Vec::new());
        index.begin_body_scope();
        assert_eq!(
            index.lexical_candidate(SymbolId::ROOT, name, NS_TYPE),
            Some(first)
        );
        index.reset_body_scope(&mut Vec::new());
        let mut resolved = ResolvedSideTable::default();
        index.publish_intrinsics(&mut resolved);
        assert_eq!(resolved.intrinsic(first.raw()), Some(intrinsic));
    }
}

#[test]
fn transient_body_scope_retires_epochs_and_bloom_across_machines() {
    let mut index = SideTableSymbolIndex::new();
    let source = SourceId(1);
    let module_scope = index.ensure_source_module(source);
    let machine_name_a = index.names.intern("machine_a");
    let machine_name_b = index.names.intern("machine_b");
    let shared_local_name = index.names.intern("temp_value");
    let shadowed_name = index.names.intern("shared_decl");

    let machine_a = index.insert_symbol(
        SideTableSymbolKind::Machine,
        Some(module_scope),
        machine_name_a,
        source,
        true,
        None,
    );
    let machine_b = index.insert_symbol(
        SideTableSymbolKind::Machine,
        Some(module_scope),
        machine_name_b,
        source,
        true,
        None,
    );
    let permanent_child = index.insert_symbol(
        SideTableSymbolKind::Constant,
        Some(machine_a),
        shadowed_name,
        source,
        false,
        None,
    );
    let initial_decl_count = index.local.records.len();
    let initial_machine_a_bloom = index.record(machine_a).unwrap().child_name_bloom;

    // Machine A body: insert enough locals to grow transient_buckets, plus a child
    // shadowing `permanent_child` directly under `machine_a`.
    index.begin_body_scope();
    let block_a = index.insert_symbol(
        SideTableSymbolKind::BlockScope,
        Some(machine_a),
        0,
        source,
        false,
        None,
    );
    let local_a = index.insert_symbol(
        SideTableSymbolKind::Local,
        Some(block_a),
        shared_local_name,
        source,
        false,
        None,
    );
    let transient_shadow = index.insert_symbol(
        SideTableSymbolKind::Parameter,
        Some(machine_a),
        shadowed_name,
        source,
        false,
        None,
    );
    for ordinal in 0..320usize {
        let name_id = index.names.intern(&format!("local_{ordinal}"));
        index.insert_symbol(
            SideTableSymbolKind::Local,
            Some(block_a),
            name_id,
            source,
            false,
            None,
        );
    }
    assert_eq!(
        index.find_visible_runtime_binding(block_a, shared_local_name),
        Some(local_a)
    );
    assert_eq!(
        index.find_lexical_child(machine_a, shadowed_name, NS_VALUE, true),
        Some(transient_shadow)
    );
    assert_eq!(
        index.find_direct_child_by_name_and_kind(
            machine_a,
            shadowed_name,
            SideTableSymbolKind::Constant
        ),
        Some(permanent_child)
    );
    let warm_bucket_capacity = index.transient_buckets.len();
    assert!(warm_bucket_capacity >= 512);
    index.reset_body_scope(&mut Vec::new());

    // After reset: permanent table size and bloom are untouched, transient buckets are
    // logically empty while keeping capacity warm, and stale symbols are unreachable.
    assert_eq!(index.local.records.len(), initial_decl_count);
    assert_eq!(
        index.record(machine_a).unwrap().child_name_bloom,
        initial_machine_a_bloom
    );
    assert_eq!(index.transient_buckets.len(), warm_bucket_capacity);
    assert_eq!(index.transient_key_count, 0);
    assert!(
        index
            .transient_buckets
            .iter()
            .all(|&last| last as usize <= index.transient_base_index)
    );
    assert!(index.record(block_a).is_none());
    assert!(index.record(local_a).is_none());
    assert_eq!(
        index.find_lexical_child(machine_a, shadowed_name, NS_VALUE, true),
        Some(permanent_child)
    );

    // Machine B body: reuses the warm transient table with strictly monotonic SymbolIds
    // and zero leakage from Machine A.
    index.begin_body_scope();
    let block_b = index.insert_symbol(
        SideTableSymbolKind::BlockScope,
        Some(machine_b),
        0,
        source,
        false,
        None,
    );
    assert!(block_b.raw() > local_a.raw());
    assert_eq!(
        index.find_visible_runtime_binding(block_b, shared_local_name),
        None
    );
    let local_b = index.insert_symbol(
        SideTableSymbolKind::Local,
        Some(block_b),
        shared_local_name,
        source,
        false,
        None,
    );
    assert_eq!(
        index.find_visible_runtime_binding(block_b, shared_local_name),
        Some(local_b)
    );
    assert_eq!(index.transient_key_count, 1);
    index.reset_body_scope(&mut Vec::new());
    assert!(
        index
            .transient_buckets
            .iter()
            .all(|&last| last as usize <= index.transient_base_index)
    );
}

#[test]
fn oversized_body_releases_scratch_without_reusing_published_ids() {
    let mut index = SideTableSymbolIndex::new();
    let source = SourceId(1);
    let parent = index.ensure_source_module(source);
    let name = index.names.intern("repeated");
    let mut pending = Vec::new();
    index.begin_body_scope();
    let mut last = parent;
    for _ in 0..9000 {
        last = index.insert_symbol(
            SideTableSymbolKind::Local,
            Some(parent),
            name,
            source,
            false,
            None,
        );
    }
    assert_eq!(index.lookup_parent_name_last(parent, name), last.raw());
    index.reset_body_scope(&mut pending);
    assert_eq!(index.transient_records.capacity(), 0);
    assert_eq!(index.lookup_parent_name_last(parent, name), 0);
    index.begin_body_scope();
    let next = index.insert_symbol(
        SideTableSymbolKind::Local,
        Some(parent),
        name,
        source,
        false,
        None,
    );
    assert!(next.raw() > last.raw());
    assert_eq!(index.lookup_parent_name_last(parent, name), next.raw());
    assert_eq!(index.record(next).unwrap().parent_name_prev, 0);
    index.reset_body_scope(&mut pending);
}

#[test]
fn repeated_runtime_lookup_respects_shadowing_namespace_and_body_reset() {
    let mut index = SideTableSymbolIndex::new();
    let source = SourceId(1);
    let scope = index.ensure_source_module(source);
    let table = ResolvedSideTable::default();
    let name = index.names.intern("binding");
    let lookup = |index: &mut SideTableSymbolIndex, namespace| match index
        .resolve_single_segment_hashed(
            &table,
            scope,
            source,
            "binding",
            hash_and_check_sep(b"binding").0,
            namespace,
        ) {
        QualifiedNameLookup::Resolved { symbol, .. } => Some(symbol),
        QualifiedNameLookup::NotFound => None,
        QualifiedNameLookup::UnknownMember { .. } => panic!("unqualified lookup"),
    };
    index.begin_body_scope();
    let outer = index.insert_symbol(
        SideTableSymbolKind::Parameter,
        Some(scope),
        name,
        source,
        false,
        None,
    );
    assert_eq!(lookup(&mut index, NS_VALUE), Some(outer));
    assert_eq!(
        index.repeated_runtime_binding(scope, NS_VALUE, "binding"),
        Some(outer)
    );
    assert_eq!(
        index.repeated_runtime_binding(scope, NS_VALUE, "different"),
        None
    );
    assert_eq!(
        index.repeated_runtime_binding(scope, NS_TYPE, "binding"),
        None
    );
    assert_eq!(lookup(&mut index, NS_TYPE), None);
    assert_eq!(lookup(&mut index, NS_VALUE), Some(outer));
    let inner = index.insert_symbol(
        SideTableSymbolKind::Local,
        Some(scope),
        name,
        source,
        false,
        None,
    );
    assert_eq!(
        index.repeated_runtime_binding(scope, NS_VALUE, "binding"),
        None
    );
    assert_eq!(lookup(&mut index, NS_VALUE), Some(inner));
    index.reset_body_scope(&mut Vec::new());
    index.begin_body_scope();
    assert_eq!(lookup(&mut index, NS_VALUE), None);
    index.reset_body_scope(&mut Vec::new());
}
